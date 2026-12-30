import Applications.ProjectiveCharts

/-!
# Topology of the homogeneous coordinate model

A representative with its largest coordinate normalized to one lies in
a unit closed polydisc. The finitely many such images give compactness.
Two chart representatives of a common filter have proportional limits,
which gives the Hausdorff property.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Projectivization Filter Metric
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.ProjectiveCharts

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "E" => (Fin n → ℂ)

theorem point_continuous (i : I) : Continuous (point i) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (chart i).symm.continuousAt (show _ ∈ (chart i).target from mem_univ _)

theorem point_cover (n : ℕ) : (⋃ i : Fin (n+1), range (point i)) = univ := by
  exact eq_univ_iff_forall.mpr fun p =>
    mem_iUnion.mpr ⟨index p,_,point_coords _ (Classical.choose_spec (exists_nonzero p))⟩

theorem unit_cover (n : ℕ) :
    (⋃ i : Fin (n+1), point i '' closedBall 0 1) = univ := by
  apply eq_univ_iff_forall.mpr
  intro p
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖p.rep i‖) Finset.univ_nonempty
  obtain ⟨j,hj⟩ := exists_nonzero p
  have hp : 0 < ‖p.rep i‖ := (norm_pos_iff.mpr hj).trans_le (hi j (Finset.mem_univ _))
  refine mem_iUnion.mpr ⟨i,coords i p,?_,point_coords i (norm_pos_iff.mp hp)⟩
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  rw [coords,norm_div,div_le_iff₀ hp,one_mul]
  exact hi _ (Finset.mem_univ _)

scoped instance compact (n : ℕ) : CompactSpace (Space n) where
  isCompact_univ := by
    rw [← unit_cover]
    exact isCompact_iUnion fun i => (isCompact_closedBall _ _).image (point_continuous i)

theorem point_ones (i j : I) : point i 1 = point j 1 := by
  have he (k : I) : insert k 1 = 1 := by
    funext a
    rcases eq_or_ne a k with rfl|h
    · exact insert_self _ _
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq h
    exact insert_other _ _ _
  exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,by rw [one_smul,he,he]⟩

scoped instance connected (n : ℕ) : ConnectedSpace (Space n) where
  toNonempty := ⟨point 0 0⟩
  isPreconnected_univ := by
    rw [← point_cover]
    refine isPreconnected_iUnion ?_ (fun i => isPreconnected_range (point_continuous i))
    exact ⟨point 0 1,mem_iInter.mpr fun i => ⟨1,point_ones i 0⟩⟩

private theorem repr_limit (p : Space n) (i : I) (hp : p.rep i ≠ 0) :
    ContinuousAt (fun a : Space n => insert i (coords i a)) p := by
  have hc : Continuous (insert i) := continuous_pi fun j => (insert_smooth i j 1).continuous
  exact hc.continuousAt.comp ((chart i).continuousAt hp)

private theorem repr_proportional (i j : I) {p : Space n} (hi : p.rep i ≠ 0)
    (hj : p.rep j ≠ 0) :
    insert i (coords i p) = insert i (coords i p) j • insert j (coords j p) := by
  have he := (point_coords i hi).trans (point_coords j hj).symm
  obtain ⟨a,ha⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp he
  have heq := congrFun ha j
  simp only [Pi.smul_apply,smul_eq_mul,insert_self,mul_one] at heq
  exact heq ▸ ha.symm

scoped instance hausdorff (n : ℕ) : T2Space (Space n) := by
  apply t2_iff_nhds.mpr
  intro x y h
  obtain ⟨i,hi⟩ := exists_nonzero x
  obtain ⟨j,hj⟩ := exists_nonzero y
  let F := 𝓝 x ⊓ 𝓝 y
  let U (p : Space n) := insert i (coords i p)
  let V (p : Space n) := insert j (coords j p)
  have hU : Tendsto U F (𝓝 (U x)) := (repr_limit x i hi).tendsto.mono_left inf_le_left
  have hV : Tendsto V F (𝓝 (V y)) := (repr_limit y j hj).tendsto.mono_left inf_le_right
  have h₁ : ∀ᶠ p in F, p.rep i ≠ 0 := Filter.mem_of_superset
    (show (chart i).source ∈ F from mem_inf_of_left ((chart i).open_source.mem_nhds hi))
    (fun _ hp => hp)
  have h₂ : ∀ᶠ p in F, p.rep j ≠ 0 := Filter.mem_of_superset
    (show (chart j).source ∈ F from mem_inf_of_right ((chart j).open_source.mem_nhds hj))
    (fun _ hp => hp)
  have he : U =ᶠ[F] (fun p => U p j • V p) := by
    filter_upwards [h₁,h₂] with p hp hq
    exact repr_proportional i j hp hq
  have hlim : U x = U x j • V y := tendsto_nhds_unique hU
    (((tendsto_pi_nhds.mp hU j).smul hV).congr' he.symm)
  refine (point_coords i hi).symm.trans (Eq.trans ?_ (point_coords j hj))
  exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨U x j,hlim.symm⟩

end KahlerRigidity.ProjectiveCharts
