import KahlerRigidity.UniformWeightGrowth
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A compact cutoff separating one sheet of a fiber

The tuple need only admit a local inverse branch at the selected point.
The extension by zero is smooth in the real structure even without a
smoothness assumption on the inverse branch. Its differential vanishes
off a compact annulus on which the smoothed singular weights are
bounded below uniformly in the smoothing parameter.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m n k : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 m
local notation "E" => Fin n → ℂ


def profile (a t : ℝ) : ℝ := Real.smoothTransition ((2*a-t)/a)

theorem profile_smooth (a : ℝ) : ContDiff ℝ ∞ (profile a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const a)

theorem profile_one {a t : ℝ} (ha : 0 < a) (ht : t ≤ a) : profile a t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ ha).mpr (by linarith))

theorem profile_zero {a t : ℝ} (ha : 0 < a) (ht : 2*a ≤ t) : profile a t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) ha.le)

theorem cutoff {F : X → E} (hF : HolomorphicTuple K F)
    (U : OpenPartialHomeomorph X E) (he : EqOn F U U.source) {x : X} (hx : x ∈ U.source) :
    let s := fun z => squareSum (shift F (F x) z)
    ∃ (a : ℝ) (ψ : X → ℝ), 0 < a ∧ ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ ψ ∧
      HasCompactSupport ψ ∧ (∀ z, ψ z ∈ Icc (0:ℝ) 1) ∧
      (ψ =ᶠ[𝓝 x] fun _ => 1) ∧
      (∀ y, F y = F x → y ≠ x → ψ =ᶠ[𝓝 y] fun _ => 0) ∧
      ∀ z, (∃ c, ψ =ᶠ[𝓝 z] fun _ => c) ∨
        (s z ∈ Icc a (2*a) ∧ ψ =ᶠ[𝓝 z] profile a ∘ s) := by
  classical
  intro s
  have hx' : F x ∈ U.target := (he hx).symm ▸ U.map_source hx
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.open_target.mem_nhds hx')
  let A := U.symm '' closedBall (F x) r
  have hA : IsCompact A := (isCompact_closedBall _ _).image_of_continuousOn
    (U.continuousOn_symm.mono hr')
  have hA' : A ⊆ U.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact U.map_target (hr' hz)
  let a := r^2/2
  have ha : 0 < a := by unfold a; positivity
  have hs : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ s := tuple_smooth K (shift_holomorphic K hF (F x))
  let ψ := fun z => if z ∈ U.source then profile a (s z) else 0
  have hz (z) (h : z ∉ A) : ψ z = 0 := by
    by_cases h' : z ∈ U.source
    · rw [show ψ z = _ from if_pos h']
      apply profile_zero ha
      by_contra! hlt
      apply h
      refine ⟨F z,?_,by rw [he h', U.left_inv h']⟩
      rw [mem_closedBall,dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun j => ?_
      have hj : ‖(F z - F x) j‖^2 ≤ s z :=
        Finset.single_le_sum (f := fun i => ‖(F z - F x) i‖^2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      unfold a at hlt
      exact le_of_sq_le_sq (hj.trans (by linarith)) hr.le
    · exact if_neg h'
  have hout (z) (h : z ∉ A) : ψ =ᶠ[𝓝 z] fun _ => 0 :=
    (hA.isClosed.isOpen_compl.eventually_mem h).mono fun w hw => hz w hw
  have hin (z) (h : z ∈ U.source) : ψ =ᶠ[𝓝 z] profile a ∘ s :=
    (U.open_source.eventually_mem h).mono fun w hw => if_pos hw
  have hlow (z) (h : z ∈ U.source) (hz : s z < a) : ψ =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [hin z h,hs.continuous.continuousAt.eventually (gt_mem_nhds hz)] with w hw hw'
    exact hw.trans (profile_one ha (le_of_lt hw'))
  refine ⟨a,ψ,ha,?_,HasCompactSupport.intro' hA hA.isClosed hz,?_,?_,?_,?_⟩
  · intro z
    by_cases h : z ∈ A
    · exact ((profile_smooth a).contDiffAt.comp_contMDiffAt (hs z)).congr_of_eventuallyEq
        (hin z (hA' h))
    · exact (contMDiffAt_const).congr_of_eventuallyEq (hout z h)
  · intro z
    by_cases h : z ∈ U.source
    · rw [(hin z h).eq_of_nhds]
      exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    · rw [hz z (mt (@hA' z) h)]
      exact ⟨le_rfl,zero_le_one⟩
  · apply hlow x hx
    simpa [s,squareSum,shift] using ha
  · intro y hy hne
    exact hout y fun h => hne (U.injOn (hA' h) hx
      ((he (hA' h)).symm.trans (hy.trans (he hx))))
  · intro z
    by_cases h : z ∈ A
    · have hu := hA' h
      by_cases hlo : s z < a
      · exact .inl ⟨1,hlow z hu hlo⟩
      by_cases hhi : 2*a < s z
      · left
        refine ⟨0,?_⟩
        filter_upwards [hin z hu,hs.continuous.continuousAt.eventually
          (lt_mem_nhds hhi)] with w hw hw'
        exact hw.trans (profile_zero ha (le_of_lt hw'))
      · exact .inr ⟨⟨le_of_not_gt hlo,le_of_not_gt hhi⟩,hin z hu⟩
    · exact .inl ⟨0,hout z h⟩

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
