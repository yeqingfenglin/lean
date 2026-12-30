import KahlerRigidity.CurveUniformizationPole

/-!
# Green functions on compact sublevels

The singular upper bound follows by the maximum principle away from
the pole. At the pole, the corrected unknown is uniformly bounded by
the boundary values on a small disk. The explicit barrier gives precise
boundary values on every outer level.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Filter Set Metric InnerProductSpace
open scoped Manifold Topology

namespace KahlerRigidity.Liu.Curve

local notation "E₁" => (Fin 1 → ℂ)
local notation "I₁" => 𝓘(ℂ,E₁)
local notation "Iℂ" => 𝓘(ℂ,ℂ)

variable {X : Type*} [MetricSpace X] [ChartedSpace E₁ X] {u v : X → ℝ} {x : X}
    {p : X} {f : X → ℂ} {R : ℝ}

namespace LogPole

variable [ConnectedSpace X] [NoncompactSpace X] [IsManifold I₁ 1 X]
    (P : LogPole f p)

private theorem le_neg_iff_add_nonpos {a b : ℝ} : a ≤ -b ↔ a + b ≤ 0 := by constructor <;> intro h <;> linarith

theorem upper (hu : PerronLower (sublevel f R) (inside f R) P.weight u)
    (hx : x ∈ sublevel f R) (hne : x ≠ p) : u x + P.l x ≤ 0 := by
  obtain ⟨A,hA⟩ := (P.compact R).bddAbove_image hu.continuous
  obtain ⟨V,hV,ho,hp⟩ := _root_.mem_nhds_iff.mp (inter_mem (P.small (-A))
    (isOpen_compl_singleton.mem_nhds (show p ∈ ({x} : Set X)ᶜ from hne.symm)))
  let S := sublevel f R \ V
  have hS : IsCompact S := (P.compact R).diff ho
  have hn (y : X) (hy : y ∈ S) : y ≠ p := fun he => hy.2 (he.symm ▸ hp)
  have hc : ContinuousOn (u + P.l) S :=
    (hu.continuous.mono sdiff_subset).add (fun y hy => (P.cont y (hn y hy)).continuousWithinAt)
  have hs : x ∈ S := ⟨hx,fun h => (hV h).2 rfl⟩
  refine lower_le_on_compact hS hc ?_ hs
  intro z hz ht
  have hzi : z ∈ inside f R := by
    by_contra h
    exact ht.not_ge (add_nonpos (hu.boundary z hz.1 h) (P.nonpos z))
  have hg := hu.support z hzi
  rw [P.weight_of_ne (hn z hz)] at hg
  refine ⟨?_,hg⟩
  filter_upwards [(P.opened R).mem_nhds hzi,
    isOpen_compl_singleton.mem_nhds (show z ∈ ({p} : Set X)ᶜ from hn z hz),
    ((hu.continuous.continuousAt (mem_of_superset ((P.opened R).mem_nhds hzi) subset)).add
        (P.cont z (hn z hz))).eventually (Ioi_mem_nhds ht)] with y hy hne' hlt
  refine ⟨subset hy,fun h => ?_⟩
  have hy' : u y ≤ A := hA (mem_image_of_mem _ (subset hy))
  have hy'' := (hV h).1 hne'
  change 0 < u y + P.l y at hlt
  linarith

theorem bounded (hx : x ∈ inside f R) : BddAbove (values (sublevel f R) (inside f R) P.weight x) := by
  by_cases he : x = p
  · subst x
    let c := centered p
    obtain ⟨r,hr,ht,hD⟩ := c.small_disk (inter_mem ((P.opened R).mem_nhds hx)
      (P.compatible _ p hx))
    let D := c.e.symm '' closedBall 0 r
    let V := c.e.symm '' ball 0 r
    have hD' : IsCompact D := c.compact_disk ht
    have hsub : D ⊆ sublevel f R := fun _ hz => subset (hD hz).1
    have hp : p ∈ V := mem_of_mem_nhds (c.disk_nhds hr ht)
    have hn (z : X) (hz : z ∈ D \ V) : z ≠ p := fun h => hz.2 (h.symm ▸ hp)
    obtain ⟨C,hC⟩ := (hD'.diff (c.open_disk ht)).bddAbove_image
      (show ContinuousOn (-P.l) (D \ V) from fun z hz =>
        (P.cont z (hn z hz)).neg.continuousWithinAt)
    refine ⟨C,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    have hVD : V ⊆ D := image_mono ball_subset_closedBall
    refine lower_le_on_compact hD' (hu.continuous.mono hsub) ?_ (hVD hp)
    intro z hz hlt
    have hz' : z ∈ V := by
      by_contra h
      have hl : -P.l z ≤ C := hC (mem_image_of_mem _ (show z ∈ D \ V from ⟨hz,h⟩))
      linarith [P.upper hu (hsub hz) (hn z ⟨hz,h⟩)]
    have h := (hu.support z (hD hz).1).add (hD hz).2.2
    rw [weight_p] at h
    refine ⟨mem_of_superset ((c.open_disk ht).mem_nhds hz') hVD,h.congr ?_⟩
    filter_upwards with y
    simp
  refine ⟨-P.l x,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact le_neg_iff_add_nonpos.mpr (P.upper hu (subset hx) he)

theorem green_harmonic (hR : P.s < R) (hx : x ∈ inside f R) :
    HarmonicGerm (P.green R + P.weight x) x :=
  envelope_harmonic (P.compact R).isClosed (P.opened R) subset (P.compatible _)
    ⟨_,P.barrier_lower hR⟩ (fun _ hz => P.bounded hz) hx

theorem green_harmonic_near (hR : P.s < R) (hx : x ∈ inside f R)
    {z : X} (hw : HarmonicGerm (P.weight z - P.weight x) x) :
    HarmonicGerm (P.green R + P.weight z) x := by
  refine ((P.green_harmonic hR hx).add hw).congr ?_
  filter_upwards with y
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

theorem green_outside (hR : P.s < R) (hx : x ∈ inside f R) (hne : x ≠ p) :
    HarmonicGerm (P.green R + P.l) x := by
  rw [← P.weight_of_ne hne]
  exact P.green_harmonic hR hx

theorem green_lower (hR : P.s < R) (hx : x ∈ sublevel f R) :
    P.barrier R x ≤ P.green R x := by
  refine le_csSup ?_ ⟨_,P.barrier_lower hR,rfl⟩
  by_cases h : x ∈ inside f R
  · exact P.bounded h
  refine ⟨0,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact hu.boundary x hx h

theorem green_upper (hR : P.s < R) (hx : x ∈ sublevel f R) (hne : x ≠ p) :
    P.green R x + P.l x ≤ 0 := by
  apply le_neg_iff_add_nonpos.mp
  refine csSup_le ⟨_,_,P.barrier_lower hR,rfl⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  exact le_neg_iff_add_nonpos.mpr (P.upper hu hx hne)

theorem green_boundary (hR : P.s < R) (hx : ‖f x‖ = R) : P.green R x = 0 := by
  have h := P.green_lower hR (show x ∈ sublevel f R from hx.le)
  have he : x ≠ p := by
    intro he
    rw [he,P.zero,norm_zero] at hx
    exact (P.pos.trans hR).ne hx
  have h' := P.green_upper hR (show x ∈ sublevel f R from hx.le) he
  rw [P.outer _ (hR.le.trans_eq hx.symm),add_zero] at h'
  simp only [barrier,hx,max_eq_left hR.le,sub_self] at h
  exact h'.antisymm h

theorem green_continuous (hR : P.s < R) : ContinuousOn (P.green R) (sublevel f R) := by
  intro x hx
  rcases (show ‖f x‖ ≤ R from hx).eq_or_lt with h|h
  · have ht : x ≠ p := by
      intro he
      rw [he,P.zero,norm_zero] at h
      exact (P.pos.trans hR).ne h
    have hl : Tendsto (P.barrier R) (𝓝[sublevel f R] x) (𝓝 (P.green R x)) := by
      have hb := (P.barrier_lower hR).continuous x hx
      rw [P.green_boundary hR h,show (0:ℝ) = P.barrier R x by
        simp [barrier,h,max_eq_left hR.le]]
      exact hb
    have hu : Tendsto (-P.l) (𝓝[sublevel f R] x) (𝓝 (P.green R x)) := by
      rw [P.green_boundary hR h,show (0:ℝ) = (-P.l) x by
        simp [P.outer _ (hR.le.trans_eq h.symm)]]
      exact (P.cont x ht).neg.continuousWithinAt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact P.green_lower hR hy
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isOpen_compl_singleton.mem_nhds (show x ∈ ({p} : Set X)ᶜ from ht))] with y hy he
    exact le_neg_iff_add_nonpos.mpr (P.green_upper hR hy he)
  have hh := (P.green_harmonic hR (show x ∈ inside f R from h)).continuousAt
  have hw := (P.compatible (inside f R) x h).self_of_nhds.1
  exact (show ContinuousAt (P.green R) x by
    simpa using hh.sub hw).continuousWithinAt

end LogPole

end KahlerRigidity.Liu.Curve
