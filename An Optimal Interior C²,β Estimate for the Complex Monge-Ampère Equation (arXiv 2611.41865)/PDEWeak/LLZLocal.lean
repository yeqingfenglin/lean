import PDEWeak.LLZFullNorm

/-!
# Local versions of the two Hölder estimates

Only the data on a neighborhood of the point matter. Shrinking within a
closed ball supplies upper bounds and a positive lower density bound.
This also covers unbounded domains and densities with zero infimum.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Metric Set TopologicalSpace Filter InteriorCMA MeasureTheory
open scoped NNReal ENNReal Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocalBedfordTaylorMeasure)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {α β : ℝ}
local notation "X" => ComplexModel n
variable {Ω : Opens (ComplexModel n)} {u f : ComplexModel n → ℝ} {p : ComplexModel n}

/-- Two-point Hölder control of the Hessian on a neighborhood.
The density need only be positive at the given point. -/
theorem DomainEstimate.near (est : DomainEstimate n α β) (hα : 0 ≤ α) (hβ : 0 < β)
    (hp : p ∈ Ω) (he : BTSolution Ω u f) (hpos : 0 < f p)
    (hu : ContDiffOn ℝ 1 u Ω)
    (hg : ∃ K : ℝ≥0, ∃ s ∈ 𝓝 p, HolderOnWith K α.toNNReal (fderiv ℝ u) s)
    (hf : ∃ L : ℝ≥0, ∃ t ∈ 𝓝 p, HolderOnWith L β.toNNReal f t) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ball p r ⊆ Ω ∧ C2BetaBound u (ball p r) β C := by
  obtain ⟨K,s,hs,hgs⟩ := hg
  obtain ⟨L,t,ht,hft⟩ := hf
  have hfc := hft.continuousOn (Real.toNNReal_pos.mpr hβ)
  have hlow : {z | f p / 2 < f z} ∈ 𝓝 p :=
    (hfc.continuousAt ht) (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨r,hr,hsr⟩ := (nhds_basis_closedBall (x := p)).mem_iff.mp
    (inter_mem (Ω.isOpen.mem_nhds hp) (inter_mem hs (inter_mem ht hlow)))
  have hi : closedBall p r ⊆ Ω := fun _ hx => (hsr hx).1
  have hj : closedBall p r ⊆ t := fun _ hx => (hsr hx).2.2.1
  have hk := isCompact_closedBall p r
  obtain ⟨U,hU⟩ := hk.exists_bound_of_continuousOn
    ((hu.continuousOn.abs.add (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).norm).mono hi)
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (hfc.mono hj)
  let V : Opens X := ⟨ball p r,isOpen_ball⟩
  have hv : V ≤ Ω := ball_subset_closedBall.trans hi
  have hi' (x : X) (hx : x ∈ V) := hsr (ball_subset_closedBall hx)
  have hd : InteriorData V u f α β K (f p/2) M L |U| := by
    refine ⟨he.restrict hv,?_,⟨?_,?_⟩,?_,?_⟩
    · intro z hz
      have hh := hU z (ball_subset_closedBall hz)
      rw [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (abs_nonneg (u z))
        (norm_nonneg (fderiv ℝ u z)))] at hh
      exact hh.trans (le_abs_self U)
    · exact fun z hz => (hu.contDiffAt (Ω.isOpen.mem_nhds (hv hz))).differentiableAt one_ne_zero
    · intro x hx y hy
      simpa only [dist_eq_norm,Real.coe_toNNReal _ hα] using
        hgs.dist_le (hi' y hy).2.1 (hi' x hx).2.1
    · intro z hz
      have hl : f p / 2 < f z := (hi' z hz).2.2.2
      exact ⟨hl.le,(le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using hM z (ball_subset_closedBall hz))⟩
    · intro x hx y hy
      rw [abs_sub_comm]
      simpa only [Real.dist_eq (f y) (f x),Real.coe_toNNReal _ hβ.le] using
        hft.dist_le (hi' y hy).2.2.1 (hi' x hx).2.2.1
  have hr' : 0 < r/2 := half_pos hr
  obtain ⟨C,hC,h⟩ := (est _ _ _ _ _ K.coe_nonneg (half_pos hpos) L.coe_nonneg
    (abs_nonneg U)).2.2 _ hr'
  refine ⟨_,C,hr',hC,(ball_subset_ball (half_le_self hr.le)).trans hv,h V _ ?_ u f hd⟩
  intro z hz y hy
  exact mem_ball.mpr (by linarith [mem_ball.mp hz,mem_ball.mp hy,dist_triangle y z p])

/-- Measurability and the sign of the density follow from positive
continuous data. No extension across the boundary is involved. -/
theorem BTSolution.of_continuous_density
    (he : IsLocalBedfordTaylorMeasure Ω u (determinantMeasure Ω f))
    (hc : ContinuousOn f Ω) (hpos : ∀ z ∈ Ω, 0 < f z) : BTSolution Ω u f := by
  refine ⟨?_,hc.aemeasurable Ω.isOpen.measurableSet,he⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
  exact (hpos z hz).le

/-- Li–Li–Zhang for local Hölder data, without a global finite norm or
a common positive lower bound on the density. -/
theorem li_li_zhang_local (hn : 0 < n)
    (hα : 0 < α) (hα1 : α < 1)
    (hβ : 1-α/((n:ℝ)*(2+α)-1) < β) (hβ1 : β < 1)
    (he : IsLocalBedfordTaylorMeasure Ω u (determinantMeasure Ω f))
    (hu : ContDiffOn ℝ 1 u Ω) (hpos : ∀ z ∈ Ω, 0 < f z)
    (hg : ∀ x ∈ Ω, ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, HolderOnWith K β.toNNReal (fderiv ℝ u) s)
    (hf : ∀ x ∈ Ω, ∃ L : ℝ≥0, ∃ t ∈ 𝓝 x, HolderOnWith L α.toNNReal f t) :
    ∀ x ∈ Ω, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ball x r ⊆ Ω ∧ C2BetaBound u (ball x r) α C := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : α < (n:ℝ)*(2+α)-1 := by nlinarith
  have hβ0 : 0 ≤ β := (sub_nonneg.mpr ((div_le_one (hα.trans hd)).mpr hd.le)).trans hβ.le
  have hc : ContinuousOn f Ω := by
    intro x hx
    obtain ⟨L,t,ht,hl⟩ := hf x hx
    exact ((hl.continuousOn (Real.toNNReal_pos.mpr hα)).continuousAt ht).continuousWithinAt
  have hs := BTSolution.of_continuous_density he hc hpos
  exact fun x hx => (li_li_zhang_domain hn hβ hβ1 hα hα1).near
    hβ0 hα hx hs (hpos x hx) hu (hg x hx) (hf x hx)

end PDEWeak
