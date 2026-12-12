import CriticalMT.DiscSmooth
import CriticalMT.DiscInterior
import CriticalMT.DiscTransfer
import KEBall.BrezisMerleDiscDilation
import KEBall.CegrellSubextensionComparison

/-!
# Weak Brezis–Merle estimate on the unit disc for E₀ potentials

The Laplacian and dilation computations use the normalizations of
`KEBall.BrezisMerleDiscMass` and `KEBall.BrezisMerleDiscDilation`
in KE-ball-symmetry-lean (Apache 2.0).
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Laplacian Topology

namespace CriticalMT

open KEBall KEBall.BedfordTaylor KEBall.BrezisMerle KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsSmoothPshOn smoothMeasure)

private theorem disc_mass_interior {u : E 1 → ℝ} (hu : ContDiff ℝ ∞ u) {r : ℝ}
    (hΔ : ∀ x ∈ ball (0 : E 1) r, 0 ≤ Δ u x) :
    d0TopMeasure u (ball (0 : E 1) r) =
      ENNReal.ofReal ((∫ y in ball (0 : E 1) r, Δ u y) / (4 * Real.pi)) := by
  have hB : MeasurableSet (ball (0 : E 1) r) := measurableSet_ball
  have hΔi : IntegrableOn (Δ u) (ball (0 : E 1) r) :=
    ((continuous_laplacian (hu.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E 1) r)).mono_set ball_subset_closedBall
  have hΔ₀ : 0 ≤ᵐ[(volume : Measure (E 1)).restrict (ball 0 r)] Δ u :=
    (ae_restrict_mem hB).mono hΔ
  rw [d0TopMeasure_eq_density, volume0, withDensity_smul_measure, Measure.smul_apply,
    smul_eq_mul, withDensity_apply _ hB]
  simp only [Nat.factorial_one, Nat.cast_one, pow_one]
  simp_rw [complexHessian_det_re_eq_laplacian_div_four hu.contDiffAt]
  rw [← ofReal_integral_eq_lintegral_ofReal (hΔi.div_const 4)
      (hΔ₀.mono fun _ hx => div_nonneg hx (by norm_num)),
    integral_div, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hp := Real.pi_pos
  field_simp

private theorem disc_weak_subball {u : E 1 → ℝ} (hu : ContDiff ℝ ∞ u)
    {r δ : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hBoundary : ∀ x ∈ sphere (0 : E 1) r, -δ ≤ u x)
    (hΔ : ∀ x ∈ ball (0 : E 1) r, 0 ≤ Δ u x)
    {t b : ℝ} (ht : 0 < t)
    (hMass : d0TopMeasure u (ball (0 : E 1) r) ≤ ENNReal.ofReal t)
    {S : Set (E 1)} (hS : MeasurableSet S) (hSB : S ⊆ ball 0 r)
    (hsub : ∀ x ∈ S, u x + δ ≤ -b) :
    (volume0 1 S).toReal ≤ Real.exp 1 * Real.exp (-b / t) := by
  let L : E 1 →L[ℝ] E 1 := r • ContinuousLinearMap.id ℝ (E 1)
  let w (x : E 1) := u (r • x)
  have hu₂ := hu.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hw : ContDiff ℝ 2 w := hu₂.comp L.contDiff
  have hB (x : E 1) (hx : x ∈ unitSphere 1) : -δ ≤ w x := by
    apply hBoundary
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hx, mul_one]
  have hD (x : E 1) (hx : x ∈ unitBall 1) : 0 ≤ Δ w x := by
    rw [show Δ w x = r ^ 2 * Δ u (r • x) from laplacian_dilate_disc hu₂ r x]
    apply mul_nonneg (sq_nonneg r)
    apply hΔ
    apply mem_ball_zero_iff.mpr
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hx)
  rw [disc_mass_interior hu hΔ, ← discMass_dilate hu₂ hr] at hMass
  have hM : discMass w ≤ t := (ENNReal.ofReal_le_ofReal_iff ht.le).mp hMass
  apply (disc_volume_dilate hS hr hr₁).trans
  apply disc_weak_smooth hw hB hD ht hM (L.continuous.measurable hS) _ (fun x hx => hsub _ hx)
  intro x hx
  have h : ‖r • x‖ < r := mem_ball_zero_iff.mp (hSB hx)
  rw [norm_smul, Real.norm_of_nonneg hr.le] at h
  exact mem_ball_zero_iff.mpr ((mul_lt_mul_iff_right₀ hr).mp (h.trans_eq (mul_one _).symm))

private theorem smoothMeasure_congr_fun {V : Opens (ComplexModel 1)}
    {u q : ComplexModel 1 → ℝ} (hu : IsSmoothPshOn V u) (hq : IsSmoothPshOn V q)
    (he : u = q) : smoothMeasure V u hu = smoothMeasure V q hq := by
  subst q
  rfl

private theorem disc_weak_model {V : Opens (ComplexModel 1)}
    {q : ComplexModel 1 → ℝ} (hq : IsSmoothPshOn V q) (hqC : ContDiff ℝ ∞ q)
    {r δ : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hV : closedBall 0 r ⊆ (V : Set (ComplexModel 1)))
    (hBoundary : ∀ z ∈ sphere (0 : ComplexModel 1) r, -δ ≤ q z)
    {t b : ℝ} (ht : 0 < t)
    (hMass : smoothMeasure V q hq (closedBall 0 r) ≤ ENNReal.ofReal t)
    {S : Set (E 1)} (hS : MeasurableSet S) (hSB : S ⊆ ball 0 r)
    (hsub : ∀ x ∈ S, q (complexCoordinates 1 x) + δ ≤ -b) :
    (volume0 1 S).toReal ≤ Real.exp 1 * Real.exp (-b / t) := by
  let e := complexCoordinates 1
  let v : E 1 → ℝ := q ∘ e
  have hv : ContDiff ℝ ∞ v := hqC.comp e.toContinuousLinearEquiv.contDiff
  have hEq : v ∘ e.symm = q := by
    funext z
    simp only [v, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  have hV' (x : E 1) (hx : x ∈ ball (0 : E 1) r) : e x ∈ closedBall 0 r := by
    rw [mem_closedBall_zero_iff, e.norm_map]
    exact (mem_ball_zero_iff.mp hx).le
  have hΔ (x : E 1) (hx : x ∈ ball (0 : E 1) r) : 0 ≤ Δ v x := by
    have hH : (complexHessian v x).PosSemidef := by
      rw [← complexHessian_coordinates hv.contDiffAt, hEq]
      exact hq.2.2 _ (hV (hV' x hx))
    have h := (Complex.nonneg_iff.mp hH.det_nonneg).1
    rw [complexHessian_det_re_eq_laplacian_div_four hv.contDiffAt] at h
    linarith
  have hvS : IsSmoothPshOn V (v ∘ e.symm) := hEq.symm ▸ hq
  have hM : d0TopMeasure v (ball (0 : E 1) r) ≤ ENNReal.ofReal t := by
    rw [← smoothMeasure_congr_fun hvS hq hEq,
      ← map_d0TopMeasure_restrict_eq_smoothMeasure V hvS,
      Measure.map_apply e.continuous.measurable measurableSet_closedBall,
      Measure.restrict_apply (e.continuous.measurable measurableSet_closedBall)] at hMass
    refine le_trans (measure_mono ?_) hMass
    exact fun x hx => ⟨hV' x hx, hV (hV' x hx)⟩
  apply disc_weak_subball hv hr hr₁ _ hΔ ht hM hS hSB hsub
  intro x hx
  apply hBoundary
  rw [mem_sphere_zero_iff_norm, e.norm_map]
  exact mem_sphere_zero_iff_norm.mp hx

/-- Sharp rate in the weak exponential area estimate, with an absolute
prefactor, valid for every positive upper bound on the total mass. -/
theorem disc_weak {u : ComplexModel 1 → ℝ} (hu : IsE0 (complexUnitBall 1) u)
    {t b : ℝ} (ht : 0 < t)
    (hMass : topMeasure hu.locallyBoundedPsh univ ≤ ENNReal.ofReal t)
    {S : Set (E 1)} (hS : MeasurableSet S) (hSB : S ⊆ unitBall 1)
    (hsub : ∀ x ∈ S, u (complexCoordinates 1 x) ≤ -b) :
    (volume0 1 S).toReal ≤ Real.exp 1 * Real.exp (-b / t) := by
  let e := complexCoordinates 1
  apply disc_bound_limit (u := u ∘ e) ht hS hSB hsub
  intro δ hδ hδb
  have hc : IsCompact (closure (complexUnitBall 1 : Set (ComplexModel 1))) :=
    (isCompact_closedBall (0 : ComplexModel 1) 1).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  obtain ⟨K, hK, hKB, hlow⟩ := hu.exists_compact_sublevel hc hδ
  obtain ⟨s, hs, hKs⟩ := exists_lt_subset_ball hK.isClosed
    (show K ⊆ ball (0 : ComplexModel 1) 1 from hKB)
  obtain ⟨r, hsr, hr₁⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by norm_num) hs)
  have hr := (max_lt_iff.mp hsr).1
  have hKr : K ⊆ ball (0 : ComplexModel 1) r :=
    hKs.trans (ball_subset_ball (max_lt_iff.mp hsr).2.le)
  have hSr : S ⊆ ball (0 : E 1) r := by
    intro x hx
    have hxB : e x ∈ complexUnitBall 1 := by
      change x ∈ e ⁻¹' (complexUnitBall 1 : Set (ComplexModel 1))
      simpa only [e, preimage_complexUnitBall] using hSB hx
    have hxK : e x ∈ K := by
      by_contra hxK
      exact (not_le.mpr ((hsub x hx).trans_lt (neg_lt_neg hδb))) (hlow _ ⟨hxB, hxK⟩)
    rw [mem_ball_zero_iff, ← e.norm_map]
    exact mem_ball_zero_iff.mp (hKr hxK)
  obtain ⟨A, hA, hKA, hAB, hAc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_closedBall (0 : ComplexModel 1) r) (complexUnitBall 1).isOpen
    (closedBall_subset_ball hr₁)
  let V : Opens (ComplexModel 1) := ⟨A, hA⟩
  obtain ⟨q, hq, hqC, hm⟩ := interior_mass_approximation (V := V) hu.locallyBoundedPsh
    ⟨hAc, hAB⟩ (isCompact_closedBall _ r) hKA ht hδ hMass
  have hSV (x : E 1) (hx : x ∈ S) : e x ∈ V := by
    apply hKA
    rw [mem_closedBall_zero_iff, e.norm_map]
    exact (mem_ball_zero_iff.mp (hSr hx)).le
  refine ⟨fun j => q j ∘ e, fun j => (hqC j).continuous.comp e.continuous,
    fun x hx => hq.2.1 _ (hSV x hx), fun x hx => hq.2.2 _ (hSV x hx), ?_⟩
  filter_upwards [hm] with j hj
  intro T hT hTS hTq
  refine disc_weak_model (hq.1 j) (hqC j) hr hr₁ hKA ?_ (add_pos ht hδ) hj hT
    (hTS.trans hSr) hTq
  intro z hz
  have hzV : z ∈ V := hKA (sphere_subset_closedBall hz)
  have hzB := hAB (subset_closure hzV)
  have hzK : z ∉ K := fun h => (mem_ball_zero_iff.mp (hKr h)).ne
    (mem_sphere_zero_iff_norm.mp hz)
  exact (hlow _ ⟨hzB, hzK⟩).trans (le_of_tendsto (hq.2.2 z hzV)
    ((eventually_ge_atTop j).mono fun _ h => hq.2.1 z hzV h))

end CriticalMT

