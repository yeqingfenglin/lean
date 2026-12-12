import HessianEstimates.Classical
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The sign of a classical admissible Dirichlet potential

A one-dimensional second derivative test, followed by a quadratic
perturbation, proves the weak maximum principle needed for the Lᵖ estimate.
-/

noncomputable section
namespace HessianEstimates.Classical
open MeasureTheory Set Filter Laplacian InnerProductSpace
open scoped Topology RealInnerProductSpace

variable {n k : ℕ} {Ω : Set (Space n)} {u : Space n → ℝ}

private theorem second_nonpos {g : ℝ → ℝ} {a : ℝ}
    (hg : IsLocalMax g 0) (hc : ContinuousAt g 0) (hd : HasDerivAt (deriv g) a 0) :
    a ≤ 0 := by
  by_contra! ha
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < deriv g r ∧ g r ≤ g 0 := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (lt_mem_nhds ha),
      self_mem_nhdsWithin, (show ∀ᶠ r in 𝓝[>] (0 : ℝ), g r ≤ g 0 from
        (show ∀ᶠ r in 𝓝 (0 : ℝ), g r ≤ g 0 from hg).filter_mono nhdsWithin_le_nhds)] with r hr hr0 hr'
    change 0 < r⁻¹ * (deriv g (0 + r) - deriv g 0) at hr
    rw [zero_add, hg.deriv_eq_zero, sub_zero] at hr
    exact ⟨pos_of_mul_pos_right hr (inv_nonneg.mpr (mem_Ioi.mp hr0).le), hr'⟩
  obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hp
  have hmono : StrictMonoOn g (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      rcases hx.1.eq_or_lt with h0 | h0
      · rw [← h0]
        exact hc.continuousWithinAt
      · exact (differentiableAt_of_deriv_ne_zero
          (h (show x ∈ Ioc 0 b from ⟨h0, hx.2⟩)).1.ne').continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x hx => (h (Ioo_subset_Ioc_self hx)).1
  exact (hmono (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb).not_ge
    (h (right_mem_Ioc.mpr hb)).2

theorem hessian_nonpos {x : Space n} (hu : ContDiffAt ℝ 2 u x)
    (hm : IsLocalMax u x) (v : Space n) :
    iteratedFDeriv ℝ 2 u x ![v,v] ≤ 0 := by
  let line : ℝ → Space n := fun t => x + t • v
  have hd (t : ℝ) : HasDerivAt line v t := by
    simpa only [line, one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hz : line 0 = x := by simp [line]
  have ht : Tendsto line (𝓝 0) (𝓝 x) := hz ▸ (hd 0).continuousAt.tendsto
  have hmax : IsLocalMax (u ∘ line) 0 := by
    filter_upwards [ht.eventually hm] with t he
    simpa only [Function.comp_apply, hz] using he
  have hc : ContinuousAt (u ∘ line) 0 := by
    exact (show ContinuousAt u (line 0) by rw [hz]; exact hu.continuousAt).comp
      (hd 0).continuousAt
  apply second_nonpos hmax hc
  have he : deriv (u ∘ line) =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ u (line t) v := by
    filter_upwards [ht.eventually ((hu.of_le (m := 1) (by norm_num)).eventually (by simp))]
      with t h
    exact ((h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hD : HasFDerivAt (fun y => fderiv ℝ u y v)
      ((fderiv ℝ (fderiv ℝ u) x).flip v) (line 0) := by
    rw [hz]
    have h := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    simpa using h.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [iteratedFDeriv_two_apply]
  exact hD.comp_hasDerivAt 0 (hd 0)

theorem laplacian_at_max {x : Space n} (hu : ContDiffAt ℝ 2 u x)
    (hm : IsLocalMax u x) : Δ u x ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  exact Finset.sum_nonpos fun _ _ => hessian_nonpos hu hm _

theorem laplacian_norm_squared (x : Space n) :
    Δ (fun y : Space n => ‖y‖ ^ 2) x = n * (2 : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  have he (i : Fin n) : iteratedFDeriv ℝ 2 (fun y : Space n => ‖y‖ ^ 2) x ![b i, b i] = 2 := by
    rw [iteratedFDeriv_two_apply, fderiv_norm_sq]
    rw [show fderiv ℝ (2 • ⇑(innerSL ℝ (E := Space n))) x = 2 • innerSL ℝ from
      (2 • (innerSL ℝ (E := Space n))).hasFDerivAt.fderiv]
    simp [two_smul]
    change ⟪b i, b i⟫ + ⟪b i, b i⟫ = 2
    norm_num [real_inner_self_eq_norm_sq, b.norm_eq_one]
  simp [he]

theorem nonpositive (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hn : 0 < n) (hk : 0 < k) (hu : Regular Ω k u)
    (hz : ∀ x ∈ frontier Ω, u x = 0) : ∀ x ∈ Ω, u x ≤ 0 := by
  intro z hz'
  by_contra! hpos
  obtain ⟨R, hR, hR'⟩ := hb.closure.exists_pos_norm_lt
  let ε := u z / R ^ 2
  have hε : 0 < ε := div_pos hpos (pow_pos hR 2)
  let q := fun x : Space n => ‖x‖ ^ 2
  have hq : ContDiff ℝ 2 q := contDiff_id.norm_sq ℝ
  let w := u + ε • q
  have hc : ContinuousOn w (closure Ω) := hu.continuous.add (hq.continuous.const_smul ε).continuousOn
  obtain ⟨y, hy, hmax⟩ := hb.isCompact_closure.exists_isMaxOn ⟨z, subset_closure hz'⟩ hc
  have hle : u z ≤ w y := le_trans
    (le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg ‖z‖))) (hmax (subset_closure hz'))
  have hyΩ : y ∈ Ω := by
    by_contra hnot
    have he := hz y ⟨hy, fun h => hnot (interior_subset h)⟩
    have hsub := mul_lt_mul_of_pos_left (sq_lt_sq₀ (norm_nonneg y) hR.le |>.mpr (hR' y hy)) hε
    rw [show ε * R ^ 2 = u z from div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')] at hsub
    change u z ≤ u y + ε * ‖y‖ ^ 2 at hle
    linarith
  have hud := (hu.admissible.1 y hyΩ).contDiffAt (hΩ.mem_nhds hyΩ)
  have hloc := hmax.isLocalMax (mem_of_superset (hΩ.mem_nhds hyΩ) subset_closure)
  have ham := laplacian_at_max (hud.add (hq.const_smul ε).contDiffAt) hloc
  have hl := hu.admissible.2 1 one_pos hk y hyΩ
  rw [S_one] at hl
  change Δ (u + ε • q) y ≤ 0 at ham
  have he : ContDiffAt ℝ 2 (ε • q) y := (hq.const_smul ε).contDiffAt
  rw [hud.laplacian_add he,
    laplacian_smul ε hq.contDiffAt, smul_eq_mul, show Δ q y = _ from laplacian_norm_squared y] at ham
  exact (add_pos_of_nonneg_of_pos hl (by positivity)).not_ge ham

end HessianEstimates.Classical

