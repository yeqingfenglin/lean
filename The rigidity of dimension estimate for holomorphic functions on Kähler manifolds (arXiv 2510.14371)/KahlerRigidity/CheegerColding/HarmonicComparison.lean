import KahlerRigidity.CheegerColding.QuadraticLimit
import KahlerRigidity.CheegerColding.QuadraticTest
import KahlerRigidity.CheegerColding.SphereApproxCalculus

/-!
# Comparison with smooth harmonic functions on Euclidean balls

A smooth upper test of negative trace has a strictly larger quadratic
majorant of negative trace at the same point. Perturbing a harmonic
function by a negative squared radius gives the boundary comparison.
-/

noncomputable section
set_option autoImplicit false
namespace KahlerRigidity.CheegerColding
open Metric Filter Laplacian InnerProductSpace SphereApprox
open scoped Topology ContDiff RealInnerProductSpace

variable {k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)

theorem QuadraticComparison.smooth {F : E → ℝ} (h : QuadraticComparison F)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x : E)
    (hmax : IsLocalMax (fun z => F z - f z) x) : 0 ≤ (Δ f) x := by
  by_contra! hn
  obtain ⟨m,v,c,b,hv,htr,R,hR,hq⟩ := quadratic_majorant f hf x hn
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hmax
  apply htr.not_ge
  refine h x (min R r) (lt_min hR hr) m v c b hv (fun z hz hne => ?_)
  have h₁ := hq z (closedBall_subset_closedBall (min_le_left ..) hz) hne
  have h₂ : F z - f z ≤ F x - f x := hb (closedBall_subset_closedBall (min_le_right ..) hz)
  linarith only [h₁,h₂]

/-- Comparison for the full closed ball. -/
theorem QuadraticComparison.boundary {F : E → ℝ} (h : QuadraticComparison F)
    (hk : 0 < k) (hF : Continuous F)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hΔ : ∀ x, (Δ f) x = 0)
    {R ε : ℝ} (hR : 0 < R) (hs : ∀ x ∈ sphere (0 : E) R, F x - f x ≤ ε)
    (z : E) (hz : z ∈ closedBall (0 : E) R) : F z - f z ≤ ε := by
  by_contra! hgt
  let a := (F z - f z - ε) / (2 * R^2)
  have ha : 0 < a := div_pos (sub_pos.mpr hgt) (by positivity)
  have hl : a * R^2 < F z - f z - ε := by
    unfold a
    field_simp
    linarith
  let g := f - a • quad (0 : E)
  have hg : ContDiff ℝ ∞ g := hf.sub (contDiff_const.smul (quad_smooth _))
  have H (x : E) : F x - g x = F x - f x + a * ‖x‖^2 := by
    simp only [g,quad,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_zero]; ring
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    ⟨z,hz⟩ (hF.sub hg.continuous).continuousOn
  have hi : x ∈ ball (0 : E) R := by
    rcases (mem_closedBall.mp hx).eq_or_lt with hxe|hxe
    · have he := hs x (mem_sphere.mpr hxe)
      rw [dist_zero_right] at hxe
      have hc : F z - g z ≤ F x - g x := hm hz
      rw [H,H,hxe] at hc
      linarith only [hl, he, hc, mul_nonneg ha.le (sq_nonneg ‖z‖)]
    · exact mem_ball.mpr hxe
  have hh := h.smooth g hg x (hm.isLocalMax
    (mem_of_superset (isOpen_ball.mem_nhds hi) ball_subset_closedBall))
  have hle : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hq : ContDiffAt ℝ 2 (quad (0 : E)) x :=
    ((quad_smooth _).of_le hle).contDiffAt
  have ht : ContDiffAt ℝ 2 f x := (hf.of_le hle).contDiffAt
  have has : ContDiffAt ℝ 2 (a • quad (0 : E)) x := contDiffAt_const.smul hq
  unfold g at hh
  rw [ht.laplacian_sub has,laplacian_smul a hq,hΔ,quad_lap,
    finrank_euclideanSpace_fin,smul_eq_mul] at hh
  exact (sub_neg.mpr (show (0:ℝ) < a * (2 * (k:ℝ)) by positivity)).not_ge hh

end KahlerRigidity.CheegerColding
