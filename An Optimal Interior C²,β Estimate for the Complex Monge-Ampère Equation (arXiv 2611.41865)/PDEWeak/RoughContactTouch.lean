import PDEWeak.RoughContactTrace
import PDEWeak.RoughContactInverse

/-!
# The lower touching function of Section 4

At the interior maximum of the two-scale error, divide the barrier
by 1 + A. Its complex Hessian dominates the short-scale Hessian
plus twice the maximum times the identity, after multiplying back
by 1 + A. Bedford–Taylor comparison applies to this normalized test.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Filter Metric Set MeasureTheory InteriorCMA InteriorCMA.Density
open scoped Topology ComplexOrder ContDiff MatrixOrder ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian complexHessian_add complexHessian_smul)
noncomputable section
namespace PDEWeak.RoughContact
variable {n : ℕ} {o x p : ComplexModel n} {u f g : ComplexModel n → ℝ}
  {a b c h t r m K κ θ M G D L I α δ A : ℝ}
local notation "X" => ComplexModel n

theorem touching_matrix (laws : GreenLaws o u g)
    (hx : x ∈ ball o 1) (ht : 0 < t) (ht' : t ≤ 1/2) (hh : 0 < h) (hh' : h ≤ 1/2)
    (hT : (averageHessian u t x).PosDef)
    (hH : (averageHessian u h x - b • (1 : Herm n)).PosSemidef)
    (hb : 0 < b) (hM : 0 < M) (hA : A = 4*M/b)
    (he : barrier (green u) t h A (2*M) c o x = (1+A) * u x)
    (hle : ∀ z ∈ closedBall o 1, barrier (green u) t h A (2*M) c o z ≤ (1+A) * u z) :
    let φ := (1+A)⁻¹ • barrier (green u) t h A (2*M) c o
    let P := complexHessian φ x
    P.PosDef ∧ P.det.re ≤ g x ^ n ∧
      ((1+A) • P - (averageHessian u t x + (2*M) • (1 : Herm n))).PosSemidef := by
  intro φ P
  let T := averageHessian u t x
  let H := averageHessian u h x
  let q := barrier (green u) t h A (2*M) c o
  have hAp : 0 < A := hA.symm ▸ (show 0 < 4*M/b by positivity)
  have hden : 0 < 1+A := by positivity
  have h₁ := laws.smooth t ht ht' x hx
  have h₂ := laws.smooth h hh hh' x hx
  have h₃ : ContDiffAt ℝ 2 (A • green u h) x := h₂.const_smul A
  have h₄ : ContDiffAt ℝ 2 (green u t + A • green u h) x := h₁.add h₃
  obtain ⟨hd,hHess⟩ := tilt_hessian h₄ o (2*M) c
  rw [complexHessian_add h₁ h₃,complexHessian_smul h₂] at hHess
  have hdq : ContDiffAt ℝ 2 q x := hd
  have heq : complexHessian q x = T + A • H - (2*M) • (1 : Herm n) := hHess
  have hφ : ContDiffAt ℝ 2 φ x := hdq.const_smul ((1+A)⁻¹)
  have hp : P = (1+A)⁻¹ • complexHessian q x := complexHessian_smul hdq _
  have hslack : (complexHessian q x - (T + (2*M) • (1 : Herm n))).PosSemidef := by
    have hAb : A*b = 4*M := by rw [hA,div_mul_cancel₀ _ hb.ne']
    rw [heq,show T + A • H - (2*M) • (1 : Herm n) - (T + (2*M) • (1 : Herm n)) =
        A • (H - b • (1 : Herm n)) by
      rw [smul_sub,smul_smul,hAb]
      module]
    exact hH.smul hAp.le
  have hpos : (complexHessian q x).PosDef := by
    have h₅ := (hT.add_posSemidef (Matrix.PosSemidef.one.smul
      (by positivity : 0 ≤ 2*M))).add_posSemidef hslack
    rwa [add_sub_cancel] at h₅
  have hP : P.PosDef := hp.symm ▸ hpos.smul (by positivity : 0 < (1+A)⁻¹)
  refine ⟨hP,laws.comparison.lower_test hx (laws.usc _ hx) hφ hP ?_ ?_,?_⟩
  · change (1+A)⁻¹ * barrier (green u) t h A (2*M) c o x = _
    rw [he,inv_mul_cancel_left₀ hden.ne']
  · filter_upwards [isOpen_ball.eventually_mem hx] with z hz
    exact (inv_mul_le_iff₀ hden).mpr (hle z (ball_subset_closedBall hz))
  rw [hp,smul_inv_smul₀ hden.ne']
  exact hslack

end PDEWeak.RoughContact
