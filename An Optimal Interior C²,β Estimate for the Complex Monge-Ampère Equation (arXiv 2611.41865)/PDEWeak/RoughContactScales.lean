import PDEWeak.RoughContactParameters
import InteriorCMA.Results

/-!
# Scale estimates with the gradient constant of Proposition 4.1

Only the lower bound of the Green mean of g is used to get the
spectral floor. No estimate for the determinant deficit is needed.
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

structure Scales (o : X) (u : X → ℝ) (α m K : ℝ) : Prop where
  cont : ∀ t, 0 < t → t ≤ 1/2 → ContinuousOn (error u (green u) t) (closedBall o 1)
  point : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1,
    0 ≤ error u (green u) t z ∧ error u (green u) t z ≤ K*t^(2-(1-α)) ∧
    (averageHessian u t z).PosDef ∧ m^n ≤ (averageHessian u t z).det.re ∧
    (averageHessian u t z -
      (m^n/K^(n-1)*t^(((n:ℝ)-1)*(1-α))) • (1 : Herm n)).PosSemidef ∧
    (averageHessian u t z).trace.re ≤ K*t^(-(1-α)) ∧
    error u (green u) t z ≤ t^2/(n:ℝ)*(averageHessian u t z).trace.re

theorem Bounds.scales (P : Bounds n α m G D K κ) (laws : GreenLaws o u g)
    (grad : GradientBound u (ball o 2) α (K/(n:ℝ))) (root : RootBound o g m G 2 D) :
    Scales o u α m K := by
  have hn : 0 < n := by have := P.dim; omega
  let _ : NeZero n := ⟨hn.ne'⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm := P.pos
  have hK := P.parameters.Kpos
  have hB : 0 < K/(n:ℝ) := by positivity
  have hα := (alpha_positive P.dim P.threshold).le
  refine ⟨fun t ht _ => ((continuous_green laws.continuous ht.le).sub
      laws.continuous).continuousOn, ?_⟩
  intro t ht ht1 z hz
  have hsub := interior_inclusion hz ht1
  have hz' := hsub (mem_closedBall_self ht.le)
  have hi := radial_integrable laws.continuous z t
  have hlow := green_lower ht hi (fun s hs => (laws.submean t ht ht1 z hz s hs).1)
  have hhigh := green_upper ht hi (fun s hs => (laws.submean t ht ht1 z hz s hs).2)
  have hsph := sphere_taylor_upper laws.continuous ht hB.le hα
    (fun y hy => grad.diff y (hsub hy)) (fun y hy => grad.holder z hz' y (hsub hy))
  have htrace := laws.trace_identity t ht ht1 z hz
  have htaylor : sphereMean u t z - u z ≤ (K/(n:ℝ))*t^(2-(1-α)) := by
    rw [show 2-(1-α) = 1+α by ring]
    exact hsph
  have htr : (averageHessian u t z).trace.re ≤ (n:ℝ)*(K/(n:ℝ))*t^(-(1-α)) := by
    rw [htrace, sub_eq_add_neg (2:ℝ), Real.rpow_add ht, Real.rpow_two] at htaylor
    apply le_of_mul_le_mul_left _ (show 0 < t^2/(n:ℝ) by positivity)
    apply htaylor.trans
    exact le_of_eq (by field_simp)
  have hpsd := laws.positive t ht ht1 z hz
  obtain ⟨hgm,_⟩ := root.lower t ht ht1 z hz
  have hgp := hm.trans_le hgm
  have hd := mixed_trace_det hn hpsd hgp.le (laws.mixed t ht ht1 z hz)
  have hfloor := (pow_le_pow_left₀ hm.le hgm n).trans hd
  have hpos : (averageHessian u t z).PosDef := by
    apply hpsd.posDef_iff_isUnit.mpr
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    intro he
    rw [he, Complex.zero_re] at hfloor
    exact (pow_pos hm n).not_ge hfloor
  have hspec := InteriorCMA.scaled_floor hn hB ht hpsd hfloor htr
  rw [mul_div_cancel₀ _ hn'.ne'] at hspec htr
  refine ⟨sub_nonneg.mpr hlow, ?_, hpos, hfloor, hspec, htr, ?_⟩
  · have hle := div_le_self hK.le (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    exact ((sub_le_sub hhigh le_rfl).trans htaylor).trans
      (mul_le_mul_of_nonneg_right hle (by positivity))
  · rw [← htrace]
    exact sub_le_sub hhigh le_rfl

end PDEWeak.RoughContact
