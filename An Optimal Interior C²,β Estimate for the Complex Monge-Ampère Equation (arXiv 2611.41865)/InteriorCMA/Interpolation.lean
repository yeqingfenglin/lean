import InteriorCMA.Differences
import InteriorCMA.Analysis

/-!
# Interpolation between the error and the real Hessian of the regularization

If |G_t u − u| ≤ C t^(2−τδ) and ‖D²G_t u‖ ≤ K t^(−δ), take
t = h^σ, σ = 2 / (2 + (1 − τ)δ), to estimate second differences of u.
This bypasses the potential-theoretic argument of Appendix A.
-/
set_option autoImplicit false
open Metric Set
namespace InteriorCMA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o x y v : E} {u F : E → ℝ} {B R h : ℝ}

omit [NormedSpace ℝ E] in
theorem quarter_shift (hx : x ∈ closedBall o (1/4)) (hh : h ≤ 1/4) :
    closedBall x h ⊆ closedBall o (1/2) := by
  intro z hz
  apply mem_closedBall.mpr
  linarith [mem_closedBall.mp hz, mem_closedBall.mp hx, dist_triangle z x o]

/-- One approximant controls a mixed second difference at the chosen scale. -/
theorem mixed_of_smooth (hB : 0 ≤ B)
    (hs : ∀ z ∈ closedBall o (1/2), ContDiffAt ℝ 2 F z)
    (hb : ∀ z ∈ closedBall o (1/2), ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ B)
    (hr : ∀ z ∈ closedBall o (1/2), |F z - u z| ≤ R)
    (hx : x ∈ closedBall o (1/4)) (hy : y ∈ closedBall o (1/4))
    (hh : 0 < h) (hh1 : h ≤ 1/4) (hxy : dist y x ≤ h) (hv : ‖v‖ = 1) :
    |(u (y+h • v)-u y) - (u (x+h • v)-u x)| ≤ 3*B*h^2 + 4*R := by
  have hD (z) (hz : z ∈ closedBall o (1/2)) :=
    (hs z hz).differentiableAt (by norm_num)
  have hD' (z) (hz : z ∈ closedBall o (1/2)) :=
    ((hs z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hLip (p) (hp : p ∈ closedBall o (1/4)) (z) (hz : z ∈ closedBall p h) :
      ‖fderiv ℝ F z - fderiv ℝ F p‖ ≤ B*h := by
    have hsub := quarter_shift hp hh1
    apply ((convex_closedBall o (1/2)).norm_image_sub_le_of_norm_fderiv_le
      hD' hb (hsub (mem_closedBall_self hh.le)) (hsub hz)).trans
    apply mul_le_mul_of_nonneg_left _ hB
    rw [← dist_eq_norm]
    exact mem_closedBall.mp hz
  have hTaylor (p) (hp : p ∈ closedBall o (1/4)) :
      |u (p+h • v)-u p - h*fderiv ℝ F p v| ≤ B*h^2 + 2*R := by
    have hsub := quarter_shift hp hh1
    have hshift := step_distance p hh.le hv
    have hv' : p+h • v ∈ closedBall p h := mem_closedBall.mpr hshift.le
    have ht := (convex_closedBall p h).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => hD z (hsub hz)) (hLip p hp) (mem_closedBall_self hh.le) hv'
    rw [← dist_eq_norm (p+h • v) p, hshift, Real.norm_eq_abs, add_sub_cancel_left, map_smul,
      smul_eq_mul, abs_le] at ht
    have h1 := abs_le.mp (hr _ (hsub hv'))
    have h2 := abs_le.mp (hr _ (hsub (mem_closedBall_self hh.le)))
    rw [abs_le]
    constructor <;> linarith
  have hG := (fderiv ℝ F y - fderiv ℝ F x).le_of_opNorm_le
    (hLip _ hx y (mem_closedBall.mpr hxy)) v
  rw [_root_.sub_apply, Real.norm_eq_abs, hv, mul_one, abs_le] at hG
  have h1 := abs_le.mp (hTaylor _ hx)
  have h2 := abs_le.mp (hTaylor _ hy)
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hG.1 hh.le,
    mul_le_mul_of_nonneg_left hG.2 hh.le]

/-- Exponent chosen by balancing the two errors. -/
noncomputable def contraction (τ δ : ℝ) : ℝ := 2/(2+(1-τ)*δ)

theorem contraction_bounds {τ δ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hd : 0 < δ) (hd1 : δ ≤ 1) :
    1/2 ≤ contraction τ δ ∧ contraction τ δ < 1 := by
  have hp : 0 < (1-τ)*δ := mul_pos (by linarith) hd
  unfold contraction
  rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

/-- The quantitative derivative estimate from (2.5) needed for this
interpolation argument. -/
def RealSmoothing (F : ℝ → E → ℝ) (o : E) (δ K : ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o (1/2),
    ContDiffAt ℝ 2 (F t) z ∧ ‖fderiv ℝ (fderiv ℝ (F t)) z‖ ≤ K*t^(-δ)

theorem interpolated_modulus {τ δ K C : ℝ} {G : ℝ → E → ℝ}
    (hτ : 0 < τ) (hτ1 : τ < 1) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hK : 0 ≤ K) (hs : RealSmoothing G o δ K)
    (he : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o (1/2),
      |G t z - u z| ≤ C*t^(2-τ*δ)) :
    MixedModulus u o (1-contraction τ δ * δ) (3*K + 4*C) := by
  intro x hx y hy h hh hh1 hxy v hv
  let σ := contraction τ δ
  have hσ := (contraction_bounds hτ hτ1 hd hd1).1
  have ht : 0 < h^σ := by positivity
  have ht1 : h^σ ≤ 1/2 := by
    apply (Real.rpow_le_rpow_iff ht.le (by norm_num) (show (0:ℝ) < 2 by norm_num)).mp
    rw [← Real.rpow_mul hh.le, Real.rpow_two (1/2:ℝ)]
    apply (Real.rpow_le_rpow_of_exponent_ge hh (by linarith)
      (show 1 ≤ σ*2 by dsimp [σ]; linarith)).trans
    rw [Real.rpow_one]
    linarith
  have hdiff := mixed_of_smooth (show 0 ≤ K*(h^σ)^(-δ) by positivity)
    (fun z hz => (hs _ ht ht1 z hz).1) (fun z hz => (hs _ ht ht1 z hz).2)
    (he _ ht ht1) hx hy hh hh1 hxy hv
  have hp : 0 < (1-τ)*δ := mul_pos (by linarith) hd
  have hid : σ*(2-τ*δ) = 1+(1-σ*δ) := by
    have hσeq : σ*(2+(1-τ)*δ) = 2 := div_mul_cancel₀ _ (by positivity)
    linarith
  have he₁ : (h^σ)^(-δ)*h^2 = h^(1+(1-σ*δ)) := by
    rw [← Real.rpow_mul hh.le, ← Real.rpow_two h, ← Real.rpow_add hh]
    congr 1
    ring
  have he₂ : (h^σ)^(2-τ*δ) = h^(1+(1-σ*δ)) := by
    rw [← Real.rpow_mul hh.le, hid]
  apply hdiff.trans
  change _ ≤ (3*K+4*C)*h^(1+(1-σ*δ))
  exact le_of_eq (by
    rw [he₂, ← mul_assoc (3:ℝ) K, mul_assoc _ ((h^σ)^(-δ)), he₁]
    ring)

theorem interpolated_gradient {τ δ K C : ℝ} {G : ℝ → E → ℝ}
    (hτ : 0 < τ) (hτ1 : τ < 1) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hs : RealSmoothing G o δ K)
    (hdiff : ∀ z ∈ closedBall o (1/8), DifferentiableAt ℝ u z)
    (he : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o (1/2),
      |G t z - u z| ≤ C*t^(2-τ*δ)) :
    let a := 1-contraction τ δ * δ
    let A := 3*K+4*C
    GradientBound u (closedBall o (1/8)) a (A+2*(A/(1-(1/2:ℝ)^a))) := by
  intro a A
  have ha : 0 < a := by
    unfold a
    have hc := contraction_bounds hτ hτ1 hd hd1
    nlinarith
  have hm := interpolated_modulus hτ hτ1 hd hd1 hK hs he
  exact ⟨hdiff, fun _ hx _ hy => hm.gradient ha (by positivity) hdiff hx hy⟩

end InteriorCMA
