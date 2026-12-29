import PoincareLib.Geometry.Manifold.PartitionOfUnity.Derivative
import PoincareLib.Geometry.Riemannian.Heat.Bochner
import PoincareLib.Geometry.Riemannian.ScalarOperators.Extrema
import PoincareLib.Geometry.Riemannian.ScalarOperators.Linearity

/-!
# Bernstein's maximum principle for harmonic gradients

Use the auxiliary function φ² |∇u|² + A u². At a local maximum, the
Hessian term of the Bochner identity absorbs the mixed derivative by
Cauchy–Schwarz. A sufficiently large A forces the gradient to vanish.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding.GradientEstimate

/-- Coefficient of the square of the harmonic function. -/
def weight (m : ℕ) (R k : ℝ) : ℝ :=
  (4 * m + 24) * (1 + (k * R) ^ 2) * R ^ 2

private theorem absorb_cross {a b H v : ℝ} (hH : 0 ≤ H) (hv : 0 ≤ v)
    (h : b ^ 2 ≤ 4 * v * H) :
    0 ≤ 2 * a ^ 2 * H + 4 * a * b + 8 * v := by
  rcases hH.eq_or_lt with hH | hH
  · rw [← hH, mul_zero] at h
    have hb : b = 0 := by nlinarith
    rw [← hH, hb]
    linarith
  · apply le_of_mul_le_mul_left _ hH
    nlinarith only [h, sq_nonneg (a * H + b)]

private theorem positive_coefficient {m : ℕ} {R k a b G : ℝ} (hR : 0 < R) (hk : 0 ≤ k)
    (ha : 0 ≤ a) (ha' : a ≤ R ^ 2) (hG : G ≤ 4 * R ^ 2)
    (hb : -(2 * m + 4 + 2 * m * k * R) ≤ b) :
    0 < 2 * weight m R k - 2 * m * k ^ 2 * a ^ 2 + 2 * a * b - 6 * G := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ha' 2)
    (show 0 ≤ 2 * m * k ^ 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hb ha
  have h₃ := mul_le_mul_of_nonneg_right ha'
    (show 0 ≤ 2 * m + 4 + 2 * m * k * R by positivity)
  have h₄ : 0 < (m + 8 + (2 * m + 24) * (k * R) ^ 2 + m * (k * R - 1) ^ 2) * R ^ 2 :=
    by positivity
  unfold weight
  linarith only [h₁, h₂, h₃, h₄, hG]

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [IsManifold (𝓡 (m + 1)) ∞ X]
  {g : RiemannianMetric (m + 1) X}

/-- Squared length of the Riemannian gradient. -/
def energy (D : LeviCivitaData g) (u : X → ℝ) (x : X) : ℝ :=
  g.inner x (D.gradient u x) (D.gradient u x)

theorem energy_nonneg (D : LeviCivitaData g) (u : X → ℝ) (x : X) : 0 ≤ energy D u x := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + 1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact real_inner_self_nonneg (x := D.gradient u x)

theorem smooth_energy (D : LeviCivitaData g) {u : X → ℝ}
    (hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (energy D u) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + 1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro x
  exact (D.contMDiffAt_gradient (hu x)).inner_bundle (D.contMDiffAt_gradient (hu x))

/-- A local maximum of the Bernstein auxiliary function forces zero
energy at the contact point. Only a smooth lower support of φ is used. -/
theorem energy_zero_of_localMax (D : LeviCivitaData g) {R k : ℝ} (hR : 0 < R) (hk : 0 ≤ k)
    (hRic : ∀ y v, -(m : ℝ) * k ^ 2 * g.inner y v v ≤ D.ricci y v v)
    {u φ : X → ℝ} (hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ u)
    (hφ : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ φ) {x : X}
    {c : ℝ} (hh : ∀ᶠ y in 𝓝 x, D.laplacian u y = c) (hsign : 0 ≤ u x * c)
    (ha : 0 ≤ φ x) (ha' : φ x ≤ R ^ 2)
    (hG : energy D φ x ≤ 4 * R ^ 2)
    (hb : -(2 * m + 4 + 2 * m * k * R) ≤ D.laplacian φ x)
    (hmax : IsLocalMax
      (fun y => φ y ^ 2 * energy D u y + weight m R k * u y ^ 2) x) :
    energy D u x = 0 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + 1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let H := ∑ i, ∑ j, (D.hessian u x
    (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2
  let b := g.inner x (D.gradient φ x) (D.gradient (energy D u) x)
  have hH : 0 ≤ H := by unfold H; positivity
  have hv := energy_nonneg D u x
  have hg := energy_nonneg D φ x
  have hcross : b ^ 2 ≤ 4 * (energy D φ x * energy D u x) * H := by
    have hcs : b ^ 2 ≤ energy D φ x * energy D (energy D u) x := by
      rw [pow_two]
      exact real_inner_mul_inner_self_le (D.gradient φ x) (D.gradient (energy D u) x)
    have hka : energy D (energy D u) x ≤ 4 * energy D u x * H :=
      D.gradient_normSq_gradient_normSq_le (hu x)
    exact hcs.trans ((mul_le_mul_of_nonneg_left hka hg).trans_eq (by ring))
  have hBoch : 2 * H - 2 * m * k ^ 2 * energy D u x ≤ D.laplacian (energy D u) x := by
    unfold energy
    have hΔ : D.laplacian u =ᶠ[𝓝 x] fun _ => c := hh
    rw [D.bochner_identity hu, Poincare.mvfderiv_eq_of_eventuallyEq hΔ,
      mvfderiv_const, zero_apply]
    unfold H
    linarith only [hRic x (D.gradient u x)]
  have hp : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (fun y => φ y ^ 2) := hφ.pow 2
  have hq : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞
      (fun y => weight m R k * u y ^ 2) := contMDiff_const.mul (hu.pow 2)
  have he := smooth_energy D hu
  have hsq : g.inner x (D.gradient (fun y => φ y ^ 2) x)
      (D.gradient (energy D u) x) = 2 * φ x * b := by
    have hd := (hφ x).mdifferentiableAt (by simp)
    rw [show (fun y => φ y ^ 2) = (fun y => φ y * φ y) by ext; simp [pow_two],
      D.gradient_mul hd hd]
    simp only [map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul]
    dsimp only [b]
    ring
  have hle : D.laplacian
      (fun y => φ y ^ 2 * energy D u y + weight m R k * u y ^ 2) x ≤ 0 :=
    D.laplacian_nonpos_of_isLocalMax ((hp.mul he).add hq) hmax
  have hprod : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (fun y => φ y ^ 2 * energy D u y) :=
    hp.mul he
  rw [D.laplacian_add hprod hq, D.laplacian_mul hp he, D.laplacian_const_mul,
    D.laplacian_sq hu, hh.self_of_nhds, D.laplacian_sq hφ, hsq] at hle
  have hcoef := positive_coefficient hR hk ha ha' hG hb
  have hmix := absorb_cross (a := φ x) hH (mul_nonneg hg hv) hcross
  have hbound := mul_le_mul_of_nonneg_left hBoch (sq_nonneg (φ x))
  by_contra hne
  have hpos := mul_pos hcoef (lt_of_le_of_ne hv (Ne.symm hne))
  have hterm := mul_nonneg (show 0 ≤ weight m R k by unfold weight; positivity) hsign
  unfold energy at hpos hmix hbound hle
  linarith only [hpos, hmix, hbound, hle, hterm]

end CheegerColding.GradientEstimate
