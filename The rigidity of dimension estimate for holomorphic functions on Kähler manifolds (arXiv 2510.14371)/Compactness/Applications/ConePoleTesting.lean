import Applications.ConePoleMean

/-!
# Testing a weighted approximation at a regularized pole

Testing on a ball of radius c t R gives a gain of t² when the
coefficient of the logarithm is two more than the real dimension.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace CheegerColding.ConePotential.ConePole

variable {n : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {μ : Measure X} {Ω : Set X} {x q : X} {f : X → ℂ} {χ φ : X → ℝ}
  {R r c s H U E A C V : ℝ}

local notation "IC" => 𝓘(ℂ,Fin n → ℂ)


def polePower (n : ℕ) : ℝ := ((2*n+2:ℕ):ℝ)

theorem polePower_pos (n : ℕ) : 0 < polePower n := by
  unfold polePower
  positivity

theorem choose_parameter (n : ℕ) (hH : 0 < H) (hE : 0 < E)
    (A : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/10 ∧
      H * (Real.exp (A + polePower n * Real.log ((1+C)*t)) * E) ≤
        (c*t)^(2*n) * (1/4)^2 := by
  let P := H * (Real.exp A * (1+C)^(2*n+2) * E)
  let Q := c^(2*n)*(1/4)^2
  have hP : 0 < P := by unfold P; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  let t := min (1/10) (Q/P)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht' : t ≤ 1/10 := min_le_left _ _
  have ht'' := (le_div_iff₀ hP).mp (show t ≤ Q/P from min_le_right _ _)
  have hb : t^2*P ≤ Q :=
    (mul_le_mul_of_nonneg_right (pow_le_of_le_one ht.le (by linarith) (by decide : 2 ≠ 0))
      hP.le).trans ht''
  refine ⟨t,ht,ht',?_⟩
  unfold polePower
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by positivity),mul_pow (1+C),
    mul_pow c,pow_add t]
  dsimp only [P,Q] at hb
  linarith only [mul_le_mul_of_nonneg_left hb (pow_nonneg ht.le (2*n))]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem Approximation.at_pole (h : Approximation n μ Ω R E f χ φ)
    (hχ : Continuous χ) (hH : 0 < H) (hmean : LocalMean n μ H)
    (hR : 0 < R) (hc : 0 < c) (hC : 0 < C)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    (htest : H * (Real.exp (A + polePower n * Real.log ((1+C)*t)) * E) ≤
        (c*t)^(2*n) * (1/4)^2)
    (hs : c*R ≤ s) (hsub : ball x (s/10) ⊆ Ω)
    (h₁ : ∀ y, dist x y ≤ s/10 → χ y = 1)
    (hw : ∀ y, dist x y ≤ s/10 →
      φ y ≤ A + polePower n * Real.log (t + C*(dist x y/s)^2)) :
    ‖f x - 1‖ ≤ 1/4 := by
  have hs' := (mul_pos hc hR).trans_le hs
  have hr : c*t*R ≤ t*s := by
    rw [mul_comm c,mul_assoc]
    exact mul_le_mul_of_nonneg_left hs ht.le
  have hr' : c*t*R ≤ s/10 := hr.trans
    (by linarith only [mul_le_mul_of_nonneg_right ht' hs'.le])
  have hh (y : X) (hy : y ∈ ball x (c*t*R)) : dist x y ≤ s/10 :=
    (dist_comm _ _).trans_le ((mem_ball.mp hy).le.trans hr')
  have he (y : X) (hy : y ∈ ball x (c*t*R)) :
      φ y ≤ A + polePower n * Real.log ((1+C)*t) := by
    refine (hw y (hh y hy)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (polePower_pos n).le) _)
    have hd : dist x y / s ≤ t := (div_le_iff₀ hs').mpr
      ((dist_comm _ _).trans_le ((mem_ball.mp hy).le.trans hr))
    have hd' := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hd 2).trans
        (pow_le_of_le_one ht.le (by linarith) (by decide : 2 ≠ 0))) hC.le
    linarith only [hd']
  have hpt := h.point hχ hH hmean hR (mul_pos hc ht)
    ((ball_subset_ball hr').trans hsub) he (fun y hy => h₁ y (hh y hy))
  rw [Complex.ofReal_one] at hpt
  exact le_of_sq_le_sq (le_of_mul_le_mul_left (hpt.trans htest) (by positivity)) (by norm_num)

end CheegerColding.ConePotential.ConePole
