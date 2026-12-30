import Applications.ConePoleSup

/-!
# Uniform growth bounds on two finite scales

The exponent is chosen before the outer radius ratio. The same
coefficient works for every intermediate scale.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace CheegerColding.ConePotential.AtInfinity

open ConePole

variable {n : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {μ : Measure X} {Ω : Set X} {x q : X} {f : X → ℂ} {χ φ : X → ℝ}
  {R r c s H U E A C V : ℝ}

local notation "IC" => 𝓘(ℂ,Fin n → ℂ)


variable {d : ℕ} {t : ℝ}

def growthBound (n d : ℕ) (H E V : ℝ) :=
  Real.sqrt (H * (2*((16:ℝ)^d * E) + 2*V) / ((1:ℝ)/100)^(2*n)) + 1

theorem growthBound_pos (n d : ℕ) (H E V : ℝ) : 0 < growthBound n d H E V := by
  unfold growthBound
  positivity

theorem supConstant_le (n : ℕ) (hH : 0 < H) (hE : 0 < E) (hV : 0 < V)
    (hd : A ≤ (d:ℝ)) (ht : 1 ≤ t) :
    supConstant n H E (A * Real.log (4*(2*t)^2)) V ≤ growthBound n d H E V * t^d := by
  have ht₀ := zero_lt_one.trans_le ht
  have hl : 1 ≤ 4*(2*t)^2 := by nlinarith
  have he : Real.exp (A * Real.log (4*(2*t)^2)) ≤ (16:ℝ)^d * (t^d)^2 := by
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (Real.log_nonneg hl))).trans_eq ?_
    rw [Real.exp_nat_mul,Real.exp_log (by positivity),
      show 4*(2*t)^2 = 16*t^2 by ring,mul_pow,← pow_mul,← pow_mul,mul_comm 2 d]
  have hd' := one_le_pow₀ ht (n:=d)
  have hv := le_mul_of_one_le_right hV.le (one_le_pow₀ hd' (n:=2))
  unfold supConstant growthBound
  rw [add_mul,one_mul]
  refine add_le_add ?_ hd'
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow _ (t^d),Real.sq_sqrt (by positivity),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc H (2*(16^d*E)+2*V)]
  apply mul_le_mul_of_nonneg_left _ hH.le
  linarith only [hv,mul_le_mul_of_nonneg_right he hE.le]

omit [BorelSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem restrict_global (h : Approximation n μ univ R E f χ φ)
    (hR : 0 < R) (hr : R ≤ r) (hE : 0 < E) (U : Set X) :
    Approximation n μ U r E f χ φ := by
  refine ⟨h.holo.mono (subset_univ _),h.integrable.mono_set (subset_univ _),?_⟩
  exact (setIntegral_mono_set h.integrable (Eventually.of_forall (error_nonneg f χ φ))
    (Eventually.of_forall (subset_univ _))).trans (h.bound.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hr _) hE.le))

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem finite_scale_bound [ProperSpace X] [IsLocallyFiniteMeasure μ]
    (h : Approximation n μ univ R E f χ φ)
    (hχ : Continuous χ) (hr : ∀ y, χ y ∈ Icc 0 1)
    (hH : 0 < H) (hmean : LocalMean n μ H) (hE : 0 < E)
    (hV : 0 < V) (hvol : ∀ r : ℝ, 0 < r → μ.real (ball q r) ≤ V * r^(2*n))
    (hR : 0 < R) (ht : 1 ≤ t) (hd : A ≤ (d:ℝ))
    (hw : ∀ y ∈ ball q (4*t*R), φ y ≤ A * Real.log (4*(2*t)^2))
    (hx : dist q x ≤ R*t) :
    ‖f x‖ ≤ growthBound n d H E V * t^d := by
  have ht₀ := zero_lt_one.trans_le ht
  have h₁ : R ≤ 4*t*R :=
    le_mul_of_one_le_left hR.le (by linarith)
  have h₂ : x ∈ ball q (4*t*R/2) := by
    rw [mem_ball,dist_comm]
    linarith only [hx,mul_pos hR ht₀]
  have h' := restrict_global h hR h₁ hE (ball q (3*(4*t*R)/5))
  exact (h'.sup hχ hr hH hmean (by positivity) (hvol _ (by positivity)) hw h₂).trans
    (supConstant_le n hH hE hV hd ht)

end CheegerColding.ConePotential.AtInfinity
