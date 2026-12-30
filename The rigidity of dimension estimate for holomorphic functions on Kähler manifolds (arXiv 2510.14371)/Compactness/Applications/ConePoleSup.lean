import Applications.ConePoleMean

/-!
# Uniform supremum bound for a weighted approximation on the inner ball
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


def supConstant (n : ℕ) (H E A V : ℝ) :=
  Real.sqrt (H * (2*(Real.exp A * E) + 2*V) / ((1:ℝ)/100)^(2*n)) + 1

theorem supConstant_pos (n : ℕ) (H E A V : ℝ) : 0 < supConstant n H E A V := by
  unfold supConstant
  positivity

private theorem difference_bound (z : ℂ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    ‖z‖^2 ≤ 2 * ‖z - (a:ℂ)‖^2 + 2 := by
  have h : ‖z‖ ≤ ‖z - (a:ℂ)‖ + 1 := by
    have he : ‖(a:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_of_nonneg ha.1]; exact ha.2
    exact (norm_le_norm_sub_add z a).trans (add_le_add_right he _)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖z - (a:ℂ)‖ - 1)]

variable [ProperSpace X] [IsLocallyFiniteMeasure μ]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem Approximation.sup (h : Approximation n μ (ball q (3*R/5)) R E f χ φ)
    (hχ : Continuous χ) (hr : ∀ y, χ y ∈ Icc 0 1)
    (hH : 0 < H) (hmean : LocalMean n μ H) (hR : 0 < R)
    (hv : μ.real (ball q R) ≤ V * R^(2*n))
    (hw : ∀ y ∈ ball q R, φ y ≤ A) (hx : x ∈ ball q (R/2)) :
    ‖f x‖ ≤ supConstant n H E A V := by
  let r := (1/100)*R
  have hr' : 0 < r := by unfold r; positivity
  have hs : closedBall x r ⊆ ball q (3*R/5) := by
    intro y hy
    rw [mem_closedBall] at hy
    rw [mem_ball]
    unfold r at hy
    linarith only [dist_triangle y x q,hy,mem_ball.mp hx,hR]
  have hs' := ball_subset_closedBall.trans hs
  have hs'' : ball x r ⊆ ball q R := hs'.trans (ball_subset_ball (by linarith))
  have hi : IntegrableOn (fun z => ‖f z‖^2) (ball x r) μ :=
    (((h.holo.continuousOn.mono hs).norm.pow 2).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hp := hmean x r hr' f (h.holo.mono hs') hi
  obtain ⟨he,hh⟩ := h.local_bound hχ hs' (fun y hy => hw y (hs'' hy))
  have hc : IntegrableOn (fun _ => (2:ℝ)) (ball x r) μ :=
    integrableOn_const measure_ball_lt_top.ne
  have hz : (∫ y in ball x r, ‖f y‖^2 ∂μ) ≤
      (2*(Real.exp A * E) + 2*V)*R^(2*n) := by
    refine (setIntegral_mono_on hi ((he.const_mul 2).add hc) measurableSet_ball
      (fun y _ => difference_bound _ (hr y))).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (he.const_mul 2) hc,integral_const_mul,setIntegral_const,smul_eq_mul]
    have hv' := (measureReal_mono (μ:=μ) hs'' measure_ball_lt_top.ne).trans hv
    linarith only [hh,hv']
  unfold supConstant
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity),mul_comm]
  apply le_of_mul_le_mul_right _ (pow_pos hR (2*n))
  unfold r at hp
  rw [mul_pow,mul_right_comm] at hp
  exact hp.trans ((mul_le_mul_of_nonneg_left hz hH.le).trans_eq (by ring))

end CheegerColding.ConePotential.ConePole
