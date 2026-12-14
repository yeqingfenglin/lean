import KahlerRigidity.Complete
import KahlerRigidity.Sharpness

/-! # Proposition 5.1(ii) with the actual product length integral -/

noncomputable section
namespace KahlerRigidity.ExampleMetric

variable {σ : Type*} [Fintype σ] {lam : ℝ} {d : ℕ}

theorem pathDist_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hl : 0 < lam) (hu : lam < 1) (z : ℂ) (w : E) :
    ‖z‖ ^ lam ≤ 1 + 3 * pathDist lam 0 (z,w) ∧ ‖w‖ ≤ pathDist lam 0 (z,w) := by
  exact ⟨pathDist_head hl hu (z,w), by simpa using pathDist_tail lam 0 (z,w)⟩

/-- Distance from the origin for the piecewise C¹ path metric. -/
def fromOrigin (lam : ℝ) (z : Option σ → ℂ) :=
  pathDist lam 0 (z none, WithLp.toLp 2 (fun i : σ => z (some i)))

theorem distance_comparison (hl : 0 < lam) (hu : lam < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : Option σ → ℂ,
      1 + fromOrigin lam z ≤ K * radius lam z ∧
      radius lam z ≤ K * (1 + fromOrigin lam z) := by
  let L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : σ => ℂ)).toContinuousLinearMap
  let R := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : σ => ℂ)).symm.toContinuousLinearMap
  refine ⟨3 + 1 / lam + ‖L‖ + ‖R‖, by positivity, fun z => ?_⟩
  let v : σ → ℂ := fun i => z (some i)
  let w := WithLp.toLp 2 v
  have hw : ‖w‖ ≤ ‖R‖ * ‖v‖ := R.le_opNorm v
  have hv : ‖v‖ ≤ ‖L‖ * ‖w‖ := L.le_opNorm w
  have hr := radius_one_le lam z
  have hpos := radius_pos lam z
  have h₁ := first_le_radius lam z
  have h₂ : ‖v‖ ≤ radius lam z := tail_le_radius lam z
  unfold fromOrigin
  constructor
  · have ha := (pathDist_le_single lam (z none) w).trans (distance_le hl hu (z none) w)
    have hb := mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℝ) ≤ 1 / lam)
    have hc := mul_le_mul_of_nonneg_left h₂ (norm_nonneg R)
    change 1 + pathDist lam 0 (z none,w) ≤ _
    nlinarith [mul_nonneg (norm_nonneg L) hpos.le]
  · obtain ⟨ha,hb⟩ := pathDist_lower hl hu (z none) w
    have hc := mul_le_mul_of_nonneg_left hb (norm_nonneg L)
    have hn := (norm_nonneg w).trans hb
    have hd : 0 ≤ 1 + pathDist lam 0 (z none,w) := by positivity
    have he := mul_le_mul_of_nonneg_right
      (show 3 + ‖L‖ ≤ 3 + 1 / lam + ‖L‖ + ‖R‖ by
        linarith [norm_nonneg R, show (0:ℝ) ≤ 1 / lam by positivity]) hd
    apply le_trans _ he
    change max 1 (max (‖z none‖ ^ lam) ‖v‖) ≤ _
    have hf := mul_nonneg (norm_nonneg L) hn
    have hg := norm_nonneg L
    exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- Complex-differentiable functions with polynomial growth in the path distance. -/
def metricEntire (σ : Type*) [Fintype σ] (lam : ℝ) (d : ℕ) :
    Submodule ℂ ((Option σ → ℂ) → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ ∃ M : ℝ, 0 ≤ M ∧
    ∀ z, ‖f z‖ ≤ M * (1 + fromOrigin lam z) ^ d}
  zero_mem' := ⟨differentiable_const _,0,le_rfl,by simp⟩
  add_mem' := by
    rintro f g ⟨hf,M,hM,hb⟩ ⟨hg,N,hN,hc⟩
    refine ⟨hf.add hg,M+N,add_nonneg hM hN,fun z => ?_⟩
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le ..).trans (add_le_add (hb z) (hc z))
  smul_mem' := by
    rintro a f ⟨hf,M,hM,hb⟩
    refine ⟨(differentiable_const a).smul hf,‖a‖*M,by positivity,fun z => ?_⟩
    rw [Pi.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)

theorem metricEntire_eq (σ : Type*) [Fintype σ] (d : ℕ) (hl : 0 < lam) (hu : lam < 1) :
    metricEntire σ lam d = weightedEntire σ lam d := by
  obtain ⟨K,hK,hcomp⟩ := distance_comparison (σ := σ) hl hu
  ext f
  constructor
  · rintro ⟨hf,M,hM,hb⟩
    have hw : f ∈ weighted σ lam d := by
      refine ⟨M * K ^ d, by positivity, fun z => (hb z).trans ?_⟩
      rw [mul_assoc, ← mul_pow]
      apply mul_le_mul_of_nonneg_left _ hM
      have hd := (pathDist_lower hl hu (z none) (WithLp.toLp 2 (fun i : σ => z (some i)))).2
      exact pow_le_pow_left₀ (add_nonneg zero_le_one ((norm_nonneg _).trans hd)) (hcomp z).1 _
    refine ⟨analytic_of_differentiable_growth hf (d := d) ?_, hw⟩
    obtain ⟨N,hN,hc⟩ := hw
    refine ⟨N,hN,fun z => (hc z).trans ?_⟩
    rw [dist_zero_left]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (radius_pos ..).le (radius_le_linear hl.le hu.le z) d) hN
  · rintro ⟨hf,M,hM,hb⟩
    refine ⟨hf.contDiff (n := 1) |>.differentiable one_ne_zero,
      M*K^d,by positivity,fun z => (hb z).trans ?_⟩
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radius_pos ..).le (hcomp z).2 d) hM

/-- The dimension for the conformal product length, Proposition 5.1(ii). -/
theorem metric_dimension (σ : Type*) [Fintype σ] (hd : 1 ≤ d)
    (hl : ((d : ℝ) - 1) / d < lam) (hu : lam < 1) :
    Module.finrank ℂ (metricEntire σ lam d) = N₂ (Fintype.card σ + 1) d := by
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < lam := (div_nonneg (by linarith) (Nat.cast_nonneg _)).trans_lt hl
  rw [metricEntire_eq σ d hpos hu, weighted_dimension σ hd hl hu]

end KahlerRigidity.ExampleMetric
