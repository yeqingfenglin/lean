import KahlerRigidity.LiuAtlas
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Multivariate holomorphicity implies analyticity

Successive applications of the Schwarz estimate on nested balls bound
the operator norms of the higher derivatives. Dividing by factorials
gives a positive radius for the multilinear Taylor series. Its diagonal
sum agrees with the function by the one-variable theorem on each line.
-/

noncomputable section
namespace KahlerRigidity.Liu

open Metric Filter Set
open scoped Topology ContDiff NNReal ENNReal

variable {d : ℕ} {f : (Fin d → ℂ) → ℂ} {s : Set (Fin d → ℂ)}

private theorem iterated_bound {M R η : ℝ} (hη : 0 < η)
    (hf : ContDiffOn ℂ ∞ f (ball 0 R))
    (hb : ∀ x ∈ ball 0 R, ‖f x‖ ≤ M)
    (k : ℕ) (x : Fin d → ℂ) (hx : ‖x‖ + k * η < R) :
    ‖iteratedFDeriv ℂ k f x‖ ≤ M * (2 / η) ^ k := by
  induction k generalizing x with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    exact hb x (by simpa [mem_ball] using hx)
  | succ k ih =>
    have hsub (y) (hy : y ∈ ball x η) : ‖y‖ + k * η < R := by
      have ht := dist_triangle y x 0
      rw [dist_zero_right, dist_zero_right] at ht
      rw [Nat.cast_succ] at hx
      linarith [mem_ball.mp hy]
    have hd : DifferentiableOn ℂ (iteratedFDeriv ℂ k f) (ball x η) := by
      intro y hy
      have hy' : y ∈ ball (0 : Fin d → ℂ) R := by
        rw [mem_ball, dist_zero_right]
        exact (le_add_of_nonneg_right (by positivity : 0 ≤ (k : ℝ) * η)).trans_lt (hsub y hy)
      exact ((hf.contDiffAt (isOpen_ball.mem_nhds hy')).differentiableAt_iteratedFDeriv
        (m := k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))).differentiableWithinAt
    have hm : MapsTo (iteratedFDeriv ℂ k f) (ball x η)
        (closedBall (iteratedFDeriv ℂ k f x) (2 * (M * (2 / η) ^ k))) := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm_sub, two_mul]
      exact (norm_sub_le _ _).trans
        (add_le_add (ih y (hsub y hy)) (ih x (hsub x (mem_ball_self hη))))
    rw [← norm_fderiv_iteratedFDeriv]
    refine (Complex.norm_fderiv_le_div_of_mapsTo_ball hd hm hη).trans_eq ?_
    rw [pow_succ]
    ring

private theorem coefficient_bound {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hf : ContDiffOn ℂ ∞ f (ball 0 (4 * Real.exp 1 * r)))
    (hb : ∀ x ∈ ball 0 (4 * Real.exp 1 * r), ‖f x‖ ≤ M) (k : ℕ) :
    ‖(k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k f 0‖ * r ^ k ≤ M := by
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  by_cases h : k = 0
  · subst k
    simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero, mul_one,
      norm_iteratedFDeriv_zero] using hb 0 (mem_ball_self (by positivity))
  have hk : 0 < (k : ℝ) := by positivity
  let η := 2 * Real.exp 1 * r / k
  have hη : 0 < η := by unfold η; positivity
  have hηk : (k : ℝ) * η = 2 * Real.exp 1 * r := mul_div_cancel₀ _ hk.ne'
  have hsmall : ‖(0 : Fin d → ℂ)‖ + k * η < 4 * Real.exp 1 * r := by
    rw [norm_zero, zero_add, hηk]
    gcongr
    norm_num
  have hfac : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
    simpa only [← Real.exp_nat_mul, mul_one] using Real.pow_div_factorial_le_exp _ hk.le k
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * (M * (2 / η) ^ k) * r ^ k := by
      gcongr
      exact iterated_bound hη hf hb k 0 hsmall
    _ = M * ((k : ℝ) ^ k / k.factorial / Real.exp 1 ^ k) := by
      have heq : 2 / η * r = (k : ℝ) / Real.exp 1 := by
        unfold η
        field_simp
      rw [mul_assoc, mul_assoc, ← mul_pow, heq, div_pow]
      ring
    _ ≤ M := mul_le_of_le_one_right hM ((div_le_one (by positivity)).mpr hfac)

private theorem analytic_zero (hs : IsOpen s) (hf : DifferentiableOn ℂ f s)
    (h₀ : 0 ∈ s) : AnalyticAt ℂ f 0 := by
  let M := ‖f 0‖ + 1
  have hM : 0 < M := by unfold M; positivity
  have hnb : ∀ᶠ z in 𝓝 0, z ∈ s ∧ ‖f z‖ < M :=
    (eventually_mem_set.mpr (hs.mem_nhds h₀)).and
      ((hf.differentiableAt (hs.mem_nhds h₀)).continuousAt.norm.eventually
        (gt_mem_nhds (lt_add_one _)))
  obtain ⟨R, hR, hsub⟩ := Metric.eventually_nhds_iff_ball.mp hnb
  let r : ℝ≥0 := ⟨R / (4 * Real.exp 1), by positivity⟩
  have hr : 0 < (r : ℝ) := by change 0 < R / (4 * Real.exp 1); positivity
  have hrR : 4 * Real.exp 1 * (r : ℝ) = R := mul_div_cancel₀ _ (by positivity)
  have hl : 2 * (r : ℝ) ≤ R := by
    rw [← hrR]
    exact mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (1 : ℝ)]) hr.le
  have hd : ContDiffOn ℂ ∞ f (ball 0 R) :=
    (smooth_of_differentiableOn hs hf).mono (fun z hz => (hsub z hz).1)
  let p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ :=
    fun k => (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k f 0
  refine ⟨p, (r : ℝ≥0∞), p.le_radius_of_bound M ?_, ?_, ?_⟩
  · intro k
    apply coefficient_bound hM.le hr
    · rwa [hrR]
    · rw [hrR]
      exact fun z hz => (hsub z hz).2.le
  · exact ENNReal.coe_pos.mpr (show 0 < r from hr)
  · intro v hv
    rw [eball_coe, mem_ball, dist_zero_right] at hv
    let L := (ContinuousLinearMap.id ℂ ℂ).smulRight v
    have hL (t : ℂ) : L t = t • v := rfl
    have hline : MapsTo L (ball (0 : ℂ) 2) (ball (0 : Fin d → ℂ) R) := by
      intro t ht
      rw [mem_ball, dist_zero_right, hL, norm_smul]
      rw [mem_ball, dist_zero_right] at ht
      exact (mul_lt_mul' ht.le hv (norm_nonneg _) (by norm_num : (0 : ℝ) < 2)).trans_le hl
    have h₁ : DifferentiableOn ℂ (f ∘ L) (ball 0 2) :=
      (hd.differentiableOn (by simp)).comp L.differentiableOn hline
    have hsum := Complex.hasSum_taylorSeries_on_ball h₁
      (show (1 : ℂ) ∈ ball 0 2 by norm_num [mem_ball])
    have hL₀ : L 0 ∈ ball (0 : Fin d → ℂ) R := by simpa [mem_ball] using hR
    have hcoeff (k : ℕ) :
        iteratedDeriv k (f ∘ L) 0 = iteratedFDeriv ℂ k f 0 (fun _ => v) := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
      have he := L.iteratedFDerivWithin_comp_right hd isOpen_ball.uniqueDiffOn
        (isOpen_ball.preimage L.continuous).uniqueDiffOn hL₀ (i := k)
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)).le
      rw [iteratedFDerivWithin_of_isOpen k (isOpen_ball.preimage L.continuous)
        (show (0 : ℂ) ∈ L ⁻¹' ball 0 R from hL₀),
        iteratedFDerivWithin_of_isOpen k isOpen_ball hL₀] at he
      rw [he, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
      simp only [hL, one_smul]
    simpa only [p, zero_add, sub_zero, one_pow, one_smul, hcoeff, Function.comp_apply,
      hL, smul_apply] using hsum

/-- Joint complex analyticity on open subsets of a complex coordinate space. -/
theorem analytic_of_differentiableOn (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) :
    AnalyticOnNhd ℂ f s := by
  intro x hx
  let L := fun z => x + z
  have hd : Differentiable ℂ L := (differentiable_const x).add differentiable_id
  have h₀ : 0 ∈ L ⁻¹' s := by simpa [L] using hx
  have h := analytic_zero (hs.preimage hd.continuous)
    (hf.comp hd.differentiableOn (mapsTo_preimage _ _)) h₀
  have hi : AnalyticAt ℂ (fun z => z - x) x := analyticAt_id.sub analyticAt_const
  exact (h.comp_of_eq hi (sub_self x)).congr
    (Eventually.of_forall fun z => congrArg f (add_sub_cancel _ _))

open scoped Manifold

/-- Holomorphic functions have an analytic representative at the chart centre. -/
theorem analytic_chart {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {f : X → ℂ} (p : X)
    (hf : MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) f) :
    AnalyticAt ℂ (f ∘ (chartAt (Fin d → ℂ) p).symm) (chartAt (Fin d → ℂ) p p) := by
  let c := chartAt (Fin d → ℂ) p
  have hd : DifferentiableOn ℂ (f ∘ c.symm) c.target := by
    intro z hz
    have hm := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, Fin d → ℂ)) (e := c)
      (chart_mem_atlas _ _) hz
    exact ((hf _).comp z hm).differentiableAt.differentiableWithinAt
  exact analytic_of_differentiableOn c.open_target hd _ (c.map_source (mem_chart_source _ _))

end KahlerRigidity.Liu
