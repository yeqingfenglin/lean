import PDEWeak.RoughNewtonConv
import PDEWeak.RoughNewtonInner
import PDEWeak.RoughNewtonKernel

/-!
# Uniform Hessian estimate for smoothed Newton potentials

Split the Hessian integral at radius 1/8. In the inner ball the source
cutoff equals one, so the weak Harnack inequality controls the sum of
the centred shells. The outer integral uses one fixed smooth kernel.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000
open MeasureTheory Metric Set Filter Laplacian
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Annuli InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughNewton
variable {n : ℕ} {o x y : ComplexModel n} {u v w p q : ComplexModel n → ℝ}
  {M H A B U r s : ℝ}
local notation "X" => ComplexModel n

theorem second_norm (p : X → ℝ) (y : X) {a b : X} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |fderiv ℝ (fderiv ℝ p) y a b| ≤ ‖fderiv ℝ (fderiv ℝ p) y‖ := by
  rw [← Real.norm_eq_abs]
  have h := (fderiv ℝ (fderiv ℝ p) y).le_opNorm a
  rw [ha,mul_one] at h
  simpa only [hb,mul_one] using (fderiv ℝ (fderiv ℝ p) y a).le_of_opNorm_le h b

theorem source_bound (hM : 0 ≤ M)
    (hb : ∀ z ∈ ball o (3/2), 0 ≤ v z ∧ v z ≤ M) (y : X) :
    |mask o v y| ≤ M := by
  by_cases hy : y ∈ ball o (3/2)
  · exact mask_bound ((abs_of_nonneg (hb y hy).1).trans_le (hb y hy).2)
  rw [mask_zero v hy,abs_zero]
  exact hM

theorem outer_bound (hn : 2 ≤ n) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1/8 → ∀ (v : X → ℝ) (x a b : X),
      (∀ z, |v z| ≤ M) → ‖a‖ = 1 → ‖b‖ = 1 →
      |∫ y in (ball (0:X) (1/8))ᶜ,
        fderiv ℝ (fderiv ℝ (cap (regular s))) y a b * v (x-y)| ≤ C := by
  let q : X → ℝ := cap (regular (1/8))
  have hq : ContDiff ℝ ∞ q := cap_smooth (regular_smooth hn (by norm_num))
  have hc : HasCompactSupport q := cap_compact _
  let g (y : X) := ‖fderiv ℝ (fderiv ℝ q) y‖ * M
  have hgc : HasCompactSupport g := by
    apply hc.mono'
    intro y hy
    by_contra ht
    have he : q =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp ht
    apply hy
    simp [g,(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ),ContinuousLinearMap.opNorm_zero]
  have hcont : Continuous g :=
    (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hq).2).2.continuous.norm.mul
      continuous_const
  have hi := hcont.integrable_of_hasCompactSupport (μ := volume) hgc
  refine ⟨∫ y in (ball (0:X) (1/8))ᶜ, g y,integral_nonneg (fun _ =>
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hM),?_⟩
  intro s hs hs' v x a b hb ha hb'
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  have hys : 1/8 ≤ ‖y‖ := by simpa [mem_ball,dist_zero_right] using hy
  have he : cap (regular s) =ᶠ[𝓝 y] q := by
    filter_upwards [(regular_germ hn hs (hs'.trans hys)).trans
      (regular_germ hn (by norm_num) hys).symm] with z hz
    exact congrArg (outer n z * ·) hz
  rw [he.fderiv.fderiv_eq,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (second_norm q y ha hb') (hb _) (abs_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)

private theorem integrable_second_flip (hc : HasCompactSupport p) (hp : ContDiff ℝ ∞ p)
    (hv : Continuous v) (x a b : X) :
    Integrable (fun y => fderiv ℝ (fderiv ℝ p) y a b * v (x-y)) volume := by
  have hs : HasCompactSupport (fun y => fderiv ℝ (fderiv ℝ p) y a b) := by
    rw [← RoughPoisson.Energy.d2 hp a b]
    exact RoughPoisson.Energy.compact (RoughPoisson.Energy.compact hc b) a
  have hd := (contDiff_infty_iff_fderiv.mp
    (contDiff_infty_iff_fderiv.mp hp).2).2.continuous
  exact (((hd.clm_apply continuous_const).clm_apply continuous_const).mul
    (hv.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hs.mul_right

/-- The actual smooth Hessian, uniformly in the regularization radius. -/
theorem hessian_bound (hn : 2 ≤ n) (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : X) (v : X → ℝ), Continuous v →
      (∀ z ∈ ball o (3/2), 0 ≤ v z ∧ v z ≤ M) → (∀ x ∈ ball o 1, WeakHarnack v x H) →
      ∀ s, 0 < s → s ≤ 1/8 → ∀ x ∈ ball o 1,
        ‖fderiv ℝ (fderiv ℝ (conv (cap (regular s)) (mask o v))) x‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := regular_bound hn
  obtain ⟨D,hD,houter⟩ := outer_bound hn hM
  obtain ⟨C,hC,hinner⟩ := inner_bound hn hM hH hA
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro o v hv hb hh s hs hs' x hx
  have hCD := add_nonneg hC hD
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hCD
  intro a han
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hCD
  intro b hbn
  have hp : ContDiff ℝ ∞ (regular s : X → ℝ) := regular_smooth hn hs
  have hd := cap_smooth hp
  have hmask := mask_cont o hv
  have hm := source_bound hM hb
  have hi := integrable_second_flip (cap_compact _) hd hmask x a b
  rw [Real.norm_eq_abs, second_apply_flip (cap_compact _) hd hmask.locallyIntegrable,
    ← integral_add_compl (show MeasurableSet (ball (0:X) (1/8)) from measurableSet_ball) hi]
  refine (abs_add_le _ _).trans (add_le_add ?_ (houter s hs hs' _ x a b hm han hbn))
  have hu : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M := fun z hz =>
    hb _ (mem_ball.mpr (by linarith [mem_ball.mp hx,mem_ball.mp hz,dist_triangle z x o]))
  have hmain := hinner s hs hs' (regular s) v x a b hp hv hu (hh x hx) han hbn
    (ha s hs) (fun y hy => regular_hessian hn hs hy a b)
  refine le_trans (le_of_eq (congrArg abs (setIntegral_congr_fun measurableSet_ball ?_))) hmain
  intro y hy
  have hy' : ‖y‖ < 1/8 := mem_ball_zero_iff.mp hy
  have he : x-y ∈ closedBall o (11/8) := by
    rw [mem_closedBall]
    have hdxy : dist (x-y) x = ‖y‖ := by rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    linarith [dist_triangle (x-y) x o,mem_ball.mp hx]
  dsimp only
  rw [(cap_near (regular s) (by linarith : ‖y‖ < 3)).fderiv.fderiv_eq,mask_eq v he]

end PDEWeak.RoughNewton
