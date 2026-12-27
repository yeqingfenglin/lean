import PDEWeak.RoughNewtonCutoff
import PDEWeak.RoughNewtonKernel
import PDEWeak.RoughNewtonLimit

/-!
# Distributions and the Newton potential

First pass to the limit in the normalized Green errors at fixed Newton
regularization. Then let the smoothing radius shrink. Both limits are
valid for signed test pairings and for the rectangular increment bound.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
open MeasureTheory Metric Set Filter Laplacian
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Annuli InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughNewton
variable {n : ℕ} {o x y : ComplexModel n} {u v w p q : ComplexModel n → ℝ}
  {M H A B U r s : ℝ}
local notation "X" => ComplexModel n

/-- The distributional identity for the given Laplacian density. -/
def Represents (o : X) (u w : X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ 2 φ → Function.support φ ⊆ ball o (3/2) →
    (∫ y, u y * Δ φ y) = ∫ y in ball o (3/2), φ y * w y

theorem Represents.green_limit (h : Represents o u w) (hu : Continuous u)
    (hp : ContDiff ℝ ∞ p) (x : X) :
    Tendsto (fun t => conv p (mask o (normalized u t)) x) (𝓝[>] (0:ℝ))
      (𝓝 (conv p (mask o w) x / (8*((n:ℝ)+1)))) := by
  let φ := mask o (fun y => p (x-y))
  have hφ : ContDiff ℝ 2 φ :=
    ((cutoff o).contDiff.mul (hp.comp (contDiff_const.sub contDiff_id))).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hs : Function.support φ ⊆ ball o (3/2) := mask_support _ _
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o (3/2))
    (hs.trans ball_subset_closedBall)
  have he (v : X → ℝ) : conv p (mask o v) x = ∫ y, φ y * v y := by
    apply integral_congr_ae
    filter_upwards with y
    simp only [φ,mask,smul_eq_mul]
    ring
  have ht := wide_test_limit hu hφ (hs.trans (ball_subset_ball (by norm_num)))
    (tendsto_green_second_complex hφ)
  simp_rw [← mul_div_assoc] at ht
  rw [integral_div,h φ hφ hs,
    setIntegral_eq_integral_of_forall_compl_eq_zero] at ht
  · simp_rw [he]
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    simp_rw [mul_div_assoc]
    exact (integral_green_quotient_symm hφ.continuous hc hu ht').symm
  intro y hy
  exact mul_eq_zero_of_left (by_contra fun he => hy (hs he)) _

theorem regular_values :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s → ∀ y ∈ ball (0:X) s,
      |regular s y| ≤ A * (s^2 / s^Module.finrank ℝ X) := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:X) 1).exists_bound_of_continuousOn
    (profile_smooth n).continuous.continuousOn
  refine ⟨A,(norm_nonneg _).trans (hA _ (mem_closedBall_self zero_le_one)),?_⟩
  intro s hs y hy
  have hi : s⁻¹ • y ∈ closedBall (0:X) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hs,mul_one]
    exact (mem_ball_zero_iff.mp hy).le
  change |s^2 / s^Module.finrank ℝ X * profile (s⁻¹ • y)| ≤ _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ s^2/s^Module.finrank ℝ X),mul_comm]
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.trans_le (hA _ hi)) (by positivity)

def newtonPotential (o : X) (w : X → ℝ) : X → ℝ :=
  conv (fun y => 2 * potential y) (mask o w)

theorem regular_limit (hn : 2 ≤ n) (hB : 0 ≤ B)
    (hw : Integrable (mask o w) volume) (hb : ∀ᵐ y, |mask o w y| ≤ B) (x : X) :
    Tendsto (fun j => conv (regular (scale j)) (mask o w) x) atTop (𝓝 (newtonPotential o w x)) := by
  obtain ⟨A,hA,h⟩ := regular_values (n := n)
  exact tendsto_conv hn hB hA (fun _ hs => (regular_smooth hn hs).continuous)
    (fun _ hs _ hy => regular_eq hn hs hy) h x hw.aestronglyMeasurable hb (mask_support _ _)

end PDEWeak.RoughNewton
