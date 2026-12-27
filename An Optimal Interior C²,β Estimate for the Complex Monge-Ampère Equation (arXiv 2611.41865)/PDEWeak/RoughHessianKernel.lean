import PDEWeak.Rescaling
import PDEWeak.BedfordTaylor
import InteriorCMA.LaplaceDensity
import PshLines.FirstPass.PshRadialRegularization

/-!
# Uniform approximation on interior balls

A fixed sequence of smooth positive mollifiers has support radius at most
1/32. On balls with this margin the convolution agrees with that of a
compactly supported extension, including its classical first derivatives.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set MeasureTheory TopologicalSpace PshLines InteriorCMA
open scoped Topology ContDiff ComplexOrder Convolution ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak.Rough
variable {n : ℕ} {o x : ComplexModel n} {u f : ComplexModel n → ℝ} {B : ℝ}
local notation "X" => ComplexModel n


def bump (n j : ℕ) : ContDiffBump (0 : ComplexModel n) :=
  shrinkingBump (1/32) (by norm_num) j

def approx (u : X → ℝ) (j : ℕ) := mollify volume u (bump n j)

theorem bump_bound (j : ℕ) : (bump n j).rOut ≤ 1/32 :=
  shrinkingBump_rOut_le _ _ _

theorem bump_support {r R : ℝ} (h : r+1/32 ≤ R) (hx : x ∈ ball o r) (j : ℕ) :
    tsupport (fun y => (bump n j).normed volume (y-x)) ⊆ ball o R := by
  apply (tsupport_mollifier_translate_subset volume (bump n j) x).trans
  intro y hy
  have hmax := bump_bound (n := n) j
  exact mem_ball.mpr (by linarith [mem_ball.mp hx, mem_closedBall.mp hy, dist_triangle y x o])

theorem smooth (hu : Continuous u) (j : ℕ) : ContDiff ℝ ∞ (approx u j) :=
  contDiff_mollify volume hu.locallyIntegrable _

theorem psh_radius {r : ℝ} (hs : BTSolution (interiorBall o) u f) (hu : Continuous u)
    (hi : r + 1/32 ≤ 2) (j : ℕ) :
    IsSmoothPshOn ⟨ball o r,isOpen_ball⟩ (approx u j) := by
  apply isSmoothPshOn_of_psh (smooth hu j).contDiffOn
  exact plurisubharmonicOn_translationPairing hu.locallyIntegrable
    (hasNonnegativeDistributionalLevi_of_plurisubharmonicOn_real hs.equation.1.1)
    (bump n j).hasCompactSupport_normed (bump n j).contDiff_normed (bump n j).nonneg_normed
    isOpen_ball (fun _ hz => bump_support hi hz j)

theorem psh (hs : BTSolution (interiorBall o) u f) (hu : Continuous u) (j : ℕ) :
    IsSmoothPshOn ⟨ball o (23/16),isOpen_ball⟩ (approx u j) :=
  psh_radius hs hu (by norm_num) j

private theorem uniform {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (o : X) (R : ℝ) {g : X → F} (hg : Continuous g) :
    TendstoUniformlyOn
      (fun j => (bump n j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
      g atTop (ball o R) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have huc := (isCompact_closedBall o (R+1)).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp huc (ε/2) (half_pos hε)
  have hlim : Tendsto (fun j => (bump n j).rOut) atTop (𝓝 0) :=
    tendsto_shrinkingBump_rOut (1/32) (by norm_num)
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with j hj x hx
  rw [dist_comm]
  refine lt_of_le_of_lt (ContDiffBump.dist_normed_convolution_le
    hg.aestronglyMeasurable ?_) (half_lt_self hε)
  intro y hy
  apply le_of_lt
  apply h
  · have hmax := bump_bound (n := n) j
    exact mem_closedBall.mpr (by linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle y x o])
  · exact mem_closedBall.mpr (by linarith [mem_ball.mp hx])
  · exact (mem_ball.mp hy).trans hj

theorem uniform_approx (o : X) (R : ℝ) (hu : Continuous u) :
    TendstoUniformlyOn (approx u) u atTop (ball o R) := by
  unfold approx
  simp_rw [mollify_eq_convolution]
  exact uniform o R hu

private theorem compact_extension {r R : ℝ} (hc : ContDiffOn ℝ 1 u (ball o R))
    (hr : 0 < r) (hi : r < R) :
    ∃ w : X → ℝ, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ EqOn u w (ball o r) := by
  let φ : ContDiffBump o := ⟨r,(r+R)/2,hr,by linarith⟩
  refine ⟨fun y => φ y * u y, contDiff_iff_contDiffAt.mpr ?_,
    φ.hasCompactSupport.mul_right, ?_⟩
  · intro y
    by_cases hy : y ∈ ball o R
    · exact φ.contDiff.contDiffAt.mul (hc.contDiffAt (isOpen_ball.mem_nhds hy))
    have hdist : φ.rOut < dist y o := by
      change (r+R)/2 < dist y o
      rw [mem_ball, not_lt] at hy
      linarith
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [((continuous_id.dist continuous_const).tendsto y).eventually
      (lt_mem_nhds hdist)] with z hz
    change φ.rOut < dist z o at hz
    rw [φ.zero_of_le_dist hz.le,zero_mul]
  intro y hy
  dsimp only
  rw [φ.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]

private theorem approx_gradient (hc : ContDiff ℝ 1 u) (hs : HasCompactSupport u) (j : ℕ) :
    fderiv ℝ (approx u j) =
      (bump n j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ u := by
  unfold approx
  rw [mollify_eq_convolution]
  funext x
  rw [(hs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (bump n j).integrable_normed.locallyIntegrable hc x).fderiv]
  rfl

theorem uniform_gradient_radius {r R : ℝ} (hc : ContDiffOn ℝ 1 u (ball o R))
    (hr : 0 < r) (hi : r + 1/32 < R) :
    TendstoUniformlyOn (fun j => fderiv ℝ (approx u j)) (fderiv ℝ u)
      atTop (ball o r) := by
  obtain ⟨w,hw,hs,he⟩ := compact_extension hc (by positivity) hi
  have h := uniform o r (hw.continuous_fderiv one_ne_zero)
  simp_rw [← approx_gradient hw hs] at h
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with j hj y hy
  have h1 : u =ᶠ[𝓝 y] w :=
    he.eventuallyEq_of_mem (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hy))
  have h2 : approx u j =ᶠ[𝓝 y] approx w j := by
    filter_upwards [isOpen_ball.eventually_mem hy] with z hz
    unfold approx mollify translationPairing
    apply integral_congr_ae
    filter_upwards with a
    by_cases ht : (bump n j).normed volume (a-z) = 0
    · rw [ht,mul_zero,mul_zero]
    have ha := bump_support (le_refl (r+1/32)) hz j
      (subset_tsupport _ ht)
    rw [he ha]
  rw [h1.fderiv_eq,h2.fderiv_eq]
  exact hj y hy

theorem uniform_gradient_large (hc : ContDiffOn ℝ 1 u (ball o 2)) :
    TendstoUniformlyOn (fun j => fderiv ℝ (approx u j)) (fderiv ℝ u)
      atTop (ball o (13/8)) :=
  uniform_gradient_radius hc (by norm_num) (by norm_num)

theorem uniform_gradient (hc : ContDiffOn ℝ 1 u (ball o 2)) :
    TendstoUniformlyOn (fun j => fderiv ℝ (approx u j)) (fderiv ℝ u)
      atTop (ball o (11/8)) :=
  (uniform_gradient_large hc).mono (ball_subset_ball (by norm_num))

end PDEWeak.Rough
