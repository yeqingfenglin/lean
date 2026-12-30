import CheegerColding.QuadraticApproximation
import CheegerColding.BlowDownGrowth
import PoincareLib.Geometry.Riemannian.Metric.Gradient.LevelDistance

/-!
# Uniform estimates from torsion moments on a fixed scale

Bishop–Gromov comparison gives a lower volume fraction near each point
of the unit ball. An interior gradient estimate transfers the quadratic
approximation from a nearby good point to the chosen point itself.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

open Set Filter Metric MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal

namespace CheegerColding.ConePotential

open GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def gradBound (m : ℕ) : ℝ := Real.sqrt (torsionEnergyBound m 64) + 1

theorem gradBound_pos (m : ℕ) : 0 < gradBound m := by
  unfold gradBound
  positivity

theorem small_ball_fraction (M : RicciModel m 0 X) {p x : X}
    (hx : x ∈ closedBall p 1) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    (s/3)^(m+1) * M.volume.real (ball p 2) ≤ M.volume.real (ball x s) := by
  let _ : ProperSpace X := M.proper
  have hsub : ball p 2 ⊆ ball x 3 := by
    intro y hy
    apply mem_ball.mpr
    linarith only [mem_ball.mp hy,mem_closedBall.mp hx,dist_triangle_right y x p]
  have h := BlowDown.ratio_antitone M x (show s ∈ Ioi (0:ℝ) from hs)
    (show (3:ℝ) ∈ Ioi (0:ℝ) by norm_num) (by linarith)
  have hh := (div_le_div_iff₀ (by positivity : 0 < (3:ℝ)^(m+1)) (pow_pos hs _)).mp h
  apply le_trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (μ:=M.volume) hsub measure_ball_lt_top.ne) (by positivity))
  rw [div_pow,div_mul_eq_mul_div,mul_comm (s^(m+1))]
  exact (div_le_iff₀ (by positivity : 0 < (3:ℝ)^(m+1))).mpr hh

private theorem good_point (M : RicciModel m 0 X) {p x : X}
    (hx : x ∈ closedBall p 1) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    {f : X → ℝ} (hf : ∀ y, 0 ≤ f y) {a η : ℝ} (ha : 0 < a)
    (hη : η < a*(s/3)^(m+1)) (hmean : MeanBound M.volume (ball p 2) f η) :
    ∃ y ∈ ball x s, f y ≤ a := by
  let _ : ProperSpace X := M.proper
  have hsub : ball x s ⊆ ball p 2 := by
    intro y hy
    apply mem_ball.mpr
    linarith only [mem_ball.mp hy,mem_closedBall.mp hx,dist_triangle y x p,hs']
  by_contra! h
  have hp : 0 < M.volume.real (ball p 2) := ENNReal.toReal_pos
    (isOpen_ball.measure_pos _ (nonempty_ball.mpr (by norm_num))).ne' measure_ball_lt_top.ne
  apply (mul_lt_mul_of_pos_right hη hp).not_ge
  calc
    _ = a * ((s/3)^(m+1) * M.volume.real (ball p 2)) := mul_assoc _ _ _
    _ ≤ a * M.volume.real (ball x s) :=
      mul_le_mul_of_nonneg_left (small_ball_fraction M hx hs hs') ha.le
    _ = ∫ _ in ball x s, a ∂M.volume := by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∫ y in ball x s, f y ∂M.volume := integral_mono_ae
      (integrableOn_const measure_ball_lt_top.ne) (hmean.integrable.mono_set hsub)
      ((ae_restrict_mem measurableSet_ball).mono fun y hy => (h y hy).le)
    _ ≤ ∫ y in ball p 2, f y ∂M.volume := setIntegral_mono_set hmean.integrable
      (ae_of_all _ hf) (Eventually.of_forall fun _ hy => hsub hy)
    _ ≤ _ := hmean.le

/-- Fixed-radius data on the rescaled manifold. -/
def Normalized (M : RicciModel m 0 X) (p : X) (δ : ℝ) : Prop :=
  letI := M.charts
  letI := M.smooth
  ∃ F : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ F ∧
    (∀ x ∈ ball p 2, M.D.laplacian F x = -((m:ℝ)+1)) ∧
    (∀ x ∈ ball p 2, M.g.tangentNorm x (M.D.gradient F x) ≤ gradBound m) ∧
    (∀ x ∈ closedBall p 1, |F x - (64^2 - dist p x ^ 2)/2| ≤ δ) ∧
    MeanBound M.volume (ball p 1) (coneHessianSq M.D F) δ ∧
    MeanBound M.volume (ball p 1)
      (fun x => (M.g.tangentNorm x (M.D.gradient F x) - dist p x)^2) δ

/-- The tolerance for the mean-square error is independent of the metric. -/
theorem normalization_tolerance (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (M : RicciModel m 0 Y) (p : Y),
      letI := M.charts
      letI := M.smooth
      ∀ (ε : ℝ) (F : Y → ℝ), TorsionTest M.D p 64 ε F →
        MeanBound M.volume (ball p 2) (torsionDefect M.D p 64 ε F) η →
        MeanBound M.volume (ball p 2) (coneError M.D p 64 F) η → Normalized M p δ := by
  let L := gradBound m
  have hL : 0 < L := gradBound_pos m
  let s := min 1 (δ/2 / (L+2))
  have hs : 0 < s := lt_min one_pos (by positivity)
  have hs' : s ≤ 1 := min_le_left _ _
  have hdist : s * (L+2) ≤ δ/2 := (le_div_iff₀ (by positivity : 0 < L+2)).mp (min_le_right _ _)
  let η := min ((δ/2)^2 * (s/3)^(m+1) / 2) (δ * ((1:ℝ)/3)^(m+1))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hsmall : η < (δ/2)^2 * (s/3)^(m+1) :=
    (min_le_left _ _).trans_lt (half_lt_self (by positivity))
  refine ⟨η,hη,?_⟩
  intro Y _ _ _ M p
  let _ := M.charts
  let _ := M.smooth
  let _ := M.connected
  let _ : ProperSpace Y := M.proper
  intro ε F hF htor hmean
  have hg (x : Y) (hx : dist x p ≤ 2) : M.g.tangentNorm x (M.D.gradient F x) ≤ L := by
    have he := hF.energy_le hm M.complete M.intrinsic M.nonneg (by norm_num) M.ricci
      (by norm_num) (show x ∈ closedBall p (64/4) from mem_closedBall.mpr (by linarith))
    exact (Real.sqrt_le_sqrt he).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨F,hF.smooth,fun x hx => hF.interior x
    (ball_subset_ball (by norm_num : (2:ℝ) ≤ 64/2) hx),
    fun x hx => hg x (mem_ball.mp hx).le,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hgood⟩ := good_point M hx hs hs' (coneError_nonneg M.D p 64 F)
      (by positivity : 0 < (δ/2)^2) hsmall hmean
    have hv : |F y - (64^2 - dist p y^2)/2| ≤ δ/2 := by
      apply le_of_sq_le_sq _ (half_pos hδ).le
      rw [sq_abs]
      exact (le_add_of_nonneg_right (coneHessianSq_nonneg _ _ _)).trans hgood
    have hx' := mem_closedBall.mp hx
    have hy' := mem_ball.mp hy
    have hxy : dist x y ≤ s := (dist_comm x y).trans_le hy'.le
    have hgrad (z : Y) (hz : dist z x ≤ dist x y) :
        M.g.tangentNorm z (M.D.gradient F z) ≤ (⟨L,hL.le⟩ : ℝ≥0) :=
      hg z (by linarith only [hs',hx',hxy,hz,dist_triangle z x p])
    have hinc := M.g.abs_sub_le_mul_toReal_edist_of_gradient_bound_closedBall
      M.complete hF.smooth x y (L:=⟨L,hL.le⟩)
      (fun z hz => hgrad z (by rw [M.intrinsic z x,M.intrinsic x y]; exact hz))
    rw [← M.intrinsic x y] at hinc
    have hd : |dist p x - dist p y| ≤ s :=
      by simpa only [dist_comm x p,dist_comm y p] using (abs_dist_sub_le x y p).trans hxy
    have hsum : dist p x + dist p y ≤ 4 := by
      rw [dist_comm p x,dist_comm p y]
      linarith only [hx',hy',hs',dist_triangle y x p]
    have hsq : |dist p x ^ 2 - dist p y ^ 2| ≤ s * 4 := by
      rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      exact mul_le_mul hsum hd (abs_nonneg _) (by norm_num)
        |>.trans_eq (mul_comm _ _)
    have hFxy := hinc.trans (mul_le_mul_of_nonneg_left hxy hL.le)
    change |F y - F x| ≤ L * s at hFxy
    rw [abs_le] at hsq hv hFxy ⊢
    constructor <;> linarith only [hsq.1,hsq.2,hv.1,hv.2,hFxy.1,hFxy.2,hdist]
  · have hi := integrable_ball_of_continuous (ν:=M.volume) (continuous_coneHessianSq M.D hF.smooth) p 2
    have hess := hmean.mono measurableSet_ball hi
      (fun y _ => le_add_of_nonneg_left (sq_nonneg _))
    have hsub := ball_subset_ball (x:=p) (show (1:ℝ) ≤ 2 by norm_num)
    refine ⟨hi.mono_set hsub,?_⟩
    have hv := small_ball_fraction M (mem_closedBall_self (x:=p) zero_le_one)
      zero_lt_one le_rfl
    have hη' : η ≤ δ * ((1:ℝ)/3)^(m+1) := min_le_right _ _
    exact (setIntegral_mono_set hi (ae_of_all _ (coneHessianSq_nonneg M.D F))
      (Eventually.of_forall fun _ hy => hsub hy)).trans (hess.le.trans
        ((mul_le_mul_of_nonneg_right hη' measureReal_nonneg).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv hδ.le)))
  · let w := fun x => (M.g.tangentNorm x (M.D.gradient F x) - dist p x)^2
    have hi : IntegrableOn w (ball p 2) M.volume :=
      integrable_ball_of_continuous (((M.g.continuous_tangentNorm_gradient hF.smooth).sub
        (continuous_const.dist continuous_id)).pow 2) _ _
    have hdiff : ∫ y in ball p 2, w y ∂M.volume ≤
        ∫ y in ball p 2, torsionDefect M.D p 64 ε F y ∂M.volume := by
      apply integral_mono_ae hi htor.integrable
      filter_upwards [ae_restrict_of_ae hF.defect_lower] with y hy
      exact (le_add_of_nonneg_right (by linarith only [hF.lower y])).trans hy
    have hsub := ball_subset_ball (x:=p) (show (1:ℝ) ≤ 2 by norm_num)
    refine ⟨hi.mono_set hsub,?_⟩
    have hv := small_ball_fraction M (mem_closedBall_self (x:=p) zero_le_one)
      zero_lt_one le_rfl
    have hη' : η ≤ δ * ((1:ℝ)/3)^(m+1) := min_le_right _ _
    exact (setIntegral_mono_set hi (ae_of_all _ (fun _ => sq_nonneg _))
      (Eventually.of_forall fun _ hy => hsub hy)).trans (hdiff.trans (htor.le.trans
        ((mul_le_mul_of_nonneg_right hη' measureReal_nonneg).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv hδ.le))))

end CheegerColding.ConePotential
