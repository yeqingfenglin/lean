import Applications.MixedLimitRotation
import CheegerColding.TargetFrame

/-!
# Sampling almost orthonormal frames with a common rotated Gram matrix

Poincaré controls oscillation in the product of two balls. First fix
one endpoint to obtain an integrable error on the whole smaller ball,
and then use volume comparison at arbitrary centers in that ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

open Set Filter MeasureTheory PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle InnerProductSpace ENNReal
open CheegerColding CheegerColding.GradientEstimate KahlerRigidity.Liu

namespace KahlerRigidity.CheegerColding.MixedLimit

private theorem simultaneous {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {U : Set X} {b : ℝ≥0∞} {c ε : ℝ}
    (hU : MeasurableSet U) (hU' : μ U ≠ 0) (hU'' : μ U ≠ ⊤)
    (hb : b ≠ 0) (hb' : b ≠ ⊤) (hc : 0 ≤ c) (h : (Fintype.card ι:ℝ)*c < ε)
    (F : ι → X → ℝ≥0∞) (hm : ∀ j, Measurable (F j))
    (he : ∀ j, (∫⁻ x in U, F j x ∂μ) ≤ ENNReal.ofReal c * b * μ U) :
    ∃ x ∈ U, ∀ j, F j x < ENNReal.ofReal ε * b := by
  have hsmall : (∫⁻ x in U, ∑ j, F j x ∂μ) < ENNReal.ofReal ε * b * μ U := by
    rw [lintegral_finsetSum _ (fun j _ => hm j)]
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun j _ => he j))
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,← mul_assoc,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.mul_lt_mul_left hU' hU'' (ENNReal.mul_lt_mul_left hb hb'
      ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) h)).mpr h))
  by_contra! hfail
  apply hsmall.not_ge
  rw [← setLIntegral_const]
  apply setLIntegral_mono' hU
  intro x hx
  obtain ⟨j,hj⟩ := hfail x hx
  exact hj.trans (Finset.single_le_sum (f := fun a => F a x)
    (fun _ _ => bot_le) (Finset.mem_univ j))

variable {m n k : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {x p : X} {u v f h : X → ℝ} {δ : ℝ}

local notation "Iᵣ" => 𝓡 (m+1)


variable [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X]

theorem rotation_center (hc : MetricComplete g)
    (hd : ∀ y z, dist y z = (g.edist y z).toReal)
    (hr : ∀ y w, 0 ≤ D.ricci y w w) {u f : Fin k → X → ℝ}
    (hu : ∀ a, UnitHeight D p δ (f a) (u a)) {η : ℝ}
    (hs : (Fintype.card (Fin k × Fin k):ℝ)*rotationCost m δ < η) :
    ∃ y ∈ ball p 1, ∀ a b, (∫⁻ z in ball p 1,
      ENNReal.ofReal |rotation K (u a) (u b) y - rotation K (u a) (u b) z|^2 ∂g.volumeMeasure) ≤
        ENNReal.ofReal η * g.volumeMeasure (ball p 5) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let μ := g.volumeMeasure
  let _ : μ.IsOpenPosMeasure := g.volumeMeasure_isOpenPosMeasure
  let F (j : Fin k × Fin k) := rotation K (u j.1) (u j.2)
  let T (j : Fin k × Fin k) (y z : X) := ENNReal.ofReal |F j y - F j z|^2
  have hm (j) : Measurable (fun y => ∫⁻ z in ball p 1, T j y z ∂μ) := by
    have hf : Continuous (F j) := (smooth_rotation K (hu j.1).smooth (hu j.2).smooth).continuous
    have ht : Measurable (Function.uncurry (T j)) := by
      unfold Function.uncurry T
      fun_prop
    exact ht.lintegral_prod_right
  obtain ⟨y,hy,hy'⟩ := simultaneous (μ := μ) (U := ball p 1) (b := μ (ball p 5))
    measurableSet_ball (measure_ball_pos μ p (by norm_num)).ne' measure_ball_lt_top.ne
    (measure_ball_pos μ p (by norm_num)).ne' measure_ball_lt_top.ne
    (rotationCost_nonneg m δ) hs _ hm
    (fun j => rotation_oscillation K hc hd hr (hu j.1) (hu j.2))
  exact ⟨y,hy,fun a b => (hy' (a,b)).le⟩

/-- Small pointwise defects in both Gram matrices can be obtained near
every center, with the same comparison array `C` for all centers. -/
theorem sample_gram (hc : MetricComplete g)
    (hd : ∀ y z, dist y z = (g.edist y z).toReal)
    (hr : ∀ y w, 0 ≤ D.ricci y w w)
    {u : Fin k → X → ℝ} (hu : ∀ a, ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (u a))
    (C : Fin k → Fin k → ℝ) {η ε t : ℝ} (hη : 0 ≤ η) (ht : 0 ≤ t)
    (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (hs : (Fintype.card (Fin k × Fin k):ℝ)*((t+η)*growthConstant (m+1) 0 6 ε) < ε^2)
    (hg : ∀ a b, MeanBound g.volumeMeasure (ball p 5)
      (fun y => |g.inner y (D.gradient (u a) y) (D.gradient (u b) y) -
        (if a = b then 1 else 0)|) t)
    (hr' : ∀ a b, (∫⁻ z in ball p 1,
      ENNReal.ofReal |C a b - rotation K (u a) (u b) z|^2 ∂g.volumeMeasure) ≤
        ENNReal.ofReal η * g.volumeMeasure (ball p 5))
    (x : X) (hx : x ∈ ball p (1/2)) :
    ∃ y ∈ ball x ε, ∀ a b,
      |g.inner y (D.gradient (u a) y) (D.gradient (u b) y) - (if a = b then 1 else 0)| ≤ ε ∧
      |rotation K (u a) (u b) y - C a b| ≤ ε := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let μ := g.volumeMeasure
  let _ : μ.IsOpenPosMeasure := g.volumeMeasure_isOpenPosMeasure
  let G (j : Fin k × Fin k) (y : X) := |g.inner y (D.gradient (u j.1) y)
    (D.gradient (u j.2) y) - (if j.1 = j.2 then 1 else 0)|
  let T (j : Fin k × Fin k) (y : X) := |C j.1 j.2 - rotation K (u j.1) (u j.2) y|
  let F (j : Fin k × Fin k) (y : X) :=
    ENNReal.ofReal (G j y) + ENNReal.ofReal (T j y)^2
  have hG (j) : Continuous (G j) :=
    ((continuous_gradient_pair D (hu j.1) (hu j.2)).sub continuous_const).abs
  have hF (j) : Measurable (F j) := by
    have hT : Continuous (T j) :=
      (continuous_const.sub (smooth_rotation K (hu j.1) (hu j.2)).continuous).abs
    have := hG j
    unfold F
    fun_prop
  have hsub : ball x ε ⊆ ball p 1 := ball_subset_ball' (by linarith [mem_ball.mp hx,dist_comm p x])
  have hvol : μ (ball p 5) ≤ ENNReal.ofReal (growthConstant (m+1) 0 6 ε) * μ (ball x ε) := by
    have hpx : ball p 5 ⊆ ball x 6 := ball_subset_ball' (by linarith [mem_ball.mp hx,dist_comm p x])
    apply (measure_mono hpx).trans
    exact volume_growth D (by omega) hc hd le_rfl hε (by linarith)
      (by intro y _ w; simpa using hr y w)
  have hcost := growthConstant_nonneg (m+1) 0 (by norm_num : (0:ℝ) < 6) hε
  have hi (j) : (∫⁻ y in ball x ε, F j y ∂μ) ≤
      ENNReal.ofReal ((t+η)*growthConstant (m+1) 0 6 ε) * 1 * μ (ball x ε) := by
    unfold F
    rw [lintegral_add_left ((hG j).measurable.ennreal_ofReal)]
    have hg' := (hg j.1 j.2).lintegral measure_ball_lt_top.ne
      (Eventually.of_forall fun _ => abs_nonneg _) ht
    apply (add_le_add ((lintegral_mono_set (hsub.trans
      (ball_subset_ball (by norm_num : (1:ℝ) ≤ 5)))).trans hg')
      ((lintegral_mono_set hsub).trans (hr' j.1 j.2))).trans
    rw [← add_mul,← ENNReal.ofReal_add ht hη,mul_one,ENNReal.ofReal_mul (by positivity),mul_assoc]
    exact mul_le_mul_right hvol _
  obtain ⟨y,hy,hj⟩ := simultaneous (μ := μ) (U := ball x ε) (b := 1)
    measurableSet_ball (measure_ball_pos μ x hε).ne' measure_ball_lt_top.ne
    one_ne_zero ENNReal.one_ne_top (by positivity) hs F hF hi
  refine ⟨y,hy,fun a b => ?_⟩
  have h := (hj (a,b)).le
  rw [mul_one] at h
  have h₁ := ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε) |>.mp
    (show ENNReal.ofReal (G (a,b) y) ≤ ENNReal.ofReal (ε^2) from le_self_add.trans h)
  have h₂ : ENNReal.ofReal (T (a,b) y)^2 ≤ ENNReal.ofReal (ε^2) := le_add_self.trans h
  rw [← ENNReal.ofReal_pow (show 0 ≤ T (a,b) y from abs_nonneg _)] at h₂
  have h₃ := le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)).mp h₂) hε.le
  rw [abs_sub_comm (rotation K (u a) (u b) y)]
  exact ⟨h₁.trans (by nlinarith),h₃⟩

end KahlerRigidity.CheegerColding.MixedLimit
