import KahlerRigidity.CheegerColding.MovingCenter
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Average

/-!
# Transfer of ball averages in a measured Euclidean blow-down

Only the projection to Euclidean space is required to be measurable.
The comparison map from the limit can be discontinuous. On rescaled
balls, asymptotic control of the normalized functions permits replacing
their values by the values of the limit at the projected points.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter MeasureTheory Metric
open scoped Topology ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {k : ℕ}

omit [MetricSpace X] in
private theorem average_close {s : Set X} (hs : μ s ≠ ⊤) {f g : X → ℂ}
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ y ∈ s, dist (f y) (g y) ≤ δ) :
    dist (⨍ y in s, f y ∂μ) (⨍ y in s, g y ∂μ) ≤ δ := by
  rw [dist_eq_norm,setAverage_eq,setAverage_eq,← smul_sub,← integral_sub hf hg,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hu := norm_setIntegral_le_of_norm_le_const (f := fun y => f y - g y) hs.lt_top
    (fun y hy => by simpa only [dist_eq_norm] using h y hy)
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (μ.real s)⁻¹)).trans ?_
  rcases (measureReal_nonneg (μ := μ) (s := s)).eq_or_lt with h0|h0
  · simpa [← h0]
  · rw [mul_comm δ, inv_mul_cancel_left₀ h0.ne']

namespace BlowDown

variable (D : BlowDown X (0 : EuclideanSpace ℝ (Fin k)))

/-- The original ball corresponding to the ball of center x and radius r in the limit. -/
def sourceBall (i : ℕ) (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) : Set X :=
  ball (D.sample i x) (D.scale i * r)

/-- The measured part of convergence in moving charts. The weak convergence
tests involve fixed Euclidean functions only. The offset convention
uses x - t on the ball about zero. -/
structure Measured (μ : Measure X) where
  coord : ℕ → X → EuclideanSpace ℝ (Fin k)
  measurable : ∀ i, Measurable (coord i)
  close : ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
    ∀ y : X, dist (D.center i) y ≤ D.scale i * R →
      ‖coord i y‖ ≤ R + 1 ∧ dist y (D.sample i (coord i y)) < D.scale i * δ
  weak : ∀ x : EuclideanSpace ℝ (Fin k), ∀ r : ℝ, 0 < r → ∀ G : EuclideanSpace ℝ (Fin k) → ℂ, Continuous G →
    Tendsto (fun i => ⨍ y in D.sourceBall i x r, G (coord i y) ∂μ)
      atTop (𝓝 (⨍ t in ball (0 : EuclideanSpace ℝ (Fin k)) r, G (x - t)))

/-- Source-side mean-value error. Only normalized functions of the specified
degree are tested. This is a geometric hypothesis at nearly Euclidean scales. -/
def MeanDefect (μ : Measure X) (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ f : ℕ → X → ℂ, (∀ i, f i ∈ growthSpace A p d) →
    (∀ i y, dist (D.center (φ i)) y ≤ D.scale (φ i) → ‖f i y‖ ≤ 1) →
    ∀ x : EuclideanSpace ℝ (Fin k), ∀ r : ℝ, 0 < r →
      Tendsto (fun i => ⨍ y in D.sourceBall (φ i) x r, (f i y - f i (D.sample (φ i) x)) ∂μ)
        atTop (𝓝 0)

variable {D} {A : Subalgebra ℂ (X → ℂ)} {p : X} {d : ℕ}
  {φ : ℕ → ℕ} {f : ℕ → X → ℂ} {F : EuclideanSpace ℝ (Fin k) → ℂ}

theorem Measured.uniform_on_ball (M : D.Measured μ) (hc : UniformGradient A)
    (h : ∀ x, ThreeCircle x A) (hφ : StrictMono φ)
    (hg : ∀ i, f i ∈ growthSpace A p d)
    (hn : ∀ i y, dist (D.center (φ i)) y ≤ D.scale (φ i) → ‖f i y‖ ≤ 1)
    (ha : TendstoLocallyUniformly (fun i z => f i (D.sample (φ i) z)) F atTop)
    (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ D.sourceBall (φ i) x r,
      ‖M.coord (φ i) y‖ ≤ 2 + ‖x‖ + r + 1 ∧
      dist (f i y) (F (M.coord (φ i) y)) < ε := by
  let R := 2 + ‖x‖ + r
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨δ,hδ,hb⟩ := hc.normalized h p d (show 1 ≤ R+1 by linarith) (ε/2) (by positivity)
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp ha _
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) (R+1))
  filter_upwards [hφ.tendsto_atTop.eventually (D.bounds x),
    hφ.tendsto_atTop.eventually (M.close R hR (min 1 δ) (by positivity)),
    Metric.tendstoUniformlyOn_iff.mp hu (ε/2) (by positivity)] with i hx hi he
  intro y hy
  have hy' : dist y (D.sample (φ i) x) < D.scale (φ i) * r := hy
  rw [dist_comm] at hy'
  have h₁ : dist (D.center (φ i)) y ≤ D.scale (φ i) * R := by
    unfold R
    rw [mul_add]
    exact (dist_triangle _ _ _).trans (add_le_add hx hy'.le)
  obtain ⟨hz,ha'⟩ := hi y h₁
  let z := M.coord (φ i) y
  have hs := D.pos (φ i)
  have h₂ : dist (D.center (φ i)) (D.sample (φ i) z) ≤ D.scale (φ i) * (R+1) := by
    rw [mul_add,mul_one]
    exact (dist_triangle _ y _).trans (add_le_add h₁
      (ha'.le.trans (mul_le_of_le_one_right hs.le (min_le_left ..))))
  have hv := hb _ _ hs _ (hg i) (hn i) _ _
    (h₁.trans (mul_le_mul_of_nonneg_left (by linarith) hs.le)) h₂
    (ha'.trans_le (mul_le_mul_of_nonneg_left (min_le_right ..) hs.le))
  have hw := he z (by simpa [mem_closedBall,z] using hz)
  rw [dist_comm] at hw
  exact ⟨hz,(dist_triangle _ _ _).trans_lt ((add_lt_add hv hw).trans_eq (add_halves _))⟩

variable [OpensMeasurableSpace X]

/-- The measure and the scalar mean defect give the Euclidean mean-value
identity. No differentiability or polynomial representation of F is used. -/
theorem Measured.ball_identity (M : D.Measured μ)
    (hf : ∀ y r, 0 < r → μ (ball y r) ≠ ⊤)
    (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A)
    (hcont : ∀ g ∈ A, Continuous g) (hm : D.MeanDefect μ A p d)
    (hφ : StrictMono φ) (hg : ∀ i, f i ∈ growthSpace A p d)
    (hn : ∀ i y, dist (D.center (φ i)) y ≤ D.scale (φ i) → ‖f i y‖ ≤ 1)
    (ha : TendstoLocallyUniformly (fun i z => f i (D.sample (φ i) z)) F atTop)
    (hF : Continuous F) (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) (hr : 0 < r) :
    (∫ t in ball (0 : EuclideanSpace ℝ (Fin k)) r, (F (x-t) - F x)) = 0 := by
  let G (z : EuclideanSpace ℝ (Fin k)) := F z - F x
  let U (i : ℕ) (y : X) := f i y - f i (D.sample (φ i) x)
  let V (i : ℕ) (y : X) := G (M.coord (φ i) y)
  let s (i : ℕ) := D.sourceBall (φ i) x r
  have hG : Continuous G := hF.sub continuous_const
  have hw := (M.weak x r hr G hG).comp hφ.tendsto_atTop
  have hv : Tendsto (fun i => ⨍ y in s i, V i y ∂μ) atTop (𝓝 0) := by
    refine (hm φ hφ f hg hn x r hr).congr_dist ?_
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ht := (tendstoLocallyUniformlyOn_univ.mpr ha).tendsto_at (Set.mem_univ x)
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) (2+‖x‖+r+1)).exists_bound_of_continuousOn
      hG.continuousOn
    filter_upwards [M.uniform_on_ball hc h hφ hg hn ha x r hr (ε/4) (by positivity),
      Metric.tendsto_nhds.mp ht (ε/4) (by positivity)] with i hi hi'
    have hs : μ (s i) ≠ ⊤ := hf _ _ (mul_pos (D.pos _) hr)
    let _ : IsFiniteMeasure (μ.restrict (s i)) := ⟨by simpa using hs.lt_top⟩
    have hV (y : X) (hy : y ∈ s i) : ‖V i y‖ ≤ B :=
      hB _ (by simpa [mem_closedBall] using (hi y hy).1)
    have hUV (y : X) (hy : y ∈ s i) : dist (U i y) (V i y) ≤ ε/2 :=
      (dist_sub_sub_le ..).trans ((add_lt_add (hi y hy).2 hi').le.trans (by linarith))
    have hmeas : MeasurableSet (s i) := measurableSet_ball
    have hVi : IntegrableOn (V i) (s i) μ :=
      Integrable.of_bound (hG.measurable.comp (M.measurable _)).aestronglyMeasurable B
        ((ae_restrict_mem hmeas).mono hV)
    have hUi : IntegrableOn (U i) (s i) μ := by
      refine Integrable.of_bound ((hcont _ (hg i).1).sub continuous_const).aestronglyMeasurable
        (ε/2+B) ((ae_restrict_mem hmeas).mono fun y hy => ?_)
      exact (norm_le_norm_sub_add (U i y) (V i y)).trans
        (add_le_add (by rw [← dist_eq_norm]; exact hUV y hy) (hV y hy))
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    exact (average_close hs hUi hVi (by positivity) hUV).trans_lt (half_lt_self hε)
  have hzero : (⨍ t in ball (0 : EuclideanSpace ℝ (Fin k)) r, G (x-t)) = 0 := tendsto_nhds_unique hw hv
  rw [setAverage_eq] at hzero
  have hpos := ENNReal.toReal_pos (measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin k))) 0 hr).ne'
    measure_ball_ne_top
  exact (smul_eq_zero.mp hzero).resolve_left (inv_ne_zero hpos.ne')

end BlowDown
end KahlerRigidity.CheegerColding
