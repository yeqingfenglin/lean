import CheegerColding.SegmentSelection
import CheegerColding.VolumeGrowth
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory

/-!
# A segment selection estimate for measurable data

The Vitali–Carathéodory theorem supplies a pointwise majorant, so the
estimate survives restriction to a selected geodesic even if the data
include the infinite indicator of a set of volume zero.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric
open scoped ENNReal

/-- Parameter time integral, without a factor of endpoint distance. -/
def timeCost {X : Type*} [MetricSpace X] (f : X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0:ℝ) 1, segmentMinimum f x y t ∂volume

theorem timeCost_mono {X : Type*} [MetricSpace X] {f g : X → ℝ≥0∞} (h : ∀ x, f x ≤ g x)
    (x y : X) : timeCost f x y ≤ timeCost g x y := by
  apply lintegral_mono
  intro t
  exact le_iInf fun z => le_iInf fun h₁ => le_iInf fun h₂ =>
    (segmentMinimum_le f h₁ h₂).trans (h z)

theorem measurable_timeCost {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → ℝ≥0∞} (hf : Continuous f) (x : X) :
    Measurable (timeCost f x) := by
  have h : Measurable (fun a : X × X => timeCost f a.1 a.2) :=
    (measurable_segmentMinimum hf).lintegral_prod_right'
  exact h.comp measurable_prodMk_left

theorem time_cost_scale {W S ε : ℝ≥0∞} (hW : W ≠ ⊤) (hS : S ≠ ⊤)
    (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧
      4*S*ENNReal.ofReal τ*W < ε := by
  have hC : 4 * S * W ≠ ⊤ := by finiteness
  have hτ : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have h := ENNReal.Tendsto.const_mul hτ (Or.inr hC)
  rw [mul_zero] at h
  obtain ⟨t,ht,hb⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (h.eventually (gt_mem_nhds hε))).exists
  exact ⟨t,ht,lt_of_eq_of_lt (by ac_rfl) hb⟩

private theorem time_cost_bound {a b v w s t ε : ℝ≥0∞}
    (ha : a ≠ 0) (ha' : a ≠ ⊤) (hb : b ≠ 0) (hb' : b ≠ ⊤)
    (hva : v ≤ w*a) (hvb : v ≤ w*b) (h : 4*s*t*w < ε) :
    (a+b)*(s*(t*v+t*v)) < a*b*ε := by
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_mul_right (mul_ne_zero ha hb)
    (ENNReal.mul_ne_top ha' hb') h)
  rw [add_mul]
  calc
    _ ≤ a*(s*(t*(w*b)+t*(w*b))) + b*(s*(t*(w*a)+t*(w*a))) :=
      add_le_add (mul_le_mul_right (mul_le_mul_right
        (add_le_add (mul_le_mul_right hvb _) (mul_le_mul_right hvb _)) _) _)
        (mul_le_mul_right (mul_le_mul_right
        (add_le_add (mul_le_mul_right hva _) (mul_le_mul_right hva _)) _) _)
    _ = _ := by ring

/-- For fixed outer radius and endpoint volume ratios there is one
smallness threshold, independent of the metric and the endpoint sets. -/
theorem uniform_time_cost (m : ℕ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (W : ℝ≥0∞) (hW : W ≠ ⊤) :
    ∃ τ : ℝ, 0 < τ ∧
    ∀ {X : Type*} [MetricSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
      {g : RiemannianMetric (m+1) X} (D : LeviCivitaData g),
    MetricComplete g → (∀ x y, dist x y = (g.edist x y).toReal) →
    ∀ {k : ℝ}, 0 ≤ k → k ≤ 1 →
    (∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v) →
    ∀ {o : X} {A B : Set X}, MeasurableSet A → MeasurableSet B →
    A ⊆ ball o R → B ⊆ ball o R → g.volumeMeasure A ≠ 0 → g.volumeMeasure B ≠ 0 →
    g.volumeMeasure (ball o (3*R)) ≤ W * g.volumeMeasure A →
    g.volumeMeasure (ball o (3*R)) ≤ W * g.volumeMeasure B →
    ∀ {f : X → ℝ≥0∞}, Measurable f →
    (∫⁻ z in ball o (3*R), f z ∂g.volumeMeasure) ≤
      ENNReal.ofReal τ * g.volumeMeasure (ball o (3*R)) →
    (∫⁻ x in A, ∫⁻ y in B, timeCost f x y ∂g.volumeMeasure ∂g.volumeMeasure) <
      g.volumeMeasure A * g.volumeMeasure B * ENNReal.ofReal ε := by
  obtain ⟨τ,hτ,hsmall⟩ := time_cost_scale hW (segmentConstant_ne_top (m+1) 1 R)
    (ENNReal.ofReal_pos.mpr hε)
  refine ⟨τ,hτ,?_⟩
  intro X _ _ _ _ _ _ g D hc hd k hk hk' hRic o A B hA hB ha hb ha0 hb0 hva hvb f hf hi
  let _ : ProperSpace X := proper_of_complete hc hd
  let μ := g.volumeMeasure
  let V := ball o (3*R)
  let _ : μ.IsOpenPosMeasure := g.volumeMeasure_isOpenPosMeasure
  have hv : 0 < μ V := isOpen_ball.measure_pos μ (nonempty_ball.mpr (by positivity))
  have hvf : μ V < ⊤ := measure_ball_lt_top
  let _ : IsFiniteMeasure (μ.restrict V) := ⟨by simpa⟩
  obtain ⟨F,hle,hF,hI⟩ := exists_le_lowerSemicontinuous_lintegral_ge (μ.restrict V) f hf
    (mul_ne_zero (ENNReal.ofReal_pos.mpr hτ).ne' hv.ne')
  have hI' := hI.trans (add_le_add_left hi _)
  have hbound := segment_time_inequality_lsc D (by omega) hc hd hk hR
    (by intro x _; simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_mul]
        using hRic x) hA hB ha hb hF
  refine lt_of_le_of_lt (lintegral_mono fun x => lintegral_mono fun y =>
    timeCost_mono hle x y) ?_
  have hcst : segmentConstant (m+1) k R ≤ segmentConstant (m+1) 1 R := by
    unfold segmentConstant; gcongr
  have haf : μ A ≠ ⊤ := ((measure_mono ha).trans_lt measure_ball_lt_top).ne
  have hbf : μ B ≠ ⊤ := ((measure_mono hb).trans_lt measure_ball_lt_top).ne
  apply lt_of_le_of_lt _ (time_cost_bound ha0 haf hb0 hbf hva hvb hsmall)
  exact hbound.trans ((mul_le_of_le_one_right zero_le
    (ENNReal.ofReal_le_one.mpr (by norm_num))).trans
    (mul_le_mul_right (mul_le_mul' hcst hI') _))

end CheegerColding
