import CheegerColding.PoleRelation
import CheegerColding.MeasuredLimit

/-!
# Strict slope violations persist through pointed measured convergence
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {o z a b d : Y}
  {R r ε c η σ : ℝ}

private theorem pole_perturbation {X : Type*} [MetricSpace X]
    {x A B D : X} {y : Y} (hc : 0 ≤ c) (hc' : c ≤ 2)
    (ha : |dist y a - dist x A| ≤ σ) (hb : |dist y b - dist x B| ≤ σ)
    (hd : |dist y d - dist x D| ≤ σ) :
    |poleRelation a b d c y - poleRelation A B D c x| ≤ 4*σ := by
  have hs := mul_le_mul hc' hd (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg hc,← abs_mul] at hs
  rw [poleRelation,poleRelation,abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hs).1,(abs_le.mp hs).2]

variable [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} {f : Y → ℝ}

omit [BorelSpace Y] in
theorem slopeBad_margin {C : ℝ≥0∞} (hC : C < μ (slopeBad z R r ε 0 f)) :
    ∃ η : ℝ, 0 < η ∧ C < μ (slopeBad z (R-η) (r-η) ε η f) := by
  let t (n : ℕ) := 1 / ((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let U (n : ℕ) := slopeBad z (R-t n) (r-t n) ε (t n) f
  have hm : Monotone U := by
    intro i j hij x
    rintro ⟨hx,y,hy,he⟩
    have hs : t j ≤ t i := by unfold t; gcongr
    exact ⟨ball_subset_ball (sub_le_sub_left hs R) hx,y,by linarith,by linarith⟩
  have hs : slopeBad z R r ε 0 f ⊆ ⋃ n, U n := by
    rintro x ⟨hx,y,hy,he⟩
    have h₁ : Tendsto (fun n => R-t n) atTop (𝓝 R) := by simpa using ht.const_sub R
    have h₂ : Tendsto (fun n => r-t n) atTop (𝓝 r) := by simpa using ht.const_sub r
    obtain ⟨n,hn,hn',hn''⟩ := ((h₁.eventually (lt_mem_nhds (mem_ball.mp hx))).and
      ((h₂.eventually (lt_mem_nhds hy)).and
        ((ht.const_add (ε * dist x y)).eventually (gt_mem_nhds he)))).exists
    exact mem_iUnion.mpr ⟨n,mem_ball.mpr hn,y,hn',hn''⟩
  have h := hC.trans_le (measure_mono hs)
  rw [hm.measure_iUnion] at h
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp h
  exact ⟨t n,by unfold t; positivity,hn⟩

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  {p : ∀ i, X i} {L : PointedLimit o X p} [ProperSpace Y] [∀ i, ProperSpace (X i)]
  {ν : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasureOnCompacts (ν i)]

theorem MeasuredLimit.lower_slopeBad (H : MeasuredLimit L ν μ)
    (hR : 0 < R) (hr : 0 < r) (he : 0 < ε) (hc : 0 ≤ c) (hc' : c ≤ 2)
    {C : ℝ≥0∞} (hC : C < μ (slopeBad z R r ε 0 (poleRelation a b d c))) :
    ∀ᶠ i in atTop, C < ν i (slopeBad (L.sample i z) R r ε 0
      (poleRelation (L.sample i a) (L.sample i b) (L.sample i d) c)) := by
  let _ := H.regular
  obtain ⟨η,hη,h⟩ := slopeBad_margin hC
  let U := slopeBad z (R-η) (r-η) ε η (poleRelation a b d c)
  have hU : IsOpen U := isOpen_slopeBad continuous_poleRelation
  let σ := η / (8+ε)
  have hσ : 0 < σ := by unfold σ; positivity
  have hση : σ * (8+ε) = η := div_mul_cancel₀ _ (by positivity)
  have hσ' : σ ≤ η := by nlinarith
  let T := dist a o + dist b o + dist d o + dist z o + R + r
  have hT : 0 < T := by unfold T; positivity
  have ha : a ∈ closedBall o T := mem_closedBall.mpr (by unfold T; linarith [dist_nonneg (x := b) (y := o),dist_nonneg (x := d) (y := o),dist_nonneg (x := z) (y := o)])
  have hb : b ∈ closedBall o T := mem_closedBall.mpr (by unfold T; linarith [dist_nonneg (x := a) (y := o),dist_nonneg (x := d) (y := o),dist_nonneg (x := z) (y := o)])
  have hd : d ∈ closedBall o T := mem_closedBall.mpr (by unfold T; linarith [dist_nonneg (x := a) (y := o),dist_nonneg (x := b) (y := o),dist_nonneg (x := z) (y := o)])
  have ht : dist z o + R + r ≤ T := by
    unfold T
    linarith [dist_nonneg (x := a) (y := o),dist_nonneg (x := b) (y := o),dist_nonneg (x := d) (y := o)]
  filter_upwards [H.vague.eventually_lt_open hU h,H.inverse.tracks T hT σ hσ,
    L.distortion T hT σ hσ] with i hi hi' hi''
  rw [H.inverse.push_apply ν i hU.measurableSet] at hi
  apply hi.trans_le
  apply measure_mono
  rintro x ⟨⟨hx,y,hy,hh⟩,hxi⟩
  have h₁ := hi' x hxi
  have h₂ := h₁ z (mem_closedBall.mpr (by linarith))
  have hy' : y ∈ closedBall o T := mem_closedBall.mpr (by
    linarith only [ht,mem_ball.mp hx,hy,dist_triangle y (H.inverse.pull i x) o,
      dist_comm y (H.inverse.pull i x),dist_triangle (H.inverse.pull i x) z o,hη])
  have h₃ := h₁ y hy'
  refine ⟨mem_ball.mpr (by linarith only [mem_ball.mp hx,(abs_le.mp h₂).1,hσ']),
    L.sample i y,by linarith only [hy,(abs_le.mp h₃).1,hσ'],?_⟩
  have hw := hi'' y hy'
  have h₄ := abs_le.mp (pole_perturbation hc hc' (h₁ a ha) (h₁ b hb) (h₁ d hd))
  have h₅ := abs_le.mp (pole_perturbation hc hc' (by rw [abs_sub_comm]; exact hw a ha)
    (by rw [abs_sub_comm]; exact hw b hb) (by rw [abs_sub_comm]; exact hw d hd)
    (y := y) (x := L.sample i y) (a := a) (b := b) (d := d)
    (A := L.sample i a) (B := L.sample i b) (D := L.sample i d) (σ := σ))
  have h₆ := mul_le_mul_of_nonneg_left (abs_le.mp h₃).1 he.le
  rw [lt_abs] at hh ⊢
  rcases hh with hh|hh
  · left; linarith only [hh,h₄.2,h₅.1,hση,h₆]
  · right; linarith only [hh,h₄.1,h₅.2,hση,h₆]

end CheegerColding
