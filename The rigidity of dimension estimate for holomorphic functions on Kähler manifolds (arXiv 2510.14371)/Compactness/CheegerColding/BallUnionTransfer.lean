import CheegerColding.SmallImage
import CheegerColding.MovingVolume
import CheegerColding.BishopGromov
import CheegerColding.RescaledSlopes

/-!
# Transporting relative volume in a finite family of balls
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
  {μ : Measure Y} {z : Y} {R : ℝ} {I : Finset ℕ} {b : ℕ → Y} {r : ℕ → ℝ}

private theorem ballUnion_margin {C : ℝ≥0∞}
    (hC : C < μ (ball z R ∩ ballUnion I b r)) :
    ∃ η : ℝ, 0 < η ∧ C < μ (ball z (R-η) ∩ ballUnion I b (fun i => r i - η)) := by
  let t (n : ℕ) := 1 / ((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let U (n : ℕ) := ball z (R-t n) ∩ ballUnion I b (fun i => r i - t n)
  have hm : Monotone U := by
    intro n m hnm x
    rintro ⟨hx,hy⟩
    have hs : t m ≤ t n := by unfold t; gcongr
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
    exact ⟨ball_subset_ball (sub_le_sub_left hs R) hx,mem_iUnion₂.mpr
      ⟨i,hi,ball_subset_ball (sub_le_sub_left hs _) hy⟩⟩
  have hs : ball z R ∩ ballUnion I b r ⊆ ⋃ n, U n := by
    rintro x ⟨hx,hy⟩
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
    have h₁ : Tendsto (fun n => R-t n) atTop (𝓝 R) := by simpa using ht.const_sub R
    have h₂ : Tendsto (fun n => r i-t n) atTop (𝓝 (r i)) := by simpa using ht.const_sub (r i)
    obtain ⟨n,hn,hn'⟩ := ((h₁.eventually (lt_mem_nhds (mem_ball.mp hx))).and
      (h₂.eventually (lt_mem_nhds (mem_ball.mp hy)))).exists
    exact mem_iUnion.mpr ⟨n,mem_ball.mpr hn,mem_iUnion₂.mpr ⟨i,hi,mem_ball.mpr hn'⟩⟩
  have h := hC.trans_le (measure_mono hs)
  rw [hm.measure_iUnion] at h
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp h
  exact ⟨t n,by unfold t; positivity,hn⟩

section
variable [BorelSpace Y] [ProperSpace Y] {o : Y}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  {p : ∀ i, X i} {L : PointedLimit o X p} [∀ i, ProperSpace (X i)]
  {ν : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasureOnCompacts (ν i)]

theorem MeasuredLimit.lower_ballUnion (H : MeasuredLimit L ν μ)
    {C : ℝ≥0∞} (hC : C < μ (ball z R ∩ ballUnion I b r)) :
    ∀ᶠ i in atTop, C < ν i (ball (L.sample i z) R ∩ ballUnion I (L.sample i ∘ b) r) := by
  let _ := H.regular
  obtain ⟨η,hη,h⟩ := ballUnion_margin hC
  let U := ball z (R-η) ∩ ballUnion I b (fun i => r i - η)
  have hU : IsOpen U := isOpen_ball.inter (isOpen_ballUnion _ _ _)
  let T := 1 + dist z o + ∑ i ∈ I, dist (b i) o
  have hp : 0 ≤ ∑ i ∈ I, dist (b i) o := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hT : 0 < T := by unfold T; positivity
  have hz : z ∈ closedBall o T := mem_closedBall.mpr (by unfold T; linarith)
  have hb (i) (hi : i ∈ I) : b i ∈ closedBall o T := mem_closedBall.mpr
    (le_add_of_nonneg_of_le (by positivity)
      (Finset.single_le_sum (f := fun i => dist (b i) o) (fun _ _ => dist_nonneg) hi))
  filter_upwards [H.vague.eventually_lt_open hU h,H.inverse.tracks T hT η hη] with i hi ht
  rw [H.inverse.push_apply ν i hU.measurableSet] at hi
  apply hi.trans_le
  apply measure_mono
  rintro x ⟨⟨hx,hy⟩,hx'⟩
  obtain ⟨l,hl,hy⟩ := mem_iUnion₂.mp hy
  exact ⟨mem_ball.mpr (by linarith only [mem_ball.mp hx,(abs_le.mp (ht x hx' z hz)).1]),
    mem_iUnion₂.mpr ⟨l,hl,mem_ball.mpr (by
      simp only [Function.comp_apply]
      linarith only [mem_ball.mp hy,(abs_le.mp (ht x hx' (b l) (hb l hl))).1])⟩⟩

end

section
open PoincareMT RiemannianMetric

universe u
variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}
    {w : ℕ → ℝ≥0∞} {q R : ℝ} {I : Finset ℕ} {r : ℕ → ℝ} {b : ℕ → Y}

theorem MeasuredLimit.eventually_ballUnion
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (hR : 0 < R)
    (h : ENNReal.ofReal q * μ (ball z R) < μ (ball z R ∩ ballUnion I b r)) :
    ∀ᶠ i in atTop, ENNReal.ofReal q * (M i).volume (ball (L.sample i z) R) <
      (M i).volume (ball (L.sample i z) R ∩ ballUnion I (L.sample i ∘ b) r) := by
  let _ := H.regular
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  let ν := fun i => w i • (M i).volume
  let _ : ∀ i, IsFiniteMeasureOnCompacts (ν i) := by
    intro i
    constructor
    intro A hA
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (hw i).lt_top hA.measure_lt_top
  obtain ⟨C,hC,hC'⟩ := exists_between h
  have ht := H.ball_volume_tendsto (continuous_modelVolume (m+1) (K^2))
    (fun _ hr => modelVolume_pos (by omega) (sq_nonneg K) hr)
    (Eventually.of_forall fun i => ((M i).bishop_gromov (hk i)).smul (w i))
    z (fun i => L.sample i z) (by simp) hR _ tendsto_const_nhds
  have hl : Tendsto (fun i => ν i (ball (L.sample i z) R)) atTop (𝓝 (μ (ball z R))) := by
    have hl' : Tendsto (fun i => (ν i).real (ball (L.sample i z) R)) atTop
        (𝓝 (μ.real (ball z R))) := ht.1
    simpa only [Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne] using
      ENNReal.tendsto_ofReal hl'
  have hu := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal q) hl (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [hu.eventually (gt_mem_nhds hC),H.lower_ballUnion hC']
    with i hi hi'
  have hh := lt_trans hi hi'
  unfold ν at hh
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm] at hh
  exact lt_of_not_ge fun hle => hh.not_ge (mul_le_mul_right hle _)

end

theorem preimage_scaled_ballUnion {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    {ρ : ℝ} {e : X ≃ Z} (hρ : 0 < ρ) (he : ∀ x y, dist (e x) (e y) = dist x y / ρ)
    (I : Finset ℕ) (z : ℕ → X) (r : ℕ → ℝ) :
    e ⁻¹' ballUnion I (e ∘ z) (fun i => r i / ρ) = ballUnion I z r := by
  simp only [ballUnion,preimage_iUnion,Function.comp_apply,preimage_scaled_ball hρ he,
    div_mul_cancel₀ _ hρ.ne']

end CheegerColding
