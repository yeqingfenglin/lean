import InteriorCMA.FinalCharts
import InteriorCMA.Charts
import InteriorCMA.Endpoint

/-!
# Interior estimates with distributional density data

The root g can be any integrable representative. The comparison test
and the mixed trace inequality use the representative constructed from
its corrected averages. The Lipschitz estimate additionally uses (4.17).
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
open Metric Set MeasureTheory Laplacian PshLines
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace InteriorCMA
open Annuli Density
variable {n : ℕ} (o : ComplexModel n) {α β K m L I U H : ℝ}

theorem laplacian_from_distribution
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ u g : ComplexModel n → ℝ, Continuous u →
      PlurisubharmonicOn (fun z => (u z : EReal)) (ball o 2) →
      GradientBound u (ball o 2) α K → Data o g m L → (∫ z in ball o 2, g z) ≤ I →
      (∀ p ∈ ball o 1, ChartInput 0 (zoom p (1/2) u) (pull p (1/2) (representative o g L))) →
      (∀ t, 0 < t → t ≤ 1/2 → ∀ p ∈ ball o 1,
        0 ≤ green u t p - u p ∧ green u t p - u p ≤ C*t^2) ∧
      ∀ f : ComplexModel n → ℝ, ContDiff ℝ 2 f → Function.support f ⊆ ball o 1 →
        (∀ p, 0 ≤ f p) → 0 ≤ (∫ z, u z * Δ f z) ∧
          (∫ z, u z * Δ f z) ≤ 8*((n:ℝ)+1)*C*∫ z, f z := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨C,hC,h⟩ := psh_interior_laplacian o (I := I) hn hα hα1 hK hm hL
  refine ⟨C,hC,?_⟩
  intro u g hu hs grad data mass hin
  apply h u _ hu hs grad (data.toRootMean hm.le mass _)
  intro p hp
  exact data.chart hm mass (by norm_num) (in_half_chart hp) hu
    (psh_submean_every_ball hs) grad (alpha_positive hn hα)
    ((hin p hp).toAnalyticInput (grad.chart (by norm_num) (in_half_chart hp)) (alpha_positive hn hα))

/-- Section 4 including the endpoint estimate with a solution-independent
Lipschitz constant, conditional on the two chart inputs and weak Harnack. -/
theorem lipschitz_from_distribution
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (hU : 0 ≤ U) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u g : ComplexModel n → ℝ, Continuous u →
      PlurisubharmonicOn (fun z => (u z : EReal)) (ball o 2) →
      (∀ z ∈ ball o 2, |u z| ≤ U) → GradientBound u (ball o 2) α K →
      Data o g m L → (∫ z in ball o 2, g z) ≤ I →
      (∀ p ∈ ball o (3/2), ChartInput 0 (zoom p (1/4) u) (pull p (1/4) (representative o g L))) →
      (∀ t, 0 < t → t ≤ 1/8 → ∀ x ∈ ball o 1, WeakHarnack (normalized u t) x H) →
      GradientBound u (ball o 1) 1 C := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨C,hC,h⟩ := lipschitz_unit_ball o (I := I) hn hα hα1 hK hm hL hU hH
  refine ⟨C,hC,?_⟩
  intro u g hu hs hb grad data mass hin hh
  refine h u _ hu hb grad (data.toRootMean hm.le mass _) ?_ hh
  intro p hp
  exact data.chart hm mass (by norm_num) (by norm_num; exact hp) hu
    (psh_submean_every_ball hs) grad (alpha_positive hn hα)
    ((hin p hp).toAnalyticInput (grad.chart (by norm_num) (by norm_num; exact hp)) (alpha_positive hn hα))

/-- Section 3 up to the Li–Li–Zhang theorem. -/
theorem holder_from_psh (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) :
    ∃ η D : ℝ, 1-β/((n:ℝ)*(2+β)-1) < η ∧ η ≤ 1 ∧ 0 < D ∧
    ∀ u g : ComplexModel n → ℝ, Continuous u →
      PlurisubharmonicOn (fun z => (u z : EReal)) (ball o 2) →
      GradientBound u (ball o 2) α K →
      Continuous g → (∀ z ∈ ball o 2, m ≤ g z ∧ g z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, g x ^ n - g y ^ n ≤ L * dist y x ^ β) →
      (∀ p ∈ ball o 1, ∀ j, ChartInput 0 (zoom p (radius j/2) u) (pull p (radius j/2) g)) →
      GradientBound u (ball o 1) η D := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨η,D,hη,hη1,hD,h⟩ := holder_unit_ball o hn hα hα1 hβ hβ1 hK hm M hL
  refine ⟨η,D,hη,hη1,hD,?_⟩
  intro u g hu hs grad hg hv hf hin
  apply h u g grad hg hv hf
  intro p hp j
  let a := radius j/2
  have ha : 0 < a := half_pos (radius_pos j)
  have hp' : p ∈ ball o (2-2*a) :=
    ball_subset_ball (show (1:ℝ) ≤ 2-2*a by unfold a; linarith [radius_le j]) hp
  have hc : Continuous (pull p a g) := by unfold pull; fun_prop
  apply ((hin p hp j).toAnalyticInput (grad.chart ha hp') (alpha_positive hn hα)).toLaws (by unfold zoom; fun_prop) ((psh_submean_every_ball hs).chart ha hp')
    (grad.chart ha hp') (alpha_positive hn hα)
  · intro z _
    exact (hc.pow n).continuousAt.upperSemicontinuousAt
  intro t ht ht1 z hz
  apply green_lower ht (radial_integrable hc z t)
  intro s hst
  have hi : IntegrableOn (fun y => pull p a g (z+s • y)) (closedBall (0:ComplexModel n) 1)
      volume := ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  obtain ⟨y,hy,hav⟩ := exists_le_setAverage
    (measure_closedBall_pos volume (0:ComplexModel n) zero_lt_one).ne' measure_closedBall_lt_top.ne hi
  have hy' := chart_inside hp' (zoom_mem p ha (interior_inclusion hz ht1 (shifted_mem hst hy)))
  exact (hm.le.trans (hv _ hy').1).trans hav

end InteriorCMA
