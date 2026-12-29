import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Exceptional sets for uniform control of first differences
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {X : Type*} [MetricSpace X]
  {o : X} {R r ε η : ℝ} {f : X → ℝ}

/-- A directional test with a strict inequality. The additive tolerance can be
sent to zero without interchanging a supremum and a weak limit. -/
def slopeBad (o : X) (R r ε η : ℝ) (f : X → ℝ) : Set X :=
  {x | x ∈ ball o R ∧ ∃ y, dist x y < r ∧ ε * dist x y + η < |f x - f y|}

theorem isOpen_slopeBad (hf : Continuous f) : IsOpen (slopeBad o R r ε η f) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,y,hy,he⟩
  have h₁ := (isOpen_lt (continuous_id.dist (continuous_const (y := y))) continuous_const).mem_nhds hy
  have h₂ := (isOpen_lt (show Continuous (fun z => ε * dist z y + η) by fun_prop)
    ((hf.sub (continuous_const (y := f y))).abs)).mem_nhds he
  filter_upwards [isOpen_ball.mem_nhds hx,h₁,h₂] with z hz hz₁ hz₂
  exact ⟨hz,y,hz₁,hz₂⟩

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {C : ℝ≥0∞}

omit [BorelSpace X] in
theorem slopeBad_of_tolerance (h : ∀ η : ℝ, 0 < η → μ (slopeBad o R r ε η f) ≤ C) :
    μ (slopeBad o R r ε 0 f) ≤ C := by
  let t (n : ℕ) := 1 / ((n:ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let U (n : ℕ) := slopeBad o R r ε (t n) f
  have hmono : Monotone U := by
    intro i j hij x
    rintro ⟨hx,y,hy,he⟩
    have hs : t j ≤ t i := by unfold t; gcongr
    exact ⟨hx,y,hy,lt_of_le_of_lt (add_le_add_right hs _) he⟩
  have hs : slopeBad o R r ε 0 f ⊆ ⋃ n, U n := by
    rintro x ⟨hx,y,hy,he⟩
    obtain ⟨n,hn⟩ := ((ht.const_add (ε * dist x y)).eventually (gt_mem_nhds he)).exists
    exact mem_iUnion.mpr ⟨n,hx,y,hy,hn⟩
  apply (measure_mono hs).trans
  rw [hmono.measure_iUnion]
  exact iSup_le fun n => h (t n) (by unfold t; positivity)

theorem measure_of_cost_balls [SecondCountableTopology X] {S U : Set X} {F : X → ℝ≥0∞}
    (h : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ball x r ⊆ U ∧
      μ (ball x (4*r)) ≤ C * ∫⁻ z in ball x r, F z ∂μ) :
    μ S ≤ C * ∫⁻ z in U, F z ∂μ := by
  classical
  choose! ρ hp hr hu hv using h
  obtain ⟨u,hs,hd,hc⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball S id ρ 1 hr 4 (by norm_num)
  have hct := hd.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun x hx => nonempty_ball.mpr (hp x (hs hx)))
  let _ := hct.to_subtype
  have hcov : S ⊆ ⋃ x : u, ball x.val (4 * ρ x.val) := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hc y hy
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxy (mem_ball_self (hp y hy))⟩
  have hsub : (⋃ x ∈ u, ball (id x) (ρ x)) ⊆ U :=
    iUnion₂_subset fun x hx => hu x (hs hx)
  have hsum := lintegral_mono_set (μ := μ) (f := F) hsub
  rw [lintegral_biUnion hct (fun _ _ => isOpen_ball.measurableSet) hd] at hsum
  refine ((measure_mono hcov).trans (measure_iUnion_le _)).trans
    (le_trans ?_ (mul_le_mul_right hsum C))
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => hv x.val (hs x.property)

end CheegerColding
