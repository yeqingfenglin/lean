import InteriorCMA.Distribution
import PshLines.FirstPass.PshDiscLocalGlobal
import PshLines.PSHD.DiscRecovery

/-!
# The psh submean input on ordinary Euclidean balls

Use the local-to-global disc theorem and real ball submean from PshLines.
This removes the independent ball-submean hypothesis for the original
potential in the distributional estimate.
-/

open MeasureTheory Metric Set Laplacian Filter PshLines
open PshLines.FirstPass (ComplexModel)
namespace InteriorCMA
variable {n : ℕ} {o : ComplexModel n} {u : ComplexModel n → ℝ}

theorem psh_ballMean (hp : PlurisubharmonicOn (fun z => (u z : EReal)) (ball o 2))
    (p : ComplexModel n) (hz : p ∈ ball o 1) (s : ℝ) (hs : s ∈ Ioo 0 (1/2:ℝ)) :
    u p ≤ ballMean u s p := by
  have hb : closedBall p s ⊆ ball o 2 := by
    intro z h
    apply mem_ball.mpr
    linarith [mem_ball.mp hz, mem_closedBall.mp h, dist_triangle z p o, hs.2]
  have h := PshLines.PSHD.real_ball_submean hp.discPshOn volume p hs.1 hb
  have he : closedBall p s =ᵐ[(volume : Measure (ComplexModel n))] ball p s := by
    have hne : ∀ᵐ z ∂volume, z ∉ sphere p s := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using Measure.addHaar_sphere_of_ne_zero volume p hs.1.ne'
    filter_upwards [hne] with z hz
    simp only [mem_sphere] at hz
    exact propext (show dist z p ≤ s ↔ dist z p < s from
      ⟨fun h => lt_of_le_of_ne h hz, fun h => h.le⟩)
  have hpos := ENNReal.toReal_pos (measure_ball_pos volume p hs.1).ne' measure_ball_lt_top.ne
  rw [ballMean_eq_setAverage _ _ hs.1,setAverage_eq,smul_eq_mul,measureReal_def,
    measure_congr he, setIntegral_congr_set he, le_inv_mul_iff₀ hpos]
  exact h

/-- Both conclusions in the interior Laplacian proposition of Section 4.1.
The density input is a mean inequality for its Borel representative,
and the Green identities are required in translated half-scale charts. -/
theorem psh_interior_laplacian (o : ComplexModel n) {α K m L I : ℝ}
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ u g : ComplexModel n → ℝ, Continuous u →
      PlurisubharmonicOn (fun z => (u z : EReal)) (ball o 2) →
      GradientBound u (ball o 2) α K → RootMeanData o g (1/2) m L I →
      (∀ p ∈ ball o 1, GreenLaws 0 (zoom p (1/2) u) (pull p (1/2) g)) →
      (∀ t, 0 < t → t ≤ 1/2 → ∀ p ∈ ball o 1,
        0 ≤ green u t p - u p ∧ green u t p - u p ≤ C*t^2) ∧
      ∀ f : ComplexModel n → ℝ, ContDiff ℝ 2 f → Function.support f ⊆ ball o 1 →
        (∀ p, 0 ≤ f p) → 0 ≤ (∫ z, u z * Δ f z) ∧
          (∫ z, u z * Δ f z) ≤ 8*((n:ℝ)+1)*C*∫ z, f z := by
  obtain ⟨C,hC,h⟩ := interior_laplacian o (I := I) hn hα hα1 hK hm hL
  exact ⟨C,hC, fun u g hu hp hg hroot hl => h u g hu hg hroot hl (psh_ballMean hp)⟩

end InteriorCMA
