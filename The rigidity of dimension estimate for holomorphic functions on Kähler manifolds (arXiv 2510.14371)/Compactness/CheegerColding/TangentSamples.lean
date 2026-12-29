import CheegerColding.WeightedSamples

/-!
# A single smooth approximation for all balls in a tangent

Choose the accuracy in the unscaled spaces to be smaller than a
vanishing multiple of the scale to the dimension. The same diagonal
works for all centers and all positive radii.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

universe u
variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}
    {T : Type*} [MetricSpace T] {v : T}

theorem TangentAt.smooth_samples (A : TangentAt z v)
    (M : ∀ j, RicciModel m (k j) (X j)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ) :
    ∃ (Z : ℕ → Type u) (_ : ∀ i, MetricSpace (Z i)) (_ : ∀ i, MeasurableSpace (Z i))
        (_ : ∀ i, BorelSpace (Z i)) (q : ∀ i, Z i)
        (κ : ℕ → ℝ) (N : ∀ i, RicciModel m (κ i) (Z i)),
      Tendsto κ atTop (𝓝 0) ∧ ∃ P : PointedLimit v Z q, ∀ w : T, ∀ R : ℝ, 0 < R →
        Tendsto (fun i => dist ((N i).volume.real (ball (P.sample i w) R))
          (μ.real (ball (A.limit.sample i w).val (R*(A.scale i).val)) / (A.scale i).val^(m+1)))
          atTop (𝓝 0) := by
  obtain ⟨Z,d,b,hb,q,κ,N,hκ,P,j,ht⟩ := A.smooth_weighted_samples M hk
    (fun _ => 1) (fun _ => ENNReal.one_ne_top) (by simpa only [one_smul] using H)
  exact ⟨Z,d,b,hb,q,κ,N,hκ,P,by simpa only [ENNReal.toReal_one,one_mul] using ht⟩

end CheegerColding
