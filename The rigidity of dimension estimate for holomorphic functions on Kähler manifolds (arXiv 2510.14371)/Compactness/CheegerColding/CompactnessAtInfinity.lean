import CheegerColding.BlowDownDiagonal

/-!
# Compactness at infinity for the dimension rigidity argument

A limit obtained from prescribed scales carries a full-support normalized
measure. In the collapsed case almost every point gives a lower-dimensional
Euclidean tangent with a diagonal realization on the original manifold.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

open PoincareMT RiemannianMetric

universe u
variable {m j : ℕ} {X : Type u} [MetricSpace X] [MeasurableSpace X]
    {Z : Type*} [MetricSpace Z] {p : X} {o q : Z}
    {r : ℕ → Ioi (0 : ℝ)} {f : ℕ → Z → X}

/-- The scale, centers and samples of the diagonal sequence are fixed
by the index map and the tangent approximations. The two volume
statements here have different normalizations. -/
structure EuclideanDiagonal (μ : Measure X) (D j : ℕ) (r : ℕ → Ioi (0 : ℝ))
    (f : ℕ → Z → X) (q : Z) where
  index : ℕ → ℕ
  increasing : StrictMono index
  zoom : ℕ → Ioi (0 : ℝ)
  small : Tendsto (fun i => (zoom i).val) atTop (𝓝 0)
  chart : ℕ → Flat j → Z
  base : ∀ i, chart i 0 = q
  tangent : Approximates 0 zoom chart
  grows : Tendsto (fun i => (r (index i)).val * (zoom i).val) atTop atTop
  measured : NormalizedLimit 0 μ (unitVolume j)
    (fun i => productScale (r (index i)) (zoom i)) (fun i => f (index i) ∘ chart i)
  collapse : Tendsto (fun i => μ.real (ball (f (index i) q) ((r (index i)).val * (zoom i).val)) /
    ((r (index i)).val * (zoom i).val)^D) atTop (𝓝 0)

variable [BorelSpace X]

/-- The rank drop is proved on this diagonal, by ordinary Euclidean
volume convergence in the hypothetical full-dimensional case. -/
theorem Approximates.euclidean_diagonal (h : Approximates o r f)
    (M : RicciModel m 0 X) (hm : 0 < m) (hz : asymptoticRatio M p = 0)
    (hc : ∀ i, f i o = p) (hr : Tendsto (fun i => (r i).val) atTop atTop)
    (hj : j ≤ m+1) (ht : TangentAt q (0 : Flat j)) :
    j < m+1 ∧ Nonempty (EuclideanDiagonal M.volume (m+1) j r f q) := by
  obtain ⟨ψ,s,g,hψ,hs,hq,hg,hl,ha,hv⟩ := h.collapsing_diagonal M hz hc hr ht
  refine ⟨lt_of_le_of_ne hj ?_,⟨⟨ψ,hψ,s,hs,g,hq,hg,hl,ha.euclidean_measured M,hv⟩⟩⟩
  intro he
  subst j
  have hu := ha.euclidean_unit M hm (IsometryEquiv.refl _)
  simp only [Function.comp_apply,hq,productScale] at hu
  exact (euclideanUnitBallVolume_pos (m+1)).ne (tendsto_nhds_unique hv hu)

/-- Simultaneous subsequential convergence, normalized volume, and
realization of the Euclidean tangents required in the collapsed case.
The scale sequence is specified before any limiting space is chosen. -/
theorem compactness_at_infinity (M : RicciModel m 0 X) (hm : 0 < m)
    (p : X) (r : ℕ → Ioi (0 : ℝ)) (hr : Tendsto (fun i => (r i).val) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (o : Y) (ν : Measure Y) (f : ℕ → Y → X),
      StrictMono φ ∧ HasSegments Y ∧ (∀ i, f i o = p) ∧
      NormalizedLimit o M.volume ν (r ∘ φ) f ∧ AtInfinity p o ∧
      ∀ᵐ y ∂ν, ∃ j ≤ m+1, TangentAt y (0 : Flat j) ∧ IsRegularPoint.{0} j y ∧
        (asymptoticRatio M p = 0 →
          j < m+1 ∧ Nonempty (EuclideanDiagonal M.volume (m+1) j (r ∘ φ) f y)) := by
  obtain ⟨φ,Y,d,hY,b,hB,o,ν,f,hφ,hs,hc,H,hreg⟩ := measured_subsequence M hm (fun _ => p) r
  let _ : MetricSpace Y := d
  let _ : ProperSpace Y := hY
  let _ : MeasurableSpace Y := b
  let _ : BorelSpace Y := hB
  have hlarge : Tendsto (fun i => ((r ∘ φ) i).val) atTop atTop := hr.comp hφ.tendsto_atTop
  refine ⟨φ,Y,d,hY,b,hB,o,ν,f,hφ,hs,hc,H,?_,?_⟩
  · intro R hR ε hε t
    obtain ⟨i,hi,hi'⟩ := ((H.metric R hR ε hε).and
      (hlarge.eventually (eventually_gt_atTop t))).exists
    exact ⟨_,f i,((r ∘ φ) i).property,hi',hc i,hi⟩
  · filter_upwards [hreg] with y hy
    obtain ⟨j,hj,ht,hregular⟩ := hy
    exact ⟨j,hj,ht,hregular,fun hz => H.metric.euclidean_diagonal M hm hz hc hlarge hj ht⟩

end CheegerColding.BlowDown
