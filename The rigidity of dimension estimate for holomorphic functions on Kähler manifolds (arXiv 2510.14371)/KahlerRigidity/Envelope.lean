import KahlerRigidity.EnvelopeParallel
import KahlerRigidity.EnvelopeScalar
import KahlerRigidity.EnvelopeUniform
import KahlerRigidity.LiuCoordinates

/-!
# Strictly plurisubharmonic envelopes of logarithmic growth

A polynomially bounded nonnegative function may vanish on a large set.
If its logarithm is smooth and strictly plurisubharmonic on its positive
locus, the supremum of its logarithm with a squared-distance penalty is
continuous, with the original logarithmic growth rate and locally uniform
strict plurisubharmonicity in the upper test sense.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Filter PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

open Envelope

private theorem upperPair_of_peak [ProperSpace X]
    {p : X} {k : ℕ} {C : ℝ} {u : X → ℝ}
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (hp : ∃ x, 0 < u x)
    (hg : ∀ x, u x ≤ C * (1 + dist p x)^k)
    {x y : X} (hy : 0 < u y) (he : kernel u x y = peak u x)
    {φ : X → ℝ} (hm : IsLocalMax (value u - φ) x) :
    UpperPair φ (fun z => Real.log (u z)) x y := by
  have h₁ : Tendsto Prod.fst (𝓝 (x,y)) (𝓝 x) := continuousAt_fst
  have h₂ : Tendsto Prod.snd (𝓝 (x,y)) (𝓝 y) := continuousAt_snd
  have hpos : ∀ᶠ z in 𝓝 y, 0 < u z := hu.continuousAt.eventually (lt_mem_nhds hy)
  have hxy : value u x = Real.log (u y) - (dist x y)^2 := by
    rw [value,← he,log_kernel x hy]
  filter_upwards [h₁.eventually hm,h₂.eventually hpos] with z hz hz'
  rw [← hxy]
  exact (sub_le_sub (value_lower hu hn hp hg z.1 hz') (le_refl (φ z.1))).trans hz

/-- On a complete Kähler manifold of nonnegative bisectional curvature,
the quadratic envelope removes the singularities of a strict potential
while preserving its logarithmic growth rate. -/
theorem exists_strict_envelope [ConnectedSpace X]
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) {p : X} {k : ℕ} {C : ℝ} {u : X → ℝ}
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (hp : ∃ x, 0 < u x)
    (hg : ∀ x, u x ≤ C * (1 + dist p x)^k)
    (hs : ∀ x, 0 < u x → ContMDiffAt Iᵣ R ∞ (fun y => Real.log (u y)) x)
    (ht : ∀ x, 0 < u x → ∀ v, v ≠ 0 → 0 < K.planeTrace (fun y => Real.log (u y)) x v) :
    ∃ (V : X → ℝ) (A : ℝ), Continuous V ∧
      (∀ x, V x ≤ A + (k:ℝ) * Real.log (1 + dist p x)) ∧ K.StrictViscosity V := by
  let : ProperSpace X := proper_of_complete hc hd
  refine ⟨value u,Real.log (|C|+1) + (k:ℝ)^2/2,value_continuous hu hn hp hg,
    value_upper hu hn hp hg,?_⟩
  intro x
  obtain ⟨S,hS,hne,hpos,hloc⟩ := localization hu hn hp hg x
  obtain ⟨ε,hε,hlow⟩ := K.compact_trace_lower (f := fun y => Real.log (u y)) hS
    (fun y hy => hs y (hpos y hy)) (fun y hy => ht y (hpos y hy))
  refine ⟨ε,hε,?_⟩
  filter_upwards [hloc] with z hz
  obtain ⟨_,_,y,hy,he⟩ := peak_on hu hS hne hz
  have hy' := hpos y hy
  have hf : SmoothGerm m (fun t => Real.log (u t)) y := by
    have hnear : ∀ᶠ t in 𝓝 y, 0 < u t := hu.continuousAt.eventually (lt_mem_nhds hy')
    exact hnear.mono hs
  intro φ hφ hm v
  have hpair := upperPair_of_peak hu hn hp hg hy' he hm
  obtain ⟨w,hw,htrace⟩ := K.planeTrace_upper hc hd hb hφ hf hpair v
  rw [← hw]
  exact (hlow y hy w).trans htrace

end KahlerRigidity.Liu.ParallelComplexStructure
