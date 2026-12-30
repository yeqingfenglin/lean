import KahlerRigidity.DomainDefining
import KahlerRigidity.DomainInterior
import KahlerRigidity.DomainGlobalCost
import KahlerRigidity.WeightedSmooth

/-!
# Local and global weighted holomorphic approximation

A single additive error in the approximately quadratic potential suffices
to insert the smaller ball in a strictly pseudoconvex domain. The L²
constant is independent of the radius and the center.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding UniformWeight

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)


local notation "IC" => 𝓘(ℝ, ℂ)
local notation "JC" => 𝓘(ℂ, ℂ)
local notation "R" => 𝓘(ℝ, ℝ)


variable [ProperSpace X] {η φ c d : X → ℝ} {r : ℝ}

theorem ball_weighted_estimate
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n) (hb : K.NonnegativeBisectional)
    (hr : 0 < r) {u : X → ℝ} (hu : ContMDiff Iᵣ R ∞ u)
    (hv : ∀ x ∈ ball p r, |u x - dist p x ^ 2 / 2| ≤ (1/1000)*r^2)
    (hl : ∀ x ∈ ball p r, ∀ v, g.inner x v v ≤ K.planeTrace u x v)
    (hc : ContMDiff Iᵣ R ∞ c) (hd : ContMDiff Iᵣ R ∞ d)
    (hφ : ContMDiff Iᵣ R ∞ φ)
    (hpsh : ∀ x ∈ ball p r, ∀ v, 0 ≤ K.planeTrace φ x v) :
    ∃ f : X → ℂ, MDifferentiableOn Iₙ JC f (ball p (3*r/5)) ∧
      IntegrableOn (fun x => ‖f x - ((c x : ℂ) + Complex.I * d x)‖^2 * Real.exp (-φ x))
        (ball p (3*r/5)) g.volumeMeasure ∧
      (∫ x in ball p (3*r/5), ‖f x - ((c x : ℂ) + Complex.I * d x)‖^2 *
        Real.exp (-φ x) ∂g.volumeMeasure) ≤ (20^4 * 2) * r^2 *
        ∫ x in ball p r, g.inner x (dbar K c d x) (dbar K c d x) *
          Real.exp (-φ x) ∂g.volumeMeasure := by
  obtain ⟨η,hη,hsub,h⟩ := K.ball_defining_function hr hu hv hl
  let Ω := {x | 0 < η x}
  have hs : Ω ⊆ ball p r := fun x hx => (h x hx).1
  have hcp : IsCompact (closure Ω) :=
    (isCompact_closedBall p r).of_isClosed_subset isClosed_closure
      ((closure_mono hs).trans closure_ball_subset_closedBall)
  obtain ⟨f,hf,hi,he⟩ := K.local_weighted_estimate ha hdim hb hr hφ hη hc hd rfl hcp
    (fun x hx => (h x hx).2.1) (fun x hx => hpsh x (hs hx))
    (fun x hx => (h x hx).2.2) isOpen_ball (fun x hx => hsub x (closure_ball_subset_closedBall hx))
  refine ⟨f,hf,hi,he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have hV := dbar_smooth K hc hd
  have hreg : ContMDiff Iᵣ R ∞ (fun x => g.inner x (dbar K c d x) (dbar K c d x)) := fun x =>
    (inner_reg g (Eventually.of_forall hV) (Eventually.of_forall hV) (x := x)).self_of_nhds
  exact setIntegral_mono_set
    ((hreg.continuous.mul hφ.continuous.neg.rexp).continuousOn.integrableOn_compact
      (isCompact_closedBall p r) |>.mono_set ball_subset_closedBall)
    (Eventually.of_forall fun x => mul_nonneg (inner_nonneg g _ _) (Real.exp_pos _).le)
    (Eventually.of_forall hs)

theorem global_weighted_estimate
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n) (hc : MetricComplete g)
    (hb : K.NonnegativeBisectional) (hr : 0 < r)
    (hd : ContMDiff Iᵣ R ∞ c) (cc : HasCompactSupport c)
    (hφ : ContMDiff Iᵣ R ∞ φ) (ht : ∀ x v, v ≠ 0 → 0 < K.planeTrace φ x v)
    (hl : ∀ x, D.gradient c x ≠ 0 → ∀ v, (1/r^2)*g.inner x v v ≤ K.planeTrace φ x v) :
    ∃ f : X → ℂ, MDifferentiable Iₙ JC f ∧
      WeightedBound g.volumeMeasure (f - fun x => (c x : ℂ)) φ (2*r^2 * ∫ x,
        g.inner x (D.gradient c x) (D.gradient c x) * Real.exp (-φ x) ∂g.volumeMeasure) := by
  obtain ⟨F,hF,he⟩ := weak_global_cost K hr hd cc hφ ht hl (K.ricci_nonneg hb)
  obtain ⟨f,hEq,hs,hlin⟩ := smooth_representative K (Nat.succ_pos _) hc hφ hF
  refine ⟨f,K.holomorphic_of_smooth_and_linear ha hdim hs hlin,he.congr ?_⟩
  filter_upwards [hEq] with x hx
  simp only [Pi.sub_apply,hx]

end KahlerRigidity.Liu.ParallelComplexStructure
