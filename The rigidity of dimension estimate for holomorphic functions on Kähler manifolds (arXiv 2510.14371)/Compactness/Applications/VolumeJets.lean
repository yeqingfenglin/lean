import Applications.ConeProper
import Applications.ConeSolve
import KahlerRigidity.JetControl
import KahlerRigidity.ProperWeight

/-!
# Interpolation and properness under maximal volume growth

The local cone potentials give a global strictly plurisubharmonic
function with uncontrolled growth. A proper family gives a logarithmic
exhaustion. Combining them produces the weight used for interpolation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [μ₀ : MeasurableSpace X] [b₀ : BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

open _root_.CheegerColding.ConePotential

open _root_.CheegerColding.ConePotential.AtInfinity

theorem proper_coordinates_of_volume
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n) (p : X) :
    ∃ (e k : ℕ) (F : X → Fin k → ℂ), (∀ j, (fun x => F x j) ∈ O n p e) ∧
      IsProperMap F ∧ ∃ C R : ℝ, 0 ≤ C ∧ ∀ x, dist p x ≤ max R (C * ‖F x‖) :=
  proper_holomorphic_of_solve K ha (by omega) hdim hc hd hb hvol
    (ball_solve K ha hdim hc hd hb) (global_solve K ha hdim hc hd hb) p

theorem jet_control_of_volume {k : ℕ}
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    {F : X → Fin k → ℂ} (hF : ∀ j, (fun x => F x j) ∈ O n p d) (hpr : IsProperMap F) :
    K.JetControl n p := by
  obtain ⟨_,w,hw⟩ := (log_weight_exists K (by omega) hdim hc hd hb hvol p
    (by norm_num : (1:ℝ) < 2)).exists
  obtain ⟨Φ,A,hΦ,hg,ht⟩ := K.strict_weight_of_proper ha hF hpr hw.smooth hw.strict
  obtain ⟨a,_,ha',_,hl,_⟩ := cone_volume_bounds K hdim hc hd hb hvol
  refine ⟨noncompact_of_volume hdim hvol,?_,Φ,A,_,hΦ,hg,ht⟩
  intro μ b
  have he : μ = μ₀ := b.measurable_eq.trans b₀.measurable_eq.symm
  subst μ
  exact ⟨a,ha',hl⟩

end KahlerRigidity.Liu.ParallelComplexStructure
