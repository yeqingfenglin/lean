import KahlerRigidity.WeightedCompact
import KahlerRigidity.WeightedComplex
import KahlerRigidity.WeightedHolomorphic

/-!
# Weighted holomorphic approximation of a compact complex datum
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

theorem complex_weighted_approximation
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    {W F : X → ℝ} (hW : ContMDiff Iᵣ R ∞ W)
    (hp : ∀ x v, v ≠ 0 → 0 < K.planeTrace W x v) (hF : Continuous F)
    {ψ : X → ℂ} (hψ : ContMDiff Iᵣ IC ∞ ψ) (cψ : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ φ : X → ℝ, ContMDiff Iᵣ R ∞ φ →
      (∀ x v, K.planeTrace W x v ≤ K.planeTrace φ x v) →
      (∀ x ∈ tsupport (dbar K (fun y => (ψ y).re) (fun y => (ψ y).im)), F x ≤ φ x) →
      ∃ H ∈ holomorphicAlgebra n, WeightedBound g.volumeMeasure (H - ψ) φ M := by
  let _ := proper_of_complete hc hd
  obtain ⟨hu,hv⟩ := smooth_parts hψ
  have cu : HasCompactSupport (fun x => (ψ x).re) :=
    HasCompactSupport.of_support_subset_isCompact cψ.isCompact fun x hx =>
      subset_tsupport ψ fun h => hx (by simp [h])
  have cv : HasCompactSupport (fun x => (ψ x).im) :=
    HasCompactSupport.of_support_subset_isCompact cψ.isCompact fun x hx =>
      subset_tsupport ψ fun h => hx (by simp [h])
  obtain ⟨M,hM,he⟩ := uniform_complex_bound K hW hp hF hu hv cu cv
  refine ⟨g.volumeMeasure.real
    (tsupport (dbar K (fun y => (ψ y).re) (fun y => (ψ y).im))) * M,
    mul_nonneg measureReal_nonneg hM, fun φ hφ ht hl => ?_⟩
  obtain ⟨f,hf,hb'⟩ := weak_weighted_complex K hφ hu hv cu cv
    (K.ricci_nonneg hb) hM (he φ ht hl)
  obtain ⟨H,heq,hs,hlin⟩ := smooth_representative K (Nat.succ_pos _) hc hφ hf
  refine ⟨H,K.holomorphic_of_smooth_and_linear ha hdim hs hlin,hb'.congr ?_⟩
  filter_upwards [heq] with x hx
  simp only [Pi.sub_apply,hx]
  rw [mul_comm Complex.I,Complex.re_add_im]

end KahlerRigidity.Liu.ParallelComplexStructure
