import Applications.SectionFour
import Applications.SectionFourLimitsSource

/-!
# Real polynomials and moving approximants in Section 4

The centers used in the growth bounds may vary independently of the
centers of the rescaled metrics. Each element of the limiting space
and its square use the same approximating functions. The limiting
real plane is chosen once for the entire space.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open PoincareMT Filter MeasureTheory Metric MvPolynomial
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding KahlerRigidity.CheegerColding.MixedLimit

variable {m n k d r : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "E" => Flat k
local notation "Poly" => MvPolynomial (Fin k) ℂ

/-- The real model of Lemmas 4.1 and 4.3 on a common subsequence. -/
theorem section_four_real_limits
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (B : BlowDown X (0 : E)) (p : ℕ → X)
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ O n (p i) d)
    (hr : ∀ i, r ≤ Module.finrank ℂ (V i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (S : E →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n))
      (W : Submodule ℂ Poly), Module.finrank ℂ W = r ∧
      ∀ P ∈ W, P.totalDegree ≤ d ∧ (P^2).totalDegree ≤ 2*d ∧
        LocalCR S P ∧ LocalCR S (P^2) ∧
        lap Finset.univ P = 0 ∧ lap Finset.univ (P^2) = 0 ∧
        ∃ f : ℕ → X → ℂ, (∀ i, f i ∈ V (φ i)) ∧
          (∀ i, (f i)^2 ∈ O n (p (φ i)) (2*d)) ∧
          B.ChartConvergence (IsometryEquiv.refl E) φ f (fun z => realEval z P) ∧
          B.ChartConvergence (IsometryEquiv.refl E) φ (fun i => (f i)^2)
            (fun z => realEval z (P^2)) := by
  have h₀ (i : ℕ) : V i ≤ O n (p 0) d := by
    rw [O,growthSpace_center_eq _ (p 0) (p i)]
    exact hV i
  obtain ⟨φ,hφ,W,hW,_,hP⟩ := K.varying_holomorphic_limit ha hdim hc hd hb B (p 0) V h₀ hr
  let _ : ProperSpace X := proper_of_complete hc hd
  have hm : 0 < m := by omega
  obtain ⟨ht,hg⟩ := K.estimates ha hm hc hd hb
  obtain ⟨S,hS⟩ := fixed_source_compression (K.ricciSource hc hd hb) K hm hdim B φ hφ hg ht
    (fun _ hf => K.smooth_and_linear ha hf)
  refine ⟨φ,hφ,S,W,hW,fun P hp => ?_⟩
  obtain ⟨hdeg,_,_,f,hf,hs,hl,hls⟩ := hP P hp
  have hfd (i) : f i ∈ O n (p 0) d := h₀ _ (hf i)
  have h₁ := hS P f (p 0) d hfd hl
  have h₂ := hS (P^2) (fun i => (f i)^2) (p 0) (2*d) hs hls
  refine ⟨hdeg,(totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hdeg),
    h₁,h₂,h₁.real_lap,h₂.real_lap,f,hf,?_,?_,?_⟩
  · intro i
    rw [O,growthSpace_center_eq _ (p (φ i)) (p 0)]
    exact hs i
  · exact B.chart_convergence hg ht hφ hfd (fun i => MDifferentiable.continuous (hfd i).1)
      (continuous_realEval P) hl
  · exact B.chart_convergence hg ht hφ hs (fun i => MDifferentiable.continuous (hs i).1)
      (continuous_realEval (P^2)) hls

end KahlerRigidity.Liu.ParallelComplexStructure
