import Applications.SectionFourLimitsReal

/-!
# Simultaneous mixed polynomial limits

One orthogonal coordinate system is fixed before passing from a
polynomial to its square. The same subsequence and the same source
functions give all four convergence statements.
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

local notation "Q" => MvPolynomial (Fin (k-n) ⊕ Fin (2*n-k)) ℂ
local notation "Y" => SplitSpace (k-n) (2*n-k)

/-- Lemmas 4.1 and 4.3 in the common complex and real coordinates. -/
theorem section_four_mixed_limits
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hk : n+1 ≤ k) (hk' : k < 2*n)
    (B : BlowDown X (0 : E)) (p : ℕ → X)
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ O n (p i) d)
    (hr : ∀ i, r ≤ Module.finrank ℂ (V i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (T : Y ≃ₗᵢ[ℝ] E) (W : Submodule ℂ Q),
      Module.finrank ℂ W = r ∧
      ∀ P ∈ W, P.totalDegree ≤ d ∧ (P^2).totalDegree ≤ 2*d ∧
        lap (realVariables (k-n) (2*n-k)) P = 0 ∧
        lap (realVariables (k-n) (2*n-k)) (P^2) = 0 ∧
        (∀ y, Differentiable ℂ (fun z => mixedEval z y P)) ∧
        (∀ y, Differentiable ℂ (fun z => mixedEval z y (P^2))) ∧
        (∀ z, InnerProductSpace.HarmonicOnNhd (fun y => mixedEval z y P) Set.univ) ∧
        (∀ z, InnerProductSpace.HarmonicOnNhd (fun y => mixedEval z y (P^2)) Set.univ) ∧
        ∃ f : ℕ → X → ℂ, (∀ i, f i ∈ V (φ i)) ∧
          (∀ i, (f i)^2 ∈ O n (p (φ i)) (2*d)) ∧
          B.ChartConvergence T.toIsometryEquiv φ f (fun w => mixedEval w.fst w.snd P) ∧
          B.ChartConvergence T.toIsometryEquiv φ (fun i => (f i)^2)
            (fun w => mixedEval w.fst w.snd (P^2)) := by
  obtain ⟨φ,hφ,S,W,hW,hP⟩ := K.section_four_real_limits ha hdim hc hd hb B p V hV hr
  obtain ⟨T,hT⟩ := adapted_coordinates S hk hk'
  have he (P : Poly) (hp : P ∈ W) : EntireSlices T P := (hP P hp).2.2.1.entire T hT
  refine ⟨φ,hφ,T,mixedImage T W,(finrank_mixedImage T W he).trans hW,fun P hp => ?_⟩
  obtain ⟨R,hR⟩ := hp
  change mixedPolynomial T R.val = P at hR
  subst P
  obtain ⟨hd₁,hd₂,h₁,h₂,_,_,f,hf,hs,hu,hv⟩ := hP _ R.property
  obtain ⟨hl,hl'⟩ := mixed_lap_square T hT _ h₁ h₂
  have h₃ := h₁.entire T hT
  have h₄ := h₂.entire T hT
  refine ⟨(mixedPolynomial_degree T _).trans hd₁,?_,hl,hl',?_,?_,?_,?_,f,hf,hs,?_,?_⟩
  · rw [← map_pow]
    exact (mixedPolynomial_degree T _).trans hd₂
  · intro y
    simp_rw [h₃.mixed_eval]
    exact h₃ y
  · intro y
    simp_rw [← map_pow (mixedPolynomial T),h₄.mixed_eval]
    exact h₄ y
  · intro z
    simp_rw [h₃.mixed_eval]
    exact h₁.harmonic T hT z
  · intro z
    simp_rw [← map_pow (mixedPolynomial T),h₄.mixed_eval]
    exact h₂.harmonic T hT z
  · exact hu.reindex B T.toIsometryEquiv (fun w => h₃.mixed_eval w.fst w.snd)
  · refine hv.reindex B T.toIsometryEquiv (fun w => ?_)
    rw [← map_pow (mixedPolynomial T)]
    exact h₄.mixed_eval w.fst w.snd

end KahlerRigidity.Liu.ParallelComplexStructure
