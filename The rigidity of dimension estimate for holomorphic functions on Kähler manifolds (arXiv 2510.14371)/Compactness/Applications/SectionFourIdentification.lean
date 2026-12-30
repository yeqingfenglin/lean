import Applications.SectionFourLimits
import KahlerRigidity.PaperIntersection

/-!
# A single space and a single identification in Lemmas 4.1 and 4.3

First recover the subspace of harmonic functions on the real model.
The same subspace is pulled back along one orthogonal identification
in the mixed range. Both convergence statements survive this change
of variables, with the same approximants and the same subsequence.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open PoincareMT Filter MeasureTheory Metric MvPolynomial
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding KahlerRigidity.CheegerColding.MixedLimit
open PaperMixed

variable {m n k d r : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "E" => Flat k
local notation "Poly" => MvPolynomial (Fin k) ℂ

private def onReal (k : ℕ) : MvPolynomial (Fin k) ℂ →ₗ[ℂ] (Flat k → ℂ) :=
  LinearMap.pi (fun z : Flat k => (realEval z).toLinearMap)

private theorem onReal_injective (k : ℕ) : Function.Injective (onReal k) := by
  rw [injective_iff_map_eq_zero]
  intro P h
  exact eq_zero_of_realEval fun z => congrFun h z

private theorem onReal_mem {S : E →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n)}
    {P : Poly} (hd : P.totalDegree ≤ d) (hc : LocalCR S P) :
    onReal k P ∈ harmonicSpace k d :=
  (mem_harmonicSpace _).mpr
    ⟨harmonic_of_compression S (analytic_realEval P).contDiff hc.global,P,hd,fun _ => rfl⟩

local notation "Y" => SplitSpace (k-n) (2*n-k)
local notation "Z" => EuclideanSpace ℂ (Fin (k-n))
local notation "R" => EuclideanSpace ℝ (Fin (2*n-k))

/-- Precomposition by the fixed real-linear isometry in Lemma 4.1. -/
def coordinatePullback {a b : ℕ} (T : SplitSpace a b ≃ₗᵢ[ℝ] E) :
    (E → ℂ) →ₐ[ℂ] (EuclideanSpace ℂ (Fin a) → EuclideanSpace ℝ (Fin b) → ℂ) where
  toFun u z x := u (T (WithLp.toLp 2 (z,x)))
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem coordinatePullback_injective {a b : ℕ} (T : SplitSpace a b ≃ₗᵢ[ℝ] E) :
    Function.Injective (coordinatePullback T) := by
  intro u v h
  funext x
  obtain ⟨w,rfl⟩ := T.surjective x
  exact congrFun (congrFun h w.fst) w.snd

private theorem pullback_mem {a b : ℕ} (T : SplitSpace a b ≃ₗᵢ[ℝ] E)
    {S : E →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n)}
    (hT : ∀ v, S (T (MixedLimit.axis a b (Complex.I • v))) =
      Complex.I • S (T (MixedLimit.axis a b v)))
    {P : Poly} (hd : P.totalDegree ≤ d) (h : LocalCR S P) :
    coordinatePullback T (onReal k P) ∈ mixedSpace a b d := by
  refine (mem_mixedSpace _).mpr
    ⟨⟨mixedPolynomial T P,(mixedPolynomial_degree T P).trans hd,?_⟩,h.harmonic T hT⟩
  exact fun z y => ((h.entire T hT).mixed_eval z y).symm

/-- Lemma 4.1 together with Lemma 4.3. In the mixed range the very same
real limit space, including its squares, has the indicated slice property. -/
theorem lemma_4_1_and_4_3
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (B : BlowDown X (0 : E)) (p : ℕ → X)
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ O n (p i) d)
    (hr : ∀ i, r ≤ Module.finrank ℂ (V i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : Submodule ℂ (E → ℂ),
      Module.finrank ℂ W = r ∧ W ≤ harmonicSpace k d ∧
      (∀ u ∈ W, u^2 ∈ harmonicSpace k (2*d) ∧
        ∃ f : ℕ → X → ℂ, (∀ i, f i ∈ V (φ i)) ∧
          (∀ i, (f i)^2 ∈ O n (p (φ i)) (2*d)) ∧
          B.ChartConvergence (IsometryEquiv.refl E) φ f u ∧
          B.ChartConvergence (IsometryEquiv.refl E) φ (fun i => (f i)^2) (u^2)) ∧
      (n+1 ≤ k → k < 2*n → ∃ T : Y ≃ₗᵢ[ℝ] E, ∀ u ∈ W,
        coordinatePullback T u ∈ mixedSpace (k-n) (2*n-k) d ∧
        (coordinatePullback T u)^2 ∈ mixedSpace (k-n) (2*n-k) (2*d) ∧
        ∀ y, Differentiable ℂ (fun z => coordinatePullback T u z y)) := by
  obtain ⟨φ,hφ,S,W,hr',hP⟩ := K.section_four_real_limits ha hdim hc hd hb B p V hV hr
  let e := W.equivMapOfInjective (onReal k) (onReal_injective k)
  refine ⟨φ,hφ,W.map (onReal k),e.finrank_eq.symm.trans hr',?_,?_,?_⟩
  · rintro _ ⟨P,hp,rfl⟩
    exact onReal_mem (hP P hp).1 (hP P hp).2.2.1
  · rintro _ ⟨P,hp,rfl⟩
    obtain ⟨_,hs,_,hl,_,_,f,hf,hf',he,he'⟩ := hP P hp
    have heq : (onReal k P)^2 = onReal k (P^2) := by
      funext z
      exact (map_pow (realEval z) P 2).symm
    rw [heq]
    exact ⟨onReal_mem hs hl,f,hf,hf',he,he'⟩
  intro hk hk'
  obtain ⟨T,hT⟩ := adapted_coordinates S hk hk'
  refine ⟨T,?_⟩
  rintro _ ⟨P,hp,rfl⟩
  obtain ⟨h₁,h₂,hl,hs,_⟩ := hP P hp
  refine ⟨pullback_mem T hT h₁ hl,?_,hl.entire T hT⟩
  have heq : (onReal k P)^2 = onReal k (P^2) := by
    funext z
    exact (map_pow (realEval z) P 2).symm
  rw [← map_pow,heq]
  exact pullback_mem T hT h₂ hs

end KahlerRigidity.Liu.ParallelComplexStructure
