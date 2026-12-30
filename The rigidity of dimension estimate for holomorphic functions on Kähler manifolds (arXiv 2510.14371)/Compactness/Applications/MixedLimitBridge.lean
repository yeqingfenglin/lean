import Applications.MixedLimitRescale
import Applications.KahlerMetric
import KahlerRigidity.VaryingLimits
import KahlerRigidity.MixedLimitPolynomial

/-!
# Mixed coordinates in the limits of varying spaces of holomorphic functions
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open PoincareMT Filter MeasureTheory Metric MvPolynomial
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding KahlerRigidity.CheegerColding.MixedLimit

variable {m n k d r : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Poly" => MvPolynomial (Fin k) ℂ

omit [MeasurableSpace X] [BorelSpace X] in
/-- Orthogonal coordinates common to all polynomial limits along the
given rescaling subsequence. The choice works in every growth order. -/
theorem blowdown_mixed_coordinates (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hk : n+1 ≤ k) (hk' : k < 2*n)
    (B : BlowDown X (0 : Flat k)) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ T : SplitSpace (k-n) (2*n-k) ≃ₗᵢ[ℝ] Flat k,
      ∀ (P : Poly) (f : ℕ → X → ℂ) (p : X) (d : ℕ),
        (∀ i, f i ∈ O n p d) →
        TendstoLocallyUniformly (fun i z => f i (B.sample (φ i) z))
          (fun z => realEval z P) atTop → EntireSlices T P ∧ HarmonicSlices T P := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have hm : 0 < m := by omega
  obtain ⟨ht,hg⟩ := K.estimates ha hm hc hd hb
  exact fixed_source (K.ricciSource hc hd hb) K hm hdim hk hk' B φ hφ hg ht
    (fun _ hf => K.smooth_and_linear ha hf)

/-- The mixed-coordinate conclusion of the limit lemma, including
the original approximants in each moving source subspace. -/
theorem varying_mixed_limit (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hk : n+1 ≤ k) (hk' : k < 2*n)
    (B : BlowDown X (0 : Flat k)) (p : X)
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ O n p d)
    (hr : ∀ i, r ≤ Module.finrank ℂ (V i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (T : SplitSpace (k-n) (2*n-k) ≃ₗᵢ[ℝ] Flat k) (W : Submodule ℂ Poly),
      Module.finrank ℂ W = r ∧
      (∀ P ∈ W, ∀ Q ∈ W, BallMeanValue (fun z => realEval z (P * Q))) ∧
      ∀ P ∈ W, P.totalDegree ≤ d ∧ EntireSlices T P ∧ HarmonicSlices T P ∧
        BallMeanValue (fun z => realEval z P) ∧
        BallMeanValue (fun z => realEval z (P^2)) ∧
        ∃ f : ℕ → X → ℂ, (∀ i, f i ∈ V (φ i)) ∧ (∀ i, (f i)^2 ∈ O n p (2*d)) ∧
          TendstoLocallyUniformly (fun i z => f i (B.sample (φ i) z))
            (fun z => realEval z P) atTop ∧
          TendstoLocallyUniformly (fun i z => (f i (B.sample (φ i) z))^2)
            (fun z => realEval z (P^2)) atTop := by
  obtain ⟨φ,hφ,W,hW,hprod,hP⟩ :=
    K.varying_holomorphic_limit ha hdim hc hd hb B p V hV hr
  obtain ⟨T,hT⟩ := K.blowdown_mixed_coordinates ha hdim hc hd hb hk hk' B φ hφ
  refine ⟨φ,hφ,T,W,hW,hprod,fun P hp => ?_⟩
  obtain ⟨hd',hm,hs,f,hf,hf',ht,ht'⟩ := hP P hp
  obtain ⟨he,harm⟩ := hT P f p d (fun i => hV (φ i) (hf i)) ht
  exact ⟨hd',he,harm,hm,hs,f,hf,hf',ht,ht'⟩

/-- Lemma 4.1 in mixed polynomial coordinates, for rescalings of one
fixed source. The limiting space is a subspace of the polynomial algebra
in exactly `k-n` complex and `2*n-k` real variables. -/
theorem mixed_polynomial_limit (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hk : n+1 ≤ k) (hk' : k < 2*n)
    (B : BlowDown X (0 : Flat k)) (p : X)
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ O n p d)
    (hr : ∀ i, r ≤ Module.finrank ℂ (V i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (T : SplitSpace (k-n) (2*n-k) ≃ₗᵢ[ℝ] Flat k)
      (W : Submodule ℂ (MvPolynomial (Fin (k-n) ⊕ Fin (2*n-k)) ℂ)),
      Module.finrank ℂ W = r ∧
      ∀ Q ∈ W, Q.totalDegree ≤ d ∧
        (∀ y, Differentiable ℂ (fun z => mixedEval z y Q)) ∧
        (∀ z, InnerProductSpace.HarmonicOnNhd (fun y => mixedEval z y Q) Set.univ) ∧
        ∃ f : ℕ → X → ℂ, (∀ i, f i ∈ V (φ i)) ∧
          TendstoLocallyUniformly (fun i w => f i (B.sample (φ i) (T w)))
            (fun w => mixedEval w.fst w.snd Q) atTop := by
  obtain ⟨φ,hφ,T,W,hW,_,hP⟩ := K.varying_mixed_limit ha hdim hc hd hb hk hk' B p V hV hr
  have hE (P) (h : P ∈ W) := (hP P h).2.1
  refine ⟨φ,hφ,T,mixedImage T W,(finrank_mixedImage T W hE).trans hW,fun Q hQ => ?_⟩
  obtain ⟨P,hQ⟩ := hQ
  obtain ⟨hdeg,he,hh,_,_,f,hf,_,ht,_⟩ := hP _ P.property
  change mixedPolynomial T P.val = Q at hQ
  subst Q
  refine ⟨(mixedPolynomial_degree T _).trans hdeg,fun y => ?_,fun z => ?_,f,hf,?_⟩
  · simp_rw [he.mixed_eval]
    exact he y
  · simp_rw [he.mixed_eval]
    exact hh z
  · simp_rw [he.mixed_eval]
    exact ht.comp T T.continuous

end KahlerRigidity.Liu.ParallelComplexStructure
