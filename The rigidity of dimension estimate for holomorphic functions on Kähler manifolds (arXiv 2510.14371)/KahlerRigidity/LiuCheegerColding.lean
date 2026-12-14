import KahlerRigidity.LiuApplications
import KahlerRigidity.CheegerColding

/-!
# Supplying both analytic estimates to the moving-center rigidity argument

This optional module belongs in a checkout containing the CheegerColding
library. It uses that library's actual polynomial limit and volume theorems.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter MeasureTheory Metric MvPolynomial
open scoped Manifold ContDiff Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n d k : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/-- The polynomial family under the remaining mean stability hypothesis. -/
theorem limit_polynomials (ha : K.AtlasCompatible n) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (B : BlowDown X (0 : Flat k))
    (hs : B.MeanStable (holomorphicAlgebra n) p (2*d)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (f : Fin (Module.finrank ℂ (O n p d)) → ℕ → X → ℂ)
        (P : Fin (Module.finrank ℂ (O n p d)) → MvPolynomial (Fin k) ℂ),
        LinearIndependent ℂ P ∧ (∀ j i, f j i ∈ O n p d) ∧
        (∀ j, (P j).totalDegree ≤ d) ∧
        (∀ j, TendstoLocallyUniformly (fun i z => f j i (B.sample (φ i) z))
          (fun z => realEval z (P j)) atTop) ∧
        (∀ j, BallMeanValue (fun z => realEval z (P j))) ∧
        (∀ j l, BallMeanValue (fun z => realEval z (P j * P l))) ∧
        (∀ j l, ∑ i, pderiv i (P j) * pderiv i (P l) = 0) := by
  let : ProperSpace X := proper_of_complete hc hd
  obtain ⟨ht,hg⟩ := K.estimates ha hm hc hd hb
  exact holomorphic_limit_polynomials B hg ht hs

/-- The volume argument with the three-circle and gradient inputs discharged. -/
theorem volume_growth_of_limits [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (hmodel : HasRegularPointAtInfinity p ∨
      (CheegerColding.HasSegments X ∧ SplitsResidualLines p))
    (hfull : EuclideanVolumeLower μ n (0 : Flat (2*n)))
    (hw : ∀ l < 2*n, ∀ B : BlowDown X (0 : Flat l), Collapsing B μ n →
      B.WeakVolume μ B.coordinates)
    (ht : ∀ l, ∀ hl : l < 2*n, ∀ B : BlowDown X (0 : Flat l), ∀ hB : Collapsing B μ n,
      (B.measuredData hf (hw l hl B hB)).LaplaceTests (holomorphicAlgebra n) ∨
      B.MeanDefect μ (holomorphicAlgebra n) p (2*d))
    (hdim : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth μ n := by
  let : ProperSpace X := proper_of_complete hc hd
  obtain ⟨h,hg⟩ := K.estimates ha hm hc hd hb
  exact volume_growth_of_cheeger_colding bg hf hpos hmodel hfull hg h hw ht hdim

end KahlerRigidity.Liu.ParallelComplexStructure
