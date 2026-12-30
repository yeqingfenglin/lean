/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Elliptic/Dirichlet/InteriorRegularity.lean.
-/
import KahlerRigidity.WeightedCoordinates
import PoincareLib.Geometry.Riemannian.Elliptic.Dirichlet.InteriorRegularity

/-!
# Interior elliptic regularity after localization

Apply Euclidean divergence-form regularity with zero right hand side.
The energy element is defined on an auxiliary domain, while the weak
equation is needed only on the open set where it represents the data.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open PoincareMT PoincareMT.LeviCivitaData.Dirichlet
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

theorem interior_harmonic_representative [PreconnectedSpace X]
    (hm : 0 < m) {W : Set X} (hW : IsOpen W) (hWΩ : W ⊆ Ω)
    (u : H1Zero D Ω) {f : X → ℝ} (hf : WeakHarmonicOn D W f)
    (hw : (toL2 D Ω u : X → ℝ) =ᵐ[g.volumeMeasure.restrict W] f) :
    ∃ U : X → ℝ, ContMDiffOn Iᵣ R ∞ U W ∧
      U =ᵐ[g.volumeMeasure.restrict W] f := by
  have hrepresentative : ∃ U : X → ℝ,
      ContMDiffOn Iᵣ R ∞ U W ∧
      U =ᵐ[g.volumeMeasure.restrict W] (toL2 D Ω u : X → ℝ) := by
    apply exists_smooth_representative_of_local hW (toL2 D Ω u)
    intro x hx
    obtain ⟨e, he, hei, K, hK, hKs, O, hO, hOK, hxO, hOW, -⟩ :=
      exists_precompact_coordinate_neighborhood (n := m) hW hx
    have hOs := hOK.trans hKs
    let p (i : Fin m) := localCoordinateDerivative (D := D) (Ω := Ω)
      e he hei hK hKs hOK (EuclideanSpace.single i 1) u
    have huL2 : MemLp (fun y => toL2 D Ω u (e y)) 2 (volume.restrict O) :=
      (g.memLp_pullback_on_compact e he hei (toL2 D Ω u) hK hKs).mono_measure
        (Measure.restrict_mono hOK le_rfl)
    have hpL2 (i : Fin m) : MemLp (p i) 2 (volume.restrict O) := Lp.memLp (p i)
    have hweak (i : Fin m) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
        (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ O) :
        (∫ y in O, toL2 D Ω u (e y) * fderiv ℝ φ y (EuclideanSpace.single i 1)) =
          -(∫ y in O, p i y * φ y) :=
      localCoordinateDerivative_weak e he hei hK hKs hOK hO u i hφ hc hs
    have hdiv (φ : EuclideanSpace ℝ (Fin m) → ℝ)
        (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ O) :
        (∫ y in O, ∑ i, ∑ j, divergenceCoefficients g e y i j * p j y *
          fderiv ℝ φ y (EuclideanSpace.single i 1)) =
          0 :=
      localized_divergence e he hei hK hKs hOK hOW hWΩ u hf hw hφ hc hs
    obtain ⟨V, hVs, hVae⟩ : ∃ V : EuclideanSpace ℝ (Fin m) → ℝ,
        ContDiffOn ℝ ∞ V O ∧
          V =ᵐ[volume.restrict O] (fun y => toL2 D Ω u (e y)) := by
      apply Poincare.Analysis.Elliptic.exists_smooth_representative hm hO
        (divergenceCoefficients g e) (fun _ => 0)
        (fun y => toL2 D Ω u (e y)) (fun i y => p i y)
      · intro i j
        exact (contDiffOn_divergenceCoefficients e he hei i j).mono hOs
      · intro y hy
        apply Matrix.PosDef.of_dotProduct_mulVec_pos
        · ext i j
          change divergenceCoefficients g e y j i = divergenceCoefficients g e y i j
          exact divergenceCoefficients_symm e he hei (hOs hy) j i
        · intro v hv
          have hv' : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m)) ≠ 0 := by
            intro hz
            apply hv
            exact congrArg WithLp.ofLp hz
          have hpos := divergenceCoefficients_pos (g := g) e he hei (hOs hy)
            (WithLp.toLp 2 v) hv'
          simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
            Finset.mul_sum, PiLp.toLp_apply, mul_left_comm, mul_comm, mul_assoc] using hpos
      · exact contDiffOn_const
      · intro K _ hKO
        exact huL2.mono_measure (Measure.restrict_mono hKO le_rfl)
      · intro i K _ hKO
        exact (hpL2 i).mono_measure (Measure.restrict_mono hKO le_rfl)
      · exact hweak
      · intro φ hφ hc hs
        simpa only [zero_mul,integral_zero] using hdiv φ hφ hc hs
    obtain ⟨F, hFs, hFae⟩ := g.exists_smooth_representative_on_coordinate_image
      e he hei hO hOs (toL2 D Ω u) hVs hVae
    exact ⟨e '' O, e.isOpen_image_of_subset_source hO hOs, hxO, hOW, F, hFs, hFae⟩
  obtain ⟨U,hUs,hU⟩ := hrepresentative
  exact ⟨U,hUs,hU.trans hw⟩

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
