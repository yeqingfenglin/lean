import KahlerRigidity.FiniteFibersRealArea
import KahlerRigidity.CheegerColding.RayCoordinates
import KahlerRigidity.FiniteFibersModel

/-!
# Area of a single regular branch

The real Jacobian vanishes away from the holomorphic regular locus,
even when invertibility of the real chart differentials is unknown.
For the image of an injective branch one can therefore integrate on
the whole inverse image of a target test set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

open Set Filter MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {F : X → Fin n → ℂ}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "TX" => TangentSpace (𝓡 m)
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)

open UniformWeight

open scoped ENNReal
open KahlerRigidity.CheegerColding
open private regular_of_real from KahlerRigidity.CheegerColding.RayCoordinates
local notation "Iₙ" => 𝓘(ℂ,E)

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

theorem jacSq_zero_of_not_regular (ha : K.AtlasCompatible n)
    (hdim : m = 2*n) (hf : HolomorphicTuple K F) (hh : MDifferentiable Iₙ Iₙ F)
    {x : X} (hx : x ∉ HolomorphicImage.regular F) : jacSq D F x = 0 := by
  by_contra hn
  have h := (jacSq_pos_iff_rank K hf hdim x).mp ((jacSq_nonneg D F x).lt_of_ne' hn)
  apply hx
  apply regular_of_real ha hh x
  let T := (mvfderiv Iᵣ F x).toLinearMap
  have hI : Function.Injective T := by
    apply (LinearMap.ker_eq_bot).mp
    exact LinearMap.ker_eq_bot'.mpr fun v hv =>
      Classical.byContradiction fun he => h v he (by rw [column_eq K hf]; exact hv)
  have he : Module.finrank ℝ (TX x) = Module.finrank ℝ E := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = _
    rw [finrank_euclideanSpace,Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,hdim,mul_comm]
  let _ : FiniteDimensional ℝ (TX x) := inferInstanceAs
    (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin m)))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hI

variable [MeasurableSpace X] [BorelSpace X] [PolishSpace X]

theorem regular_area (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (hf : HolomorphicTuple K F) (hh : MDifferentiable Iₙ Iₙ F)
    (e : Fin m ≃ Idx) {s : Set X} (hs : MeasurableSet s)
    (hinj : InjOn F (s ∩ HolomorphicImage.regular F)) :
    (∫⁻ y in s, ENNReal.ofReal (Real.sqrt (jacSq D F y)) ∂g.volumeMeasure) =
      volume ((realCoords e ∘ F) '' (s ∩ HolomorphicImage.regular F)) := by
  have hr := (HolomorphicImage.regular_open hh).measurableSet
  rw [← real_area K hf e (hs.inter hr) hinj,inter_comm,
    ← Measure.restrict_restrict hr,← lintegral_indicator hr]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ HolomorphicImage.regular F
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy,jacSq_zero_of_not_regular K ha hdim hf hh hy]
    simp

theorem integrable_branch (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (hf : HolomorphicTuple K F) (hh : MDifferentiable Iₙ Iₙ F)
    {s : Set X} (hs : MeasurableSet s) (hinj : InjOn F (s ∩ HolomorphicImage.regular F))
    {A : Set E} (hA : IsCompact A) (hsub : MapsTo F s A) :
    IntegrableOn (fun y => Real.sqrt (jacSq D F y)) s g.volumeMeasure := by
  let e : Fin m ≃ Idx := Fintype.equivOfCardEq (by simp [hdim,two_mul])
  have hmeas := (jacSq_smooth K hf).continuous.sqrt.aestronglyMeasurable
    (μ := g.volumeMeasure.restrict s)
  refine ⟨hmeas,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ =>
    Real.sqrt_nonneg _)).mpr ?_⟩
  rw [regular_area K ha hdim hf hh e hs hinj]
  exact (measure_mono (show (realCoords e ∘ F) '' (s ∩ HolomorphicImage.regular F) ⊆
    realCoords e '' A from image_subset_iff.mpr fun _ hy =>
      mem_image_of_mem _ (hsub hy.1))).trans_lt (hA.image (realCoords e).continuous).measure_lt_top

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
