import KahlerRigidity.FiniteFibersGeneral
import KahlerRigidity.FiniteFibersDegree

/-!
# Stationarity of regular sheets for arbitrary growth order on a surface

The flux estimate with logarithmic loss applies to lifts of every
compactly supported target test function on an open affine branch.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

open Set Filter MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {F : X → Fin n → ℂ}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 (m+1)) y
local notation "TX" => TangentSpace (𝓡 (m+1))
local notation "Iᵣ" => 𝓡 (m+1)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)

open UniformWeight

open KahlerRigidity.CheegerColding
local notation "I₂" => 𝓘(ℂ,Fin 2 → ℂ)

variable [ChartedSpace (Fin 2 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 2 → ℂ) 1 X]
  [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [ConnectedSpace X]
  {H : X → Fin 2 → ℂ}

theorem surface_distribution_general {p : X} {d : ℕ} (ha : K.AtlasCompatible 2) (hdim : m+1 = 2*2)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hr : ∀ z v, 0 ≤ D.ricci z v v)
    (hf : HolomorphicTuple K H) (hh : MDifferentiable I₂ I₂ H)
    (he : ∀ j, HasGrowth p d (fun x => H x j))
    (e : Fin (m+1) ≃ (Fin 2 ⊕ Fin 2)) {s : Set X} {A : Set (Fin 2 → ℂ)}
    (hs : IsOpen s) (hclosed : ∀ x ∉ s, H x ∈ A → ∀ᶠ y in 𝓝 x, y ∉ s)
    (hinj : InjOn H (s ∩ HolomorphicImage.regular H))
    {φ : (Fin 2 → ℂ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hct : HasCompactSupport φ) (ht : tsupport φ ⊆ A) (i : Fin 2 ⊕ Fin 2) :
    (∫ z in H '' (s ∩ HolomorphicImage.regular H),
      fderiv ℝ φ z (axis i) ∂baseMeasure e) = 0 := by
  obtain ⟨j,hij⟩ : ∃ j, Sum.elim id id i ≠ j := by
    by_cases h : Sum.elim id id i = 0
    · exact ⟨1,by rw [h]; decide⟩
    · exact ⟨0,h⟩
  let W := pairCofactor D H i j
  let u := s.indicator (φ ∘ H)
  obtain ⟨hu,hdu⟩ := test_lift K hf hs hclosed hφ ht
  have HJ (x : X) : Real.sqrt (jacSq D H x) = surfaceJac K H x := by
    rw [← surfaceJac_eq K hf,Real.sqrt_sq (surfaceJac_nonneg K H x)]
  let φ' := fun z => fderiv ℝ φ z (axis i)
  have hφ' : Continuous φ' := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI := hφ'.integrable_of_hasCompactSupport (μ := baseMeasure e) (hct.fderiv_apply ℝ _)
  obtain ⟨hi,heq⟩ := branch_integral K ha hdim hf hh e hs.measurableSet hinj hφ' hI.integrableOn
  have hder : (fun x => mvfderiv Iᵣ u x (W x)) =
      s.indicator (fun x => Real.sqrt (jacSq D H x) * φ' (H x)) := by
    funext x
    rw [hdu]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx,indicator_of_mem hx,column_axis K hf i j hij,map_smul,HJ]
      rfl
    · rw [indicator_of_notMem hx,indicator_of_notMem hx]
      rfl
  rw [← heq,← integral_indicator hs.measurableSet,← hder]
  let t := s ∩ H ⁻¹' tsupport φ
  have hts : MeasurableSet t := hs.measurableSet.inter
    ((isClosed_tsupport φ).measurableSet.preimage hh.continuous.measurable)
  have hsupp : Function.support u ⊆ t := by
    intro x hx
    have hx' : x ∈ s := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    refine ⟨hx',subset_tsupport φ ?_⟩
    exact fun h => hx ((indicator_of_mem hx' _).trans h)
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport φ) from hct).exists_bound_of_continuousOn
    (f := fun z => φ z * (1 + ‖z j‖^2))
    (hφ.continuous.mul (continuous_const.add ((continuous_apply j).norm.pow 2))).continuousOn
  refine arbitrary_growth_stokes K hdim hc hd hr hf he i j hij hts ?_ hu hsupp
    (M := |M|) ?_ ?_
  · have hj := integrable_branch K ha hdim hf hh hts
      (hinj.mono (by exact fun _ hx => ⟨hx.1.1,hx.2⟩)) hct (fun _ hx => hx.2)
    simp_rw [HJ] at hj
    exact hj
  · intro x
    by_cases hx : u x ≠ 0
    · have hx' := hsupp hx
      change |s.indicator (φ ∘ H) x * projectiveDenom H j x| ≤ _
      rw [indicator_of_mem hx'.1,Function.comp_apply,projectiveDenom_eq,← Real.norm_eq_abs]
      exact (hM _ hx'.2).trans (le_abs_self _)
    · rw [not_ne_iff.mp hx,zero_mul,abs_zero]
      exact abs_nonneg _
  · rw [hder]
    exact hi.integrable_indicator hs.measurableSet


end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
