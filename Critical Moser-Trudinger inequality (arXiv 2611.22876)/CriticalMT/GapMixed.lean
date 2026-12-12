import KEBall.BedfordTaylorTopMeasure

/-!
# Local comparison of the first mixed Bedford–Taylor factor

The cutoff computation follows `KEBall.BedfordTaylorCompactDifference`
in KE-ball-symmetry-lean (Apache 2.0).
Here the tail is fixed, and we also allow a PSH summand in the first
factor. This gives the one-sided comparison on each open layer of a maximum.
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

namespace CriticalMT

open KEBall.BedfordTaylor PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn coordinateVector)

variable {n k : ℕ} {Ω : Opens (ComplexModel n)}
  {u p q : ComplexModel n → ℝ} {w : Fin k → ComplexModel n → ℝ}

private theorem weight_add_on_test
    (hu : IsLocallyBoundedPshOn Ω u) (hp : IsLocallyBoundedPshOn Ω p)
    (hq : IsLocallyBoundedPshOn Ω q)
    {T : CoordinateDistributions Ω k k} (hT : IsPositiveMatrixDistribution T)
    (I J : CoordinateTuple n k) (ψ : 𝓓(Ω, ℝ))
    (hψ : ∀ x ∈ Ω, ψ x * p x = ψ x * u x + ψ x * q x) :
    weightPositiveMatrixDistribution hp hT I J ψ =
      weightPositiveMatrixDistribution hu hT I J ψ +
      weightPositiveMatrixDistribution hq hT I J ψ := by
  have h (a : CoordinateTuple n k → ℂ) :
      (∫ x : Ω, ψ x * p x ∂quadraticMeasure hT a) =
        (∫ x : Ω, ψ x * u x ∂quadraticMeasure hT a) +
        (∫ x : Ω, ψ x * q x ∂quadraticMeasure hT a) := by
    let μ := quadraticMeasure hT a
    let : μ.Regular := quadraticMeasure_regular hT a
    rw [← integral_add (integrable_test_mul_psh hu μ ψ) (integrable_test_mul_psh hq μ ψ)]
    exact integral_congr_ae (Eventually.of_forall fun x => hψ x x.property)
  simp only [weightPositiveMatrixDistribution_entry_apply, h, Complex.ofReal_sub,
    Complex.ofReal_add]
  ring

private theorem step_add_on_cutoff
    (hu : IsLocallyBoundedPshOn Ω u) (hp : IsLocallyBoundedPshOn Ω p)
    (hq : IsLocallyBoundedPshOn Ω q)
    {T : CoordinateDistributions Ω k k} (hT : IsPositiveMatrixDistribution T)
    {K : Set (ComplexModel n)} (he : ∀ x ∈ (Ω : Set (ComplexModel n)) \ K, p x = u x + q x)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x ∈ K, (χ : ComplexModel n → ℝ) =ᶠ[𝓝 x] 1)
    (I J : CoordinateTuple n (k + 1)) :
    mixedProductStep hp hT I J χ =
      mixedProductStep hu hT I J χ + mixedProductStep hq hT I J χ := by
  let S := weightPositiveMatrixDistribution hp hT
  let R := weightPositiveMatrixDistribution hu hT
  let A := weightPositiveMatrixDistribution hq hT
  have hpair (P Q : CoordinateTuple n k) (a b : ComplexModel n) :
      S P Q (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ a
        (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ b χ)) =
      (R P Q + A P Q) (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ a
        (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ b χ)) := by
    apply weight_add_on_test hu hp hq hT
    intro x hx
    by_cases hxK : x ∈ K
    · rw [testFunction_lineDerivCLM_lineDerivCLM_apply, realHessian_eq_fderiv,
        (hχ x hxK).fderiv.fderiv_eq]
      simp
    · rw [he x ⟨hx, hxK⟩, mul_add]
  let eval : 𝓓'(Ω, ℂ) →+ ℂ :=
    { toFun := fun D => D χ, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change eval (coordinateRowDerivative (coordinateColumnDerivative S) I J) =
    eval (coordinateRowDerivative (coordinateColumnDerivative R) I J) +
    eval (coordinateRowDerivative (coordinateColumnDerivative A) I J)
  simp only [coordinateRowDerivative, coordinateColumnDerivative, Matrix.of_apply,
    alternatingDerivative, map_sum, map_zsmul, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let a := coordinateVector (I i)
  let b := coordinateVector (J j)
  let F := (wirtingerDerivative (U := Ω) a (Complex.I • a)).comp
    (wirtingerDerivative b (-(Complex.I • b)))
  have hF : F (S (i.removeNth I) (j.removeNth J)) χ =
      F (R (i.removeNth I) (j.removeNth J) + A (i.removeNth I) (j.removeNth J)) χ := by
    simp only [F, ContinuousLinearMap.comp_apply, wirtingerDerivative, directionalDerivative,
      Distribution.lineDerivCLM_apply, smul_apply, sub_apply, hpair]
  rw [map_add, add_apply] at hF
  rw [← smul_add, ← smul_add]
  exact congrArg (fun t : ℂ => (-1 : ℤ) ^ (i : ℕ) • ((-1 : ℤ) ^ (j : ℕ) • t)) hF

/-- Adding a PSH summand off a set on which the test is flat increases the
tested diagonal measure. -/
theorem mixed_first_le_on_cutoff
    (hu : IsLocallyBoundedPshOn Ω u) (hp : IsLocallyBoundedPshOn Ω p)
    (hq : IsLocallyBoundedPshOn Ω q) (hw : ∀ i, IsLocallyBoundedPshOn Ω (w i))
    {K : Set (ComplexModel n)} (he : ∀ x ∈ (Ω : Set (ComplexModel n)) \ K, p x = u x + q x)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x ∈ K, (χ : ComplexModel n → ℝ) =ᶠ[𝓝 x] 1)
    (hχn : ∀ x ∈ Ω, 0 ≤ χ x) (I : CoordinateTuple n (k + 1)) :
    (∫ x : Ω, χ x ∂diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons hu hw)) I) ≤
      ∫ x : Ω, χ x ∂diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons hp hw)) I := by
  have hn : 0 ≤ ∫ x : Ω, χ x ∂diagonalMeasure
      (mixedProduct_positive (locallyBoundedPsh_cons hq hw)) I :=
    integral_nonneg fun x => hχn x x.property
  rw [integral_diagonalMeasure] at hn
  rw [integral_diagonalMeasure, integral_diagonalMeasure]
  have h := step_add_on_cutoff hu hp hq (mixedProduct_positive hw) he χ hχ I I
  change (mixedProductStep hu (mixedProduct_positive hw) I I χ).re ≤
    (mixedProductStep hp (mixedProduct_positive hw) I I χ).re
  rw [h, Complex.add_re]
  exact le_add_of_nonneg_right hn

private theorem mixed_first_comap {V : Opens (ComplexModel n)} (hV : V ≤ Ω)
    (hu : IsLocallyBoundedPshOn Ω u) (hw : ∀ i, IsLocallyBoundedPshOn Ω (w i))
    (I : CoordinateTuple n (k + 1)) :
    diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons
      (IsLocallyBoundedPshOn.mono hu hV) (fun i => IsLocallyBoundedPshOn.mono (hw i) hV))) I =
      (diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons hu hw)) I).comap
        (Set.inclusion hV) := by
  let hv := locallyBoundedPsh_cons hu hw
  simp only [diagonalMeasure_eq_quadraticMeasure]
  rw [quadraticMeasure_congr _ (restrictCoordinateMatrix_isPositive hV (mixedProduct_positive hv))
    (mixedProduct_restrict hV hv) _, quadraticMeasure_restrict hV]

/-- Local comparison on an open part of the domain. -/
theorem mixed_first_le_on_open
    (hu : IsLocallyBoundedPshOn Ω u) (hp : IsLocallyBoundedPshOn Ω p)
    (hq : IsLocallyBoundedPshOn Ω q) (hw : ∀ i, IsLocallyBoundedPshOn Ω (w i))
    {S : Set Ω} (hS : IsOpen S) (he : ∀ x ∈ S, p x = u x + q x)
    (I : CoordinateTuple n (k + 1)) :
    (diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons hu hw)) I).restrict S ≤
      (diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons hp hw)) I).restrict S := by
  let V : Opens (ComplexModel n) :=
    ⟨Subtype.val '' S, Ω.isOpen.isOpenMap_subtype_val S hS⟩
  have hV : V ≤ Ω := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hrange : range (Set.inclusion hV) = S := by
    ext x
    constructor
    · rintro ⟨⟨_, y, hy, rfl⟩, rfl⟩
      exact hy
    · exact fun hx => ⟨⟨x, x, hx, rfl⟩, rfl⟩
  have hi : Topology.IsOpenEmbedding (Set.inclusion hV) :=
    .inclusion hV (V.isOpen.preimage continuous_subtype_val)
  have hme := hi.measurableEmbedding
  rw [← hrange, ← hme.map_comap, ← hme.map_comap]
  apply Measure.map_mono _ hme.measurable
  rw [← mixed_first_comap hV hu hw, ← mixed_first_comap hV hp hw]
  let huV := IsLocallyBoundedPshOn.mono hu hV
  let hpV := IsLocallyBoundedPshOn.mono hp hV
  let hwV := fun i => IsLocallyBoundedPshOn.mono (hw i) hV
  let : (diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons huV hwV)) I).Regular :=
    diagonalMeasure_regular _ _
  let : (diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons hpV hwV)) I).Regular :=
    diagonalMeasure_regular _ _
  apply measure_le_of_smooth_test
  intro χ hχ
  apply mixed_first_le_on_cutoff huV hpV (IsLocallyBoundedPshOn.mono hq hV) hwV
    (K := ∅) _ χ (by simp) (fun x _ => hχ x) I
  rintro _ ⟨⟨x, hx, rfl⟩, _⟩
  exact he x hx

end CriticalMT
