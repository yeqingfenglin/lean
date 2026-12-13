import CriticalMT.DomainMeasure

/-!
# Comparison with an independent bounded PSH weight

Adapted from KEBall.BedfordTaylorEnergyComparison (Apache 2.0).
Polarizing the compact-difference pairing lets the test weight be a
third potential, independent of the two ordered potentials.
-/

set_option autoImplicit false
open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)
noncomputable section
namespace CriticalMT
variable {n k : ℕ} {Ω : Opens (ComplexModel n)}

private theorem matrix_add {T : CoordinateDistributions Ω k k} (hT : IsPositiveMatrixDistribution T)
    {u w : ComplexModel n → ℝ} (hu : IsLocallyBoundedPshOn Ω u)
    (hw : IsLocallyBoundedPshOn Ω w) :
    weightPositiveMatrixDistribution (locallyBoundedPsh_add hu hw) hT =
      weightPositiveMatrixDistribution hu hT + weightPositiveMatrixDistribution hw hT := by
  ext i j φ : 2
  simp only [Matrix.add_apply, _root_.add_apply, weightPositiveMatrixDistribution_entry_apply]
  have h (v : CoordinateTuple n k → ℂ) :
      (∫ x : Ω, φ x * (u x + w x) ∂quadraticMeasure hT v) =
      (∫ x : Ω, φ x * u x ∂quadraticMeasure hT v) + ∫ x : Ω, φ x * w x ∂quadraticMeasure hT v := by
    let : (quadraticMeasure hT v).Regular := quadraticMeasure_regular hT v
    simp only [mul_add]
    exact integral_add (integrable_test_mul_psh hu _ φ) (integrable_test_mul_psh hw _ φ)
  simp only [h, Complex.ofReal_sub, Complex.ofReal_add]
  ring

private theorem step_add {T : CoordinateDistributions Ω k k} (hT : IsPositiveMatrixDistribution T)
    {u w : ComplexModel n → ℝ} (hu : IsLocallyBoundedPshOn Ω u)
    (hw : IsLocallyBoundedPshOn Ω w) :
    mixedProductStep (locallyBoundedPsh_add hu hw) hT =
      mixedProductStep hu hT + mixedProductStep hw hT := by
  unfold mixedProductStep
  rw [matrix_add hT hu hw]
  ext i j : 1
  simp only [coordinateRowDerivative, coordinateColumnDerivative, Matrix.of_apply, Matrix.add_apply,
    alternatingDerivative, map_add, smul_add, Finset.sum_add_distrib]

variable {t : Fin k → ComplexModel n → ℝ}

private def diag (ht : ∀ i, IsLocallyBoundedPshOn Ω (t i)) (I : CoordinateTuple n (k+1))
    {u : ComplexModel n → ℝ} (hu : IsLocallyBoundedPshOn Ω u) : Measure Ω :=
  diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons hu ht)) I

private instance diag_reg (ht : ∀ i, IsLocallyBoundedPshOn Ω (t i)) (I : CoordinateTuple n (k+1))
    {u : ComplexModel n → ℝ} (hu : IsLocallyBoundedPshOn Ω u) : (diag ht I hu).Regular :=
  diagonalMeasure_regular _ _

private theorem diag_add (ht : ∀ i, IsLocallyBoundedPshOn Ω (t i)) (I : CoordinateTuple n (k+1))
    {u w : ComplexModel n → ℝ} (hu : IsLocallyBoundedPshOn Ω u)
    (hw : IsLocallyBoundedPshOn Ω w) :
    diag ht I (locallyBoundedPsh_add hu hw) = diag ht I hu + diag ht I hw := by
  let : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let : IsFiniteMeasureOnCompacts (diag ht I hu + diag ht I hw) := ⟨fun K hK => by
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  apply measure_eq_of_smooth_test
  intro φ
  have hi {p : ComplexModel n → ℝ} (hp : IsLocallyBoundedPshOn Ω p) :
      Integrable (fun x : Ω => φ x) (diag ht I hp) := by
    simpa only [mul_one] using integrable_test_mul_psh (locallyBoundedPsh_const 1) (diag ht I hp) φ
  rw [integral_add_measure (hi hu) (hi hw)]
  unfold diag
  rw [integral_diagonalMeasure, integral_diagonalMeasure, integral_diagonalMeasure]
  change (mixedProductStep (locallyBoundedPsh_add hu hw) (mixedProduct_positive ht) I I φ).re =
    (mixedProductStep hu (mixedProduct_positive ht) I I φ).re +
    (mixedProductStep hw (mixedProduct_positive ht) I I φ).re
  rw [step_add (mixedProduct_positive ht) hu hw, Matrix.add_apply, _root_.add_apply, Complex.add_re]

private theorem diag_order
    {u v w : ComplexModel n → ℝ} (hu : IsLocallyBoundedPshOn Ω u)
    (hv : IsLocallyBoundedPshOn Ω v) (hw : IsLocallyBoundedPshOn Ω w)
    (ht : ∀ i, IsLocallyBoundedPshOn Ω (t i)) {K : Set (ComplexModel n)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (he : EqOn u v (Ω \ K)) (hle : ∀ x ∈ Ω, u x ≤ v x)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x ∈ K, (χ : ComplexModel n → ℝ) =ᶠ[𝓝 x] 1)
    (hn : ∀ x ∈ Ω, 0 ≤ χ x) (I : CoordinateTuple n (k+1)) :
    (∫ x : Ω, χ x * w x ∂diag ht I hu) ≤ ∫ x : Ω, χ x * w x ∂diag ht I hv := by
  let A (p : ComplexModel n → ℝ) (μ : Measure Ω) := ∫ x : Ω, χ x * p x ∂μ
  have ha {f g : ComplexModel n → ℝ} (hf : IsLocallyBoundedPshOn Ω f)
      (hg : IsLocallyBoundedPshOn Ω g) :
      A (fun x => f x + w x) (diag ht I (locallyBoundedPsh_add hg hw)) =
      A f (diag ht I hg) + A w (diag ht I hg) + (A f (diag ht I hw) + A w (diag ht I hw)) := by
    unfold A
    rw [diag_add, integral_add_measure (integrable_test_mul_psh (locallyBoundedPsh_add hf hw) _ χ)
      (integrable_test_mul_psh (locallyBoundedPsh_add hf hw) _ χ)]
    simp only [mul_add]
    rw [integral_add (integrable_test_mul_psh hf _ χ) (integrable_test_mul_psh hw _ χ),
      integral_add (integrable_test_mul_psh hf _ χ) (integrable_test_mul_psh hw _ χ)]
  have h₁ : A u (diag ht I hv) = A v (diag ht I hu) :=
    integral_diagonalMeasure_mixedProduct_swap_bounded hu hv ht hK hKΩ he χ hχ I
  have h₂ : A (fun x => u x + w x) (diag ht I (locallyBoundedPsh_add hv hw)) =
      A (fun x => v x + w x) (diag ht I (locallyBoundedPsh_add hu hw)) :=
    integral_diagonalMeasure_mixedProduct_swap_bounded (locallyBoundedPsh_add hu hw)
      (locallyBoundedPsh_add hv hw) ht hK hKΩ (fun x hx => congrArg (· + w x) (he hx)) χ hχ I
  rw [ha hu hv,ha hv hu] at h₂
  have h₃ : A u (diag ht I hw) ≤ A v (diag ht I hw) :=
    integral_mono (integrable_test_mul_psh hu _ χ) (integrable_test_mul_psh hv _ χ)
      (fun x => mul_le_mul_of_nonneg_left (hle x x.property) (hn x x.property))
  change A w (diag ht I hu) ≤ A w (diag ht I hv)
  linarith only [h₁,h₂,h₃]

private theorem diagonalMeasure_congr {S T : CoordinateDistributions Ω k k}
    (hS : IsPositiveMatrixDistribution S) (hT : IsPositiveMatrixDistribution T)
    (he : S = T) (I : CoordinateTuple n k) :
    diagonalMeasure hS I = diagonalMeasure hT I := by
  subst T
  rfl

private theorem integral_weightedDiagonalMeasure_update_mono
    {w : Fin (k + 1) → ComplexModel n → ℝ} (hw : ∀ i, IsLocallyBoundedPshOn Ω (w i))
    (i : Fin (k + 1)) {p : ComplexModel n → ℝ} (hp : IsLocallyBoundedPshOn Ω p)
    {q : ComplexModel n → ℝ} (hq : IsLocallyBoundedPshOn Ω q)
    {K : Set (ComplexModel n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (he : EqOn (w i) p (Ω \ K)) (hle : ∀ x ∈ Ω, w i x ≤ p x)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x ∈ K, (χ : ComplexModel n → ℝ) =ᶠ[𝓝 x] 1)
    (hχnonneg : ∀ x ∈ Ω, 0 ≤ χ x) (I : CoordinateTuple n (k + 1)) :
    (∫ x : Ω, χ x * q x ∂diagonalMeasure (mixedProduct_positive hw) I) ≤
      ∫ x : Ω, χ x * q x ∂diagonalMeasure
        (mixedProduct_positive (locallyBoundedPsh_update (u := w) hw i hp)) I := by
  let σ := Equiv.swap (0 : Fin (k + 1)) i
  let t (j : Fin k) := w (σ j.succ)
  let ht (j : Fin k) := hw (σ j.succ)
  let hwp := locallyBoundedPsh_update (u := w) hw i hp
  have h₁ : Fin.cons (w i) t = w ∘ σ := by
    funext j
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero, Function.comp_apply, σ, Equiv.swap_apply_left]
    | succ j => rfl
  have h₂ : Fin.cons p t = Function.update w i p ∘ σ := by
    funext j
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero, Function.comp_apply, σ, Equiv.swap_apply_left,
        Function.update_self]
    | succ j =>
      have hne : σ j.succ ≠ i := fun h => Fin.succ_ne_zero j
        (σ.injective (h.trans (Equiv.swap_apply_left _ _).symm))
      simp only [Fin.cons_succ, t, Function.comp_apply, Function.update_of_ne hne]
  have h₁prod : mixedProduct (locallyBoundedPsh_cons (hw i) ht) = mixedProduct hw :=
    (mixedProduct_congr_tuple h₁ _ (fun j => hw (σ j))).trans
      (mixedProductSymmetric n (k + 1) Ω w hw σ)
  have h₂prod : mixedProduct (locallyBoundedPsh_cons hp ht) = mixedProduct hwp :=
    (mixedProduct_congr_tuple h₂ _ (fun j => hwp (σ j))).trans
      (mixedProductSymmetric n (k + 1) Ω (Function.update w i p) hwp σ)
  have hs := diag_order (hw i) hp hq ht hK hKΩ he hle χ hχ hχnonneg I
  unfold diag at hs
  rw [diagonalMeasure_congr _ (mixedProduct_positive hwp) h₂prod I,
    diagonalMeasure_congr _ (mixedProduct_positive hw) h₁prod I] at hs
  exact hs

theorem diagonal_comparison
    {u v : ComplexModel n → ℝ} (hu : IsLocallyBoundedPshOn Ω u)
    (hv : IsLocallyBoundedPshOn Ω v)
    {q : ComplexModel n → ℝ} (hq : IsLocallyBoundedPshOn Ω q)
    {K : Set (ComplexModel n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (he : EqOn u v (Ω \ K)) (hle : ∀ x ∈ Ω, u x ≤ v x)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x ∈ K, (χ : ComplexModel n → ℝ) =ᶠ[𝓝 x] 1)
    (hχnonneg : ∀ x ∈ Ω, 0 ≤ χ x) (I : CoordinateTuple n k) :
    (∫ x : Ω, χ x * q x ∂diagonalMeasure (mixedProduct_positive
      (u := fun _ : Fin k => u) (fun _ => hu)) I) ≤
      ∫ x : Ω, χ x * q x ∂diagonalMeasure (mixedProduct_positive
        (u := fun _ : Fin k => v) (fun _ => hv)) I := by
  cases k with
  | zero =>
    rw [diagonalMeasure_congr _ (mixedProduct_positive (u := fun _ : Fin 0 => v) (fun _ => hv))
      (mixedProduct_congr_tuple (funext fun i => Fin.elim0 i) (fun _ => hu) (fun _ => hv)) I]
  | succ k =>
    classical
    let f (s : Finset (Fin (k + 1))) (i : Fin (k + 1)) := if i ∈ s then v else u
    have hf (s : Finset (Fin (k + 1))) (i : Fin (k + 1)) : IsLocallyBoundedPshOn Ω (f s i) := by
      by_cases hi : i ∈ s <;> simp [f, hi, hu, hv]
    let G (s : Finset (Fin (k + 1))) :=
      ∫ x : Ω, χ x * q x ∂diagonalMeasure (mixedProduct_positive (hf s)) I
    have hinsert (s : Finset (Fin (k + 1))) (i : Fin (k + 1)) (hi : i ∉ s) :
        G s ≤ G (insert i s) := by
      have hfi : f s i = u := if_neg hi
      have hstep := integral_weightedDiagonalMeasure_update_mono (hf s) i hv hq hK hKΩ
        (by simpa only [hfi] using he) (by simpa only [hfi] using hle) χ hχ hχnonneg I
      have hfun : Function.update (f s) i v = f (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [f]
        · simp [f, hj]
      rw [diagonalMeasure_congr _ (mixedProduct_positive (hf (insert i s)))
        (mixedProduct_congr_tuple hfun _ _) I] at hstep
      exact hstep
    have hmain (s : Finset (Fin (k + 1))) : G ∅ ≤ G s := by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert i s hi ih => exact ih.trans (hinsert s i hi)
    have hzero : f ∅ = fun _ => u := by funext i; simp [f]
    have hall : f Finset.univ = fun _ => v := by funext i; simp [f]
    have h := hmain Finset.univ
    dsimp only [G] at h
    rw [diagonalMeasure_congr _ (mixedProduct_positive (fun _ => hu))
        (mixedProduct_congr_tuple hzero _ _) I,
      diagonalMeasure_congr _ (mixedProduct_positive (fun _ => hv))
        (mixedProduct_congr_tuple hall _ _) I] at h
    exact h

theorem compact_weighted_comparison {u v : ComplexModel n → ℝ} (hu : IsE0 Ω u) (hv : IsE0 Ω v)
    {q : ComplexModel n → ℝ} (hq : IsLocallyBoundedPshOn Ω q)
    (hqi : ∀ {p : ComplexModel n → ℝ} (hp : IsE0 Ω p), Integrable q (topMeasure hp.locallyBoundedPsh))
    (hle : ∀ x ∈ Ω, u x ≤ v x)
    {K : Set (ComplexModel n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (he : EqOn u v (Ω \ K)) :
    (∫ x, q x ∂topMeasure hu.locallyBoundedPsh) ≤ ∫ x, q x ∂topMeasure hv.locallyBoundedPsh := by
  obtain ⟨W, hWo, hKW, hWΩ, hWc⟩ := exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  obtain ⟨χ, hχrange, hχone⟩ := exists_testFunction_one_on hWc hWΩ
  have hχ (x : ComplexModel n) (hx : x ∈ K) : (χ : ComplexModel n → ℝ) =ᶠ[𝓝 x] 1 := by
    filter_upwards [hWo.mem_nhds (hKW hx)] with y hy
    exact hχone (subset_closure hy)
  let μ := topMeasure hu.locallyBoundedPsh
  let ν := topMeasure hv.locallyBoundedPsh
  have hterm : (∫ x, χ x * q x ∂μ) ≤ ∫ x, χ x * q x ∂ν := by
    dsimp only [μ, ν]
    rw [integral_topMeasure_map, integral_topMeasure_map]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact diagonal_comparison hu.locallyBoundedPsh
      hv.locallyBoundedPsh hq hK hKΩ he hle χ hχ (fun x _ => (hχrange x).1) id
  have hcompl : μ.restrict Kᶜ = ν.restrict Kᶜ :=
    topMeasure_restrict_compl_eq_of_eq_off_compact hu.locallyBoundedPsh hv.locallyBoundedPsh hK he
  have hzero (x : ComplexModel n) (hx : x ∉ Kᶜ) : (1 - χ x) * q x = 0 := by
    rw [show χ x = 1 from (hχ x (by simpa using hx)).eq_of_nhds, sub_self, zero_mul]
  have hcomp : (∫ x, (1 - χ x) * q x ∂μ) = ∫ x, (1 - χ x) * q x ∂ν := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) hzero,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) hzero, hcompl]
  have hsplit {p : ComplexModel n → ℝ} (hp : IsE0 Ω p) :
      (∫ x, (1 - χ x) * q x ∂topMeasure hp.locallyBoundedPsh) =
        (∫ x, q x ∂topMeasure hp.locallyBoundedPsh) -
          ∫ x, χ x * q x ∂topMeasure hp.locallyBoundedPsh := by
    simp only [sub_mul, one_mul]
    exact integral_sub (hqi hp)
      (integrable_test_mul_topMeasure hq hp.locallyBoundedPsh χ)
  rw [hsplit hu, hsplit hv] at hcomp
  change (∫ x, q x ∂μ) ≤ ∫ x, q x ∂ν
  linarith

end CriticalMT
