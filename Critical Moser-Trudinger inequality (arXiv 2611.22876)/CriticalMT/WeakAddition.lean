import CriticalMT.WeakCapacity
import CriticalMT.GapMixed
import KEBall.BedfordTaylorQuadraticPerturbation

/-!
# Adding a locally bounded plurisubharmonic summand

The first-factor inequality from `CriticalMT.GapMixed` applies to every
factor by symmetry. We replace the factors one at a time before taking
the normalized top measure. The permutation argument follows the one in
`KEBall.BedfordTaylorEnergyComparison` (Apache 2.0).
-/

set_option autoImplicit false
open MeasureTheory Set TopologicalSpace
open scoped ENNReal
open KEBall.BedfordTaylor KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)
noncomputable section
namespace CriticalMT.Weak

variable {n k : ℕ} {Ω : Opens (ComplexModel n)}

private theorem diag_congr {S T : CoordinateDistributions Ω k k}
    (hS : IsPositiveMatrixDistribution S) (hT : IsPositiveMatrixDistribution T)
    (he : S = T) (I : CoordinateTuple n k) :
    diagonalMeasure hS I = diagonalMeasure hT I := by
  subst T
  rfl

private theorem update_le
    {w : Fin (k+1) → ComplexModel n → ℝ}
    (hw : ∀ i, IsLocallyBoundedPshOn Ω (w i)) (i : Fin (k+1))
    {p v : ComplexModel n → ℝ} (hp : IsLocallyBoundedPshOn Ω p)
    (hv : IsLocallyBoundedPshOn Ω v) (he : ∀ x, p x = w i x + v x)
    (I : CoordinateTuple n (k+1)) :
    diagonalMeasure (mixedProduct_positive hw) I ≤
      diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_update hw i hp)) I := by
  let σ := Equiv.swap (0 : Fin (k+1)) i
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
      (mixedProductSymmetric n (k+1) Ω w hw σ)
  have h₂prod : mixedProduct (locallyBoundedPsh_cons hp ht) = mixedProduct hwp :=
    (mixedProduct_congr_tuple h₂ _ (fun j => hwp (σ j))).trans
      (mixedProductSymmetric n (k+1) Ω (Function.update w i p) hwp σ)
  have hs := mixed_first_le_on_open (hw i) hp hv ht isOpen_univ
    (fun x _ => he x) I
  rw [Measure.restrict_univ, Measure.restrict_univ,
    diag_congr _ (mixedProduct_positive hw) h₁prod I,
    diag_congr _ (mixedProduct_positive hwp) h₂prod I] at hs
  exact hs

private theorem diag_add_le (hk : 0 < k) {u v : ComplexModel n → ℝ}
    (hu : IsLocallyBoundedPshOn Ω u) (hv : IsLocallyBoundedPshOn Ω v)
    (I : CoordinateTuple n k) :
    diagonalMeasure (mixedProduct_positive (u := fun _ : Fin k => u) (fun _ => hu)) I ≤
      diagonalMeasure (mixedProduct_positive
        (u := fun _ : Fin k => fun x => u x + v x) (fun _ => locallyBoundedPsh_add hu hv)) I := by
  classical
  cases k with
  | zero => exact False.elim (by omega)
  | succ k =>
    let p := fun x => u x + v x
    have hp : IsLocallyBoundedPshOn Ω p := locallyBoundedPsh_add hu hv
    let f (s : Finset (Fin (k+1))) (i : Fin (k+1)) := if i ∈ s then p else u
    have hf (s : Finset (Fin (k+1))) (i : Fin (k+1)) : IsLocallyBoundedPshOn Ω (f s i) := by
      by_cases hi : i ∈ s <;> simp [f, hi, hu, hp]
    let G (s : Finset (Fin (k+1))) := diagonalMeasure (mixedProduct_positive (hf s)) I
    have hmain (s : Finset (Fin (k+1))) : G ∅ ≤ G s := by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert i s hi ih =>
        have hfi : f s i = u := if_neg hi
        have hstep := update_le (hf s) i hp hv (fun x => by rw [hfi]) I
        have he : Function.update (f s) i p = f (insert i s) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [f]
          · simp [f, hj]
        rw [diag_congr _ (mixedProduct_positive (hf (insert i s)))
          (mixedProduct_congr_tuple he _ _) I] at hstep
        exact ih.trans hstep
    have hzero : f ∅ = fun _ => u := by funext i; simp [f]
    have hall : f Finset.univ = fun _ => p := by funext i; simp [f]
    have h := hmain Finset.univ
    dsimp only [G] at h
    rw [diag_congr _ (mixedProduct_positive (fun _ => hu))
        (mixedProduct_congr_tuple hzero _ _) I,
      diag_congr _ (mixedProduct_positive (fun _ => hp))
        (mixedProduct_congr_tuple hall _ _) I] at h
    exact h

/-- Adding a locally bounded PSH function increases the Bedford–Taylor
measure on the unit ball. Neither summand needs boundary data. -/
theorem add_ge {n : ℕ} (hn : 0 < n) {u v : ComplexModel n → ℝ}
    (hu : IsLocallyBoundedPshOn (complexUnitBall n) u)
    (hv : IsLocallyBoundedPshOn (complexUnitBall n) v) :
    ∃ h : IsLocallyBoundedPshOn (complexUnitBall n) (fun x => u x + v x),
      topMeasure hu ≤ topMeasure h := by
  refine ⟨locallyBoundedPsh_add hu hv, ?_⟩
  have h := Measure.map_mono (diag_add_le hn hu hv id) measurable_subtype_coe
  intro s
  rw [topMeasure, topMeasure, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h s) bot_le

end CriticalMT.Weak
