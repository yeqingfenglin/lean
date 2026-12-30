import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.Complex.Basic

/-!
# Nonzero polynomials are nonzero almost everywhere

Restrict to all lines through one nonzero value, and reverse the order
of the two almost-everywhere quantifiers. One nonzero dilation then
suffices to transfer the conclusion back to the target.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set MvPolynomial
open scoped Topology

namespace KahlerRigidity.CheegerColding

variable {n : ℕ}
local notation "E" => (Fin n → ℂ)

private theorem analytic_ae_ne_zero {f : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f univ)
    (h : f 0 ≠ 0) : ∀ᵐ t ∂volume, f t ≠ 0 := by
  have hs := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
    (fun he => h (he (mem_univ _)))
  have hd : IsDiscrete {t | f t = 0} := by
    simpa only [inter_univ] using
      (isDiscrete_of_codiscreteWithin (s := {t | f t = 0}) (U := univ) hs)
  have hc := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd
  simpa only [ae_iff,not_not] using hc.measure_zero volume

theorem ae_eval_ne_zero {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) :
    ∀ᵐ z : E ∂volume, eval z P ≠ 0 := by
  have hex : ∃ v : E, eval v P ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.funext fun v => by rw [h,map_zero])
  obtain ⟨v,hv⟩ := hex
  have hline (x : E) : ∀ᵐ t : ℝ ∂volume, eval (t • x + v) P ≠ 0 := by
    apply analytic_ae_ne_zero _ (by simpa using hv)
    have ha := (AnalyticOnNhd.eval_mvPolynomial P).restrictScalars (𝕜 := ℝ)
    intro t _
    exact (ha _ (mem_univ _)).comp (f := fun t : ℝ => t • x + v)
      ((analyticAt_id.smul analyticAt_const).add analyticAt_const)
  have hc : Continuous (fun z => eval z P) := continuous_iff_continuousAt.mpr
    fun z => ((AnalyticOnNhd.eval_mvPolynomial P) z (mem_univ _)).continuousAt
  have hm : MeasurableSet {y : E × ℝ | eval (y.2 • y.1 + v) P ≠ 0} :=
    (isOpen_ne_fun (hc.comp
      ((continuous_snd.smul continuous_fst).add continuous_const)) continuous_const).measurableSet
  have hrev : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : E ∂volume, eval (t • x + v) P ≠ 0 :=
    (Measure.ae_ae_comm (p := fun x t => eval (t • x + v) P ≠ 0) hm).mp (Eventually.of_forall hline)
  obtain ⟨t,hne,ht⟩ := ((volume.ae_ne (0 : ℝ)).and hrev).exists
  have hi := (Measure.quasiMeasurePreserving_smul (volume : Measure E) (inv_ne_zero hne)).ae ht
  have hj := (measurePreserving_add_right (volume : Measure E) (-v)).quasiMeasurePreserving.ae hi
  exact hj.mono fun z hz => by simpa [smul_inv_smul₀ hne] using hz

end KahlerRigidity.CheegerColding
