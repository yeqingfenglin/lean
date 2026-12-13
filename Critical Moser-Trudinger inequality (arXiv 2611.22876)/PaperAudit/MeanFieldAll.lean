import RadialFinish
import PDEWeak.DoApplication
import PDEWeak.Bounded

/-!
# Weak classification and smooth representatives

The two statements below are equivalent in every positive dimension.
No existence theorem for a parabolic problem is used for the equivalence.
Two parabolic sets of sufficient hypotheses are displayed separately.
PaperResults discharges regularity by the independent elliptic proof.
-/

set_option autoImplicit false
open KEBall KEBall.BedfordTaylor KEBall.MoserTrudinger CriticalMT
open PshLines.FirstPass (ComplexModel)
open Metric Set PDEWeak

namespace PaperAudit

def WeakRegularity (n : ℕ) : Prop :=
  ∀ (Λ : ℝ) (u : ComplexModel n → EReal), Weak.Solution Λ u →
    ∃ v : E n → ℝ, MeanField.Solution Λ v ∧
      EqOn u (realModelPotential v) (complexUnitBall n)

def WeakClassification (n : ℕ) : Prop :=
  ∀ (Λ : ℝ) (u : ComplexModel n → EReal), Weak.Solution Λ u →
    0 < Λ ∧ Λ < MeanField.criticalMass n ∧
      EqOn u (realModelPotential (radialPotential n (MeanField.parameter n Λ))) (complexUnitBall n)

variable {n : ℕ} {Λ : ℝ}

theorem weakClassification_iff (hn : 0 < n) : WeakClassification n ↔ WeakRegularity n := by
  constructor
  · intro h l u hu
    obtain ⟨hp,hl,he⟩ := h l u hu
    exact ⟨_,MeanField.explicit_solution hn hp hl,he⟩
  intro h l u hu
  obtain ⟨v,hv,he⟩ := h l u hu
  obtain ⟨hp,hl,hr⟩ := smooth_classification hn hv
  refine ⟨hp,hl,he.trans ?_⟩
  intro x hx
  have hx' : (complexCoordinates n).symm x ∈ unitBall n :=
    mem_ball_zero_iff.mpr (((complexCoordinates n).symm.norm_map x).trans_lt (mem_ball_zero_iff.mp hx))
  exact congrArg (fun a : ℝ => (a : EReal)) (hr (ball_subset_closedBall hx'))

theorem weak_classification_after_smoothing (hn : 0 < n) (flow : ShortTimeSmoothing n) :
    WeakClassification n :=
  (weakClassification_iff hn).mpr (fun _ _ h => weak_smooth_representative hn flow h)

theorem weak_classification_after_slice (hn : 0 < n) (solve : SmoothCompatibleExistence n)
    (est : DoSliceEstimate n) : WeakClassification n := by
  apply (weakClassification_iff hn).mpr
  intro l u hu
  obtain ⟨v,hv,he,_⟩ := weak_regular_of_slice hn solve est hu
  exact ⟨v,hv,he⟩

theorem WeakClassification.existence_iff (h : WeakClassification n) (hn : 0 < n) :
    (∃ u : ComplexModel n → EReal, Weak.Solution Λ u) ↔ 0 < Λ ∧ Λ < MeanField.criticalMass n := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨(h _ u hu).1,(h _ u hu).2.1⟩
  rintro ⟨hp,hl⟩
  exact ⟨_,Weak.explicit_solution hn hp hl⟩

theorem WeakClassification.unique (h : WeakClassification n) {u v : ComplexModel n → EReal}
    (hu : Weak.Solution Λ u) (hv : Weak.Solution Λ v) :
    EqOn u v (complexUnitBall n) :=
  (h _ u hu).2.2.trans (h _ v hv).2.2.symm

theorem WeakClassification.bounded_unique (h : WeakClassification n) (hn : 0 < n)
    {u v : ComplexModel n → ℝ} (hu : BoundedSolution Λ u) (hv : BoundedSolution Λ v) :
    EqOn u v (complexUnitBall n) := by
  intro x hx
  exact EReal.coe_injective (h.unique (hu.toWeak hn) (hv.toWeak hn) hx)

end PaperAudit

#print axioms PaperAudit.weakClassification_iff
#print axioms PaperAudit.weak_classification_after_smoothing
#print axioms PaperAudit.weak_classification_after_slice
