import WeakApprox
import WeakProfile
import WeakRadial
import WeakRadialUnique
import MeanFieldAll

/-!
# The finite-energy equation on the disc

Approximation by polynomial Poisson solutions suffices both to move planes
and to identify the radial solution from its central value. This argument
does not assume a parabolic flow or regularity of the finite-energy solution.
-/

set_option autoImplicit false
open KEBall KEBall.BedfordTaylor KEBall.MoserTrudinger CriticalMT
open PshLines.FirstPass (ComplexModel)
open Metric Set PDEWeak MeasureTheory

namespace PaperAudit

theorem Disc.ApproxEquation.profile {μ : ℝ} {u : E 1 → ℝ} (hu : Disc.ApproxEquation μ u) :
    ∃ b : ℝ, 0 < b ∧ EqOn u (radialPotential 1 b) (closedUnitBall 1) ∧
      μ = radialCoefficient 1 b := by
  obtain ⟨b,d,hb,hμ,q,hq,hs,h0,he⟩ := hu.compare_profile
  obtain ⟨K,hK,ha⟩ := hu.difference hs he
  have hr : ∀ x ∈ closedUnitBall 1, ∀ y ∈ closedUnitBall 1,
      ‖x‖ = ‖y‖ → (u - q) x = (u - q) y := by
    intro x hx y hy hxy
    rw [Pi.sub_apply, Pi.sub_apply, hu.radial x hx y hy hxy, hq x, hq y,
      radialPotential, radialPotential, hxy]
  have hz : (u - q) 0 = 0 := sub_eq_zero.mpr h0.symm
  have heq (x : E 1) (hx : x ∈ closedUnitBall 1) : u x = radialPotential 1 b x + d :=
    (sub_eq_zero.mp (radial_zero hK (hu.cont.sub hs.continuous) hz hr ha x hx)).trans (hq x)
  obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty (x := (0 : E 1)) (r := 1)).mpr zero_le_one
  have hd := heq z (sphere_subset_closedBall hz)
  rw [hu.boundary z hz,(radial_isSolution 1 hb).2.2.2.2 z hz,zero_add] at hd
  subst d
  exact ⟨b,hb,fun x hx => by simpa only [add_zero] using heq x hx,
    by simpa only [Real.exp_zero,mul_one] using hμ⟩

theorem disc_weak_regularity : WeakRegularity 1 := by
  intro Λ u hu
  obtain ⟨v,hv,he⟩ := disc_approx hu
  obtain ⟨b,hb,hr,hμ⟩ := hv.profile
  have hz : MeanField.Z (radialPotential 1 b) = MeanField.Z v := by
    unfold MeanField.Z
    apply setIntegral_congr_fun isOpen_ball.measurableSet
    intro x hx
    exact congrArg (fun y => Real.exp (-y)) (hr (ball_subset_closedBall hx)).symm
  refine ⟨radialPotential 1 b, ⟨hu.positive,?_⟩, he.trans ?_⟩
  · rw [hz,hμ]
    exact radial_isSolution 1 hb
  intro x hx
  have hx' : (complexCoordinates 1).symm x ∈ unitBall 1 :=
    mem_ball_zero_iff.mpr (((complexCoordinates 1).symm.norm_map x).trans_lt (mem_ball_zero_iff.mp hx))
  exact congrArg (fun a : ℝ => (a : EReal)) (hr (ball_subset_closedBall hx'))

theorem disc_weak_classification : WeakClassification 1 :=
  (weakClassification_iff (by decide : 0 < 1)).mpr disc_weak_regularity

variable {Λ : ℝ}

theorem disc_weak_existence_iff :
    (∃ u : ComplexModel 1 → EReal, Weak.Solution Λ u) ↔ 0 < Λ ∧ Λ < 4 * Real.pi := by
  have he : MeanField.criticalMass 1 = 4 * Real.pi := by
    norm_num [MeanField.criticalMass]
    ring
  rw [disc_weak_classification.existence_iff (by decide),he]

theorem disc_weak_unique {u v : ComplexModel 1 → EReal}
    (hu : Weak.Solution Λ u) (hv : Weak.Solution Λ v) : EqOn u v (complexUnitBall 1) :=
  disc_weak_classification.unique hu hv

theorem disc_bounded_unique {u v : ComplexModel 1 → ℝ}
    (hu : BoundedSolution Λ u) (hv : BoundedSolution Λ v) : EqOn u v (complexUnitBall 1) :=
  disc_weak_classification.bounded_unique (by decide) hu hv

end PaperAudit

#print axioms PaperAudit.disc_weak_regularity
#print axioms PaperAudit.disc_weak_classification
#print axioms PaperAudit.disc_weak_existence_iff
#print axioms PaperAudit.disc_weak_unique
#print axioms PaperAudit.disc_bounded_unique
