import PDEWeak.FixedSeeds
import PDEWeak.DiscRegularity
import PDEWeak.WeakDoFlow

/-!
# Unconditional regularity for the weak mean field equation on the ball

The proof of Propositions 3.3 and 3.4 is elliptic. It does not invoke
Đỗ's parabolic smoothing theorem (Theorem 3.1 in the paper).
In higher dimension the proof uses finite Gibbs inverse iteration.
On the disc it uses polynomial Poisson solves. Both arguments give
closed C² and interior Hölder control. The common elliptic bootstrap
then supplies all orders, and the shrinking profile gives the classical
parabolic solution for the initial data of Proposition 3.3.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal NNReal Topology
open KEBall KEBall.BedfordTaylor KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {γ : ℝ} {w v q : E n → ℝ}

open CriticalMT
variable {Λ : ℝ}

theorem FixedDatum.regularity (hn : 0 < n) (hw : FixedDatum γ w) :
    ContDiffOn ℝ 2 w (closedUnitBall n) ∧
      ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ ∀ x ∈ unitBall n, HasDirichletHolderAt 2 α w x := by
  rcases (show 1 ≤ n from hn).eq_or_lt with h|h
  · subst n
    exact hw.disc_two
  · exact hw.closed_two h

/-- Proposition 3.3 for bounded real Bedford–Taylor solutions. -/
theorem BoundedSolution.closed_smooth {u : ComplexModel n → ℝ}
    (h : BoundedSolution Λ u) (hn : 0 < n) :
    ∃ w : E n → ℝ, ContDiffOn ℝ ∞ w (closedUnitBall n) ∧ EqOn w 0 (unitSphere n) ∧
      ∀ x ∈ unitBall n, w x = u (complexCoordinates n x) := by
  obtain ⟨γ,w,hw,he⟩ := h.normalized hn
  obtain ⟨hs,α,ha,ha',hh⟩ := hw.regularity hn
  let v := fun x => γ * w x
  have hv : ContDiffOn ℝ 2 v (closedUnitBall n) := contDiffOn_const.mul hs
  have hz : EqOn v 0 (unitSphere n) := fun x hx => by simp [v,hw.zero x hx]
  refine ⟨v,h.smooth_of_holder_slice hn hv hz he ha ha' ?_,hz,he⟩
  exact fun x hx => (hh x hx).comp_smooth ha ha'.le
    (g := fun t : ℝ => γ*t) (contDiff_const.mul contDiff_id)

/-- For precisely the initial data of the weak mean field problem, the
solution exists on the whole slab and is smooth even at its initial face. -/
theorem BoundedSolution.do_smoothing {u v : ComplexModel n → ℝ}
    (h : BoundedSolution Λ u) (hn : 0 < n) (he : EqOn v u (complexUnitBall n))
    (hz : EqOn v 0 (sphere (0 : ComplexModel n) 1)) :
    DoSolution (coefficient Λ u) v (fun t x => (1-t)*v x) ∧
    DoFlow (coefficient Λ u) (fun t x => (1-t)*v x) ∧
    ContDiffOn ℝ ∞ (Function.uncurry (fun t x => (1-t)*v x)) (doSlab n 0) :=
  h.do_of_closed_smooth hn (h.closed_smooth hn) he hz

theorem BoundedSolution.meanField_unconditional {u : ComplexModel n → ℝ}
    (h : BoundedSolution Λ u) (hn : 0 < n) :
    ∃ v : E n → ℝ, MeanField.Solution Λ v ∧
      ∀ x ∈ unitBall n, v x = u (complexCoordinates n x) :=
  h.meanField_of_closed hn (h.closed_smooth hn)

/-- The smooth representative and its uniform lower metric bound in
Proposition 3.3, stated directly for a bounded solution. -/
theorem BoundedSolution.regular {u : ComplexModel n → ℝ}
    (h : BoundedSolution Λ u) (hn : 0 < n) :
    ∃ v : E n → ℝ, MeanField.Solution Λ v ∧
      (∀ x ∈ unitBall n, v x = u (complexCoordinates n x)) ∧
      ∃ l : ℝ, 0 < l ∧ ∀ x ∈ closedUnitBall n, ∀ z : E n,
        l * ‖z‖^2 ≤ realMetricForm v x z z := by
  obtain ⟨v,hv,he⟩ := h.meanField_unconditional hn
  exact ⟨v,hv,he,uniform_metric_bound hn hv⟩

variable {u : ComplexModel n → EReal}

/-- The flow for every finite-energy solution, with the coefficient
computed from its real representative. -/
theorem weak_do_smoothing (hn : 0 < n) (h : Weak.Solution Λ u) :
    ∃ v : ComplexModel n → ℝ, Continuous v ∧
      PshLines.FirstPass.MongeAmpere.IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) v ∧
      EqOn (fun z => (v z : EReal)) u (complexUnitBall n) ∧
      EqOn v 0 (sphere (0 : ComplexModel n) 1) ∧
      DoSolution (coefficient Λ (fun z => (u z).toReal)) v (fun t x => (1-t)*v x) ∧
      DoFlow (coefficient Λ (fun z => (u z).toReal)) (fun t x => (1-t)*v x) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (fun t x => (1-t)*v x)) (doSlab n 0) := by
  have hr := real_representative hn h
  obtain ⟨_,v,_,hc,hp,he,hz,_⟩ := hr.exists_global_extension hn
  refine ⟨v,hc,hp,?_,hz,hr.do_smoothing hn he hz⟩
  intro z hz'
  change (v z : EReal) = u z
  rw [he hz']
  exact (Weak.real_valued hn h.mem (h.coeff_pos hn) h.equation).1 z hz'

/-- A finite-energy weak solution has a smooth representative whose
metric is uniformly positive on the closed ball. -/
theorem weak_regular (hn : 0 < n) (h : Weak.Solution Λ u) :
    ∃ v : E n → ℝ, MeanField.Solution Λ v ∧ EqOn u (realModelPotential v) (complexUnitBall n) ∧
      ∃ l : ℝ, 0 < l ∧ ∀ x ∈ closedUnitBall n, ∀ z : E n,
        l * ‖z‖^2 ≤ realMetricForm v x z z := by
  obtain ⟨v,hv,he,hpos⟩ := (real_representative hn h).regular hn
  refine ⟨v,hv,?_,hpos⟩
  intro x hx
  have hx' : (complexCoordinates n).symm x ∈ unitBall n :=
    mem_ball_zero_iff.mpr (((complexCoordinates n).symm.norm_map x).trans_lt (mem_ball_zero_iff.mp hx))
  unfold realModelPotential
  rw [he _ hx',LinearIsometryEquiv.apply_symm_apply]
  exact ((Weak.real_valued hn h.mem (h.coeff_pos hn) h.equation).1 x hx).symm

theorem weak_existence_iff_unconditional (hn : 0 < n) :
    (∃ u : ComplexModel n → EReal, Weak.Solution Λ u) ↔
      0 < Λ ∧ Λ < MeanField.criticalMass n := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨v,hv,_⟩ := weak_regular hn h
    exact (MeanField.existence_iff_of_pos hn).mp ⟨v,hv⟩
  · rintro ⟨hΛ,hl⟩
    exact ⟨_, Weak.explicit_solution hn hΛ hl⟩

theorem weak_classification_unconditional (hn : 2 ≤ n) (h : Weak.Solution Λ u) :
    0 < Λ ∧ Λ < MeanField.criticalMass n ∧
    EqOn u (realModelPotential (radialPotential n (MeanField.parameter n Λ)))
      (complexUnitBall n) := by
  obtain ⟨v,hv,he,_⟩ := weak_regular (by omega) h
  obtain ⟨hΛ,hl,hr⟩ := MeanField.classification hn hv
  refine ⟨hΛ,hl,he.trans ?_⟩
  intro x hx
  have hx' : (complexCoordinates n).symm x ∈ unitBall n :=
    mem_ball_zero_iff.mpr (((complexCoordinates n).symm.norm_map x).trans_lt (mem_ball_zero_iff.mp hx))
  exact congrArg (fun a : ℝ => (a : EReal)) (hr (ball_subset_closedBall hx'))

theorem weak_uniqueness_unconditional (hn : 2 ≤ n)
    {v : ComplexModel n → EReal}
    (hu : Weak.Solution Λ u) (hv : Weak.Solution Λ v) : EqOn u v (complexUnitBall n) :=
  (weak_classification_unconditional hn hu).2.2.trans
    (weak_classification_unconditional hn hv).2.2.symm

end PDEWeak
