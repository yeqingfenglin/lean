import PDEWeak.MeanField
import PDEWeak.Smoothing
import PDEWeak.RealRepresentative
import CriticalMT.DiscPohozaev

/-! # Consequences of short-time smoothing for the mean field equation

The public theorems keep short-time existence as an explicit hypothesis.
The range of masses holds in every positive dimension. Classification
uses the existing smooth uniqueness theorem and therefore requires n ≥ 2.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric Set
open KEBall KEBall.BedfordTaylor KEBall.MoserTrudinger CriticalMT
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak
variable {n : ℕ} {Λ : ℝ} {u : ComplexModel n → EReal}

private theorem symm_mem {x : ComplexModel n} (hx : x ∈ complexUnitBall n) :
    (complexCoordinates n).symm x ∈ closedUnitBall n := by
  apply ball_subset_closedBall
  rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  exact mem_ball_zero_iff.mp hx

/-- The real-coordinate smooth solution represents the given finite-energy
solution itself, including at every interior point. -/
theorem weak_smooth_representative (hn : 0 < n) (flow : ShortTimeSmoothing n)
    (h : Weak.Solution Λ u) :
    ∃ v : E n → ℝ, MeanField.Solution Λ v ∧ EqOn u (realModelPotential v) (complexUnitBall n) := by
  have hr := real_representative hn h
  obtain ⟨w,hs,he,hb,hp,hd⟩ := hr.smooth_of_flow hn flow
  obtain ⟨v,hv,hvw⟩ := hr.exists_meanField hn hs he hb hp hd
  refine ⟨v,hv,?_⟩
  intro x hx
  have hxv := hvw (symm_mem hx)
  rw [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply, he hx] at hxv
  unfold realModelPotential
  rw [hxv]
  exact ((Weak.real_valued hn h.mem (h.coeff_pos hn) h.equation).1 x hx).symm

theorem weak_existence_iff (hn : 0 < n) (flow : ShortTimeSmoothing n) :
    (∃ u : ComplexModel n → EReal, Weak.Solution Λ u) ↔
      0 < Λ ∧ Λ < MeanField.criticalMass n := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨v,hv,_⟩ := weak_smooth_representative hn flow h
    exact (MeanField.existence_iff_of_pos hn).mp ⟨v,hv⟩
  · rintro ⟨hΛ,hl⟩
    exact ⟨_, Weak.explicit_solution hn hΛ hl⟩

theorem weak_classification (hn : 2 ≤ n) (flow : ShortTimeSmoothing n)
    (h : Weak.Solution Λ u) :
    0 < Λ ∧ Λ < MeanField.criticalMass n ∧
    EqOn u (realModelPotential (radialPotential n (MeanField.parameter n Λ)))
      (complexUnitBall n) := by
  obtain ⟨v,hv,he⟩ := weak_smooth_representative (by omega) flow h
  obtain ⟨hΛ,hl,hr⟩ := MeanField.classification hn hv
  refine ⟨hΛ,hl,he.trans ?_⟩
  intro x hx
  exact congrArg (fun a : ℝ => (a : EReal)) (hr (symm_mem hx))

theorem weak_uniqueness (hn : 2 ≤ n) (flow : ShortTimeSmoothing n)
    {v : ComplexModel n → EReal} (hu : Weak.Solution Λ u) (hv : Weak.Solution Λ v) :
    EqOn u v (complexUnitBall n) :=
  (weak_classification hn flow hu).2.2.trans (weak_classification hn flow hv).2.2.symm

end PDEWeak
