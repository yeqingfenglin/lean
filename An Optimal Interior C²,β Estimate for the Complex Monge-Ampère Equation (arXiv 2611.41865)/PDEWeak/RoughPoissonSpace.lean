import PDEWeak.RoughPoissonRegularity
import PDEWeak.RoughSobolevCompact

/-!
# Directional formulation of interior Sobolev regularity

For C¹ potentials the weak first derivatives are the classical first
derivatives. The second derivatives are functions specified by testing
against the second derivatives of compactly supported smooth functions.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA
noncomputable section
namespace PDEWeak.RoughPoisson
variable {n : ℕ} {o : ComplexModel n} {u F : ComplexModel n → ℝ}
  {R r B : ℝ} {a b : ComplexModel n} {p : ℝ≥0∞}
local notation "X" => ComplexModel n

def HessianLp (o : X) (r : ℝ) (u : X → ℝ) (p : ℝ≥0∞) : Prop :=
  ∀ a b : X, ∃ F : X → ℝ, MemLp F p (volume.restrict (ball o r)) ∧ Entry o r u a b F

structure W2p (o : X) (r : ℝ) (u : X → ℝ) (p : ℝ≥0∞) : Prop where
  regular : ContDiffOn ℝ 1 u (ball o r)
  zero : MemLp u p (volume.restrict (ball o r))
  one : MemLp (fderiv ℝ u) p (volume.restrict (ball o r))
  first : ∀ a : X, ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball o r →
    (∫ x in ball o r, φ x * fderiv ℝ u x a) =
      -(∫ x in ball o r, fderiv ℝ φ x a * u x)
  second : HessianLp o r u p

theorem memLp_on_ball {Y : Type*} [NormedAddCommGroup Y] {g : X → Y}
    (h : ContinuousOn g (closedBall o r)) (p : ℝ≥0∞) :
    MemLp g p (volume.restrict (ball o r)) := by
  have : IsFiniteMeasure (volume.restrict (ball o r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨M,hM⟩ := (isCompact_closedBall o r).exists_bound_of_continuousOn h
  exact MemLp.of_bound ((h.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    M (ae_restrict_of_forall_mem measurableSet_ball fun x hx => hM x (ball_subset_closedBall hx))

theorem HessianLp.sobolev (h : HessianLp o r u p)
    (hu : ∀ x ∈ closedBall o r, ContDiffAt ℝ 1 u x) : W2p o r u p := by
  have hl : LocallyLipschitzOn (ball o r) u := by
    intro x hx
    obtain ⟨C,U,hU,hl⟩ := (hu x (ball_subset_closedBall hx)).exists_lipschitzOnWith
    exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,hl⟩
  refine ⟨fun x hx => (hu x (ball_subset_closedBall hx)).contDiffWithinAt,
    memLp_on_ball (fun x hx => (hu x hx).continuousAt.continuousWithinAt) p,
    memLp_on_ball (fun x hx =>
      ((hu x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt) p,?_,h⟩
  intro a φ hφ ht
  have hc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall o r) ((subset_tsupport φ).trans (ht.trans ball_subset_closedBall))
  exact RoughSobolev.integral_fderiv isOpen_ball hl (ContinuousLinearMap.id ℝ ℝ) a hφ hc ht


variable [NeZero n]

theorem hessianLp_of_laplacian (hu : Continuous u) (hB : 0 ≤ B)
    (hΔ : LaplacianDensity o R u B) (hr : 0 < r) (hlt : r < R)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    HessianLp o r u p := by
  intro a b
  obtain ⟨F,hE,hF⟩ := interior_entry hu hB hΔ hr hlt a b
  exact ⟨F,hF p hp hp',hE⟩

/-- Interior W²ᵖ regularity before linearizing the nonlinear equation. -/
theorem interior_W2p (hu : Continuous u) (hd : ContDiffOn ℝ 1 u (ball o R))
    (hB : 0 ≤ B) (hΔ : LaplacianDensity o R u B) (hr : 0 < r) (hlt : r < R)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    W2p o r u p :=
  (hessianLp_of_laplacian hu hB hΔ hr hlt p hp hp').sobolev
    (fun _ hx => hd.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hlt hx)))

end PDEWeak.RoughPoisson
