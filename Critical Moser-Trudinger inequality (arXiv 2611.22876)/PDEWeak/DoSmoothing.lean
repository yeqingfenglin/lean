import PDEWeak.DoGradient
import PDEWeak.DoProfile
import PDEWeak.Ellipticity

/-!
# Do's smoothing argument for the flow used in Proposition 3.3

Two analytic inputs are explicit. The smooth solver is given only
compatible data and a subsolution. The estimates are requested only
for individual smooth solutions satisfying the proved first order bounds.
Neither input is a theorem of the present library.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Filter Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff NNReal Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian IsLocallyBoundedPshOn)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {v : ComplexModel n → ℝ} {b : ℝ}

/-- The first order quantities held fixed in the higher estimates.
The amplitude and determinant bounds start at s/2. The gradient is
controlled on the later slab starting at s. -/
structure ControlledFlow (b s M m A : ℝ) (G : ℝ≥0) (U : ℝ → ComplexModel n → ℝ) : Prop where
  flow : DoFlow b U
  smooth : ∀ r ∈ Ioo 0 (1/2 : ℝ), ContDiffOn ℝ ∞ (Function.uncurry U) (doSlab n r)
  bounds : DoControl U (s/2) M m A
  first : ∀ t ∈ Icc s (1/2 : ℝ),
    LipschitzOnWith G (U t) (closedBall (0 : ComplexModel n) 1) ∧
    ∀ x ∈ ball (0 : ComplexModel n) 1, ‖fderiv ℝ (U t) x‖ ≤ G

/-- A priori higher estimates for the ball version of Do, Sections 4–5.
The constant cannot depend on the initial derivatives, the solution,
or its behavior before s/2. This is an unproved analytic input. -/
def DoHigherEstimates (n : ℕ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ s ∈ Ioo 0 (1/4 : ℝ),
    ∀ M m A : ℝ, 0 < M → 0 < m → 0 < A → ∀ G : ℝ≥0, ∀ k : ℕ, ∃ C : ℝ≥0,
    ∀ U : ℝ → ComplexModel n → ℝ, ControlledFlow b s M m A G U →
      ∀ p ∈ doSlab n (2*s),
        ‖iteratedFDerivWithin ℝ (k+1) (Function.uncurry U) (doSlab n (2*s)) p‖ ≤ C

theorem DoApproximation.controlled {U : ℕ → ℝ → ComplexModel n → ℝ}
    {V : ℝ → ComplexModel n → ℝ} (h : DoApproximation b v U V)
    (hn : 0 < n) (hb : 0 < b) {s : ℝ} (hs : s ∈ Ioo 0 (1/2 : ℝ)) :
    ∃ (M m A : ℝ) (G : ℝ≥0), 0 < M ∧ 0 < m ∧ 0 < A ∧
      ∀ᶠ j in atTop, ControlledFlow b s M m A G (U j) := by
  obtain ⟨M,m,A,G,hM,hm,hA,hc⟩ := h.first_order hn hb hs
  exact ⟨M,m,A,G,hM,hm,hA,hc.mono fun j hj => ⟨h.flow j,h.smooth j,hj.1,hj.2⟩⟩

/-- Conditional version of Theorem 3.1 for the coefficient of Proposition
3.3. The solution is constructed from smooth problems by uniform convergence
on the closed cylinder and compactness on delayed slabs. -/
theorem do_smoothing (hn : 0 < n) (solve : SmoothCompatibleExistence n)
    (est : DoHigherEstimates n) (hv : Continuous v)
    (hp : IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) v)
    (hz : EqOn v 0 (sphere (0 : ComplexModel n) 1)) (hb : 0 < b) :
    ∃ V, DoSolution b v V := by
  obtain ⟨U,V,h⟩ := do_approximation hn solve hv hp hz hb
  refine ⟨V,h.solution hb ?_⟩
  intro a ha
  obtain ⟨M,m,A,G,hM,hm,hA,hc⟩ :=
    h.controlled hn hb (s := a/2) ⟨half_pos ha.1,(half_lt_self ha.1).trans ha.2⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc
  refine ⟨N,?_⟩
  intro k
  obtain ⟨C,hC⟩ := est b hb (a/2) ⟨half_pos ha.1,by linarith [ha.2]⟩ M m A hM hm hA G k
  rw [show (2:ℝ) * (a/2) = a by ring] at hC
  exact ⟨C,fun j => hC (U (j+N)) (hN _ (Nat.le_add_left N j))⟩

theorem shortTimeSmoothing_of_compatible (hn : 0 < n)
    (solve : SmoothCompatibleExistence n) (est : DoHigherEstimates n) :
    ShortTimeSmoothing n :=
  shortTimeSmoothing_of_do fun _ hv hp hz _ hb => do_smoothing hn solve est hv hp hz hb

/-- The Lipschitz conclusion already follows from compatible solvability.
There is no higher estimate or smoothness hypothesis on the limit. -/
theorem BoundedSolution.lipschitz_of_compatible {Λ : ℝ} {u : ComplexModel n → ℝ}
    (h : BoundedSolution Λ u) (hn : 0 < n) (solve : SmoothCompatibleExistence n) :
    ∃ (w : ComplexModel n → ℝ) (G : ℝ≥0),
      LipschitzOnWith G w (closedBall (0 : ComplexModel n) 1) ∧
      EqOn w u (KEBall.BedfordTaylor.complexUnitBall n) ∧ EqOn w 0 (sphere (0 : ComplexModel n) 1) := by
  obtain ⟨_,w,_,hw,hp,he,hz,_⟩ := h.exists_global_extension hn
  obtain ⟨U,V,happ⟩ := do_approximation hn solve hw hp hz (h.coefficient_pos hn)
  obtain ⟨G,hG⟩ := happ.lipschitz hn (h.coefficient_pos hn) (s := 1/4) (by norm_num)
  have hval := h.approximation_eq hn hw he hz happ (1/2) (by norm_num)
  refine ⟨w,2*G,?_,he,hz⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hd := (hG (1/2) (by norm_num)).dist_le_mul x hx y hy
  rw [hval hx,hval hy,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1-1/2)] at hd
  rw [Real.dist_eq,NNReal.coe_mul,NNReal.coe_ofNat]
  linarith only [hd]

end PDEWeak
