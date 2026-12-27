import PDEWeak.RoughPoissonEnergyCore
import PDEWeak.RoughPoissonBMO
import InteriorCMA.LaplaceDensity

/-!
# Weak directional derivatives in the local Poisson argument

The tests below have support strictly inside the indicated ball. The
Laplacian acts on the test, so all statements apply to a distributional
Laplacian represented by a bounded function.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Metric Set Filter Laplacian
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA
noncomputable section
namespace PDEWeak.RoughPoisson
variable {n : ℕ} {o z : ComplexModel n} {u F w φ : ComplexModel n → ℝ}
  {R r B : ℝ} {a b : ComplexModel n}
local notation "X" => ComplexModel n

/-- A distributional Hessian entry in two arbitrary real directions. -/
def Entry (o : X) (r : ℝ) (u : X → ℝ) (a b : X) (F : X → ℝ) : Prop :=
  ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball o r →
    (∫ y, F y * ψ y) = ∫ y, u y * fderiv ℝ (fderiv ℝ ψ) y a b

/-- The transposed equation after two differentiations. -/
def PoissonEntry (o : X) (r : ℝ) (w : X → ℝ) (a b : X) (F : X → ℝ) : Prop :=
  ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball o r →
    (∫ y, F y * Δ ψ y) = ∫ y in ball o r, w y * fderiv ℝ (fderiv ℝ ψ) y a b

theorem support_second (φ : X → ℝ) (a b : X) :
    tsupport (fun y => fderiv ℝ (fderiv ℝ φ) y a b) ⊆ tsupport φ := by
  intro y hy
  by_contra hn
  have he : φ =ᶠ[𝓝 y] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hn
  refine (show y ∉ tsupport (fun y => fderiv ℝ (fderiv ℝ φ) y a b) from ?_) hy
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [(he.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)] with z hz
  simp [hz]

theorem support_lap (φ : X → ℝ) : tsupport (Δ φ) ⊆ tsupport φ := by
  intro y hy
  by_contra hn
  have he : φ =ᶠ[𝓝 y] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hn
  exact (notMem_tsupport_iff_eventuallyEq.mpr (show Δ φ =ᶠ[𝓝 y] (fun _ => 0) by
    change Δ φ =ᶠ[𝓝 y] (0 : X → ℝ)
    simpa using InnerProductSpace.laplacian_congr_nhds he)) hy

theorem smooth_lap (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (Δ φ) := by
  rw [Energy.lap hφ]
  exact ContDiff.sum fun _ _ => Energy.smooth (Energy.smooth hφ _) _

theorem smooth_second (hφ : ContDiff ℝ ∞ φ) (a b : X) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ φ) y a b) := by
  rw [← Energy.d2 hφ]
  exact Energy.smooth (Energy.smooth hφ b) a

theorem restrict_identity (h : ∀ ψ : X → ℝ, ContDiff ℝ 2 ψ →
    Function.support ψ ⊆ ball o R → (∫ y, u y * Δ ψ y) = ∫ y in ball o R, ψ y * w y)
    (hi : ball z r ⊆ ball o R) (a b : X) (hφ : ContDiff ℝ ∞ φ)
    (ht : tsupport φ ⊆ ball z r) :
    (∫ y, u y * fderiv ℝ (fderiv ℝ (Δ φ)) y a b) =
      ∫ y in ball z r, w y * fderiv ℝ (fderiv ℝ φ) y a b := by
  let ψ := fun y => fderiv ℝ (fderiv ℝ φ) y a b
  have hs : Function.support ψ ⊆ ball z r :=
    (subset_tsupport ψ).trans ((support_second φ a b).trans ht)
  have he {s : Set X} (hs' : ball z r ⊆ s) :
      (∫ y in s, ψ y * w y) = ∫ y, ψ y * w y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact mul_eq_zero_of_left (by_contra fun h => hy (hs' (hs h))) _
  have h' := h ψ (contDiff_infty.mp (smooth_second hφ a b) 2) (hs.trans hi)
  rw [he hi,show Δ ψ = _ from commute hφ a b] at h'
  rw [h',← he (s := ball z r) subset_rfl]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-- A local Lᵖ estimate on each small ball gives one estimate on a
strictly smaller concentric ball. -/
theorem entry_moments [NeZero n] (hF : LocallyIntegrable F volume)
    (hlt : r < R) (h : ∀ x : X, ∀ t : ℝ, 0 < t → ball x (12*t) ⊆ ball o R →
      Decomposition x (6*t) F B)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    MemLp F p (volume.restrict (ball o r)) := by
  let t := (R-r)/12
  have ht : 0 < t := by unfold t; linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hi : LocallyIntegrableOn (fun x => ‖F x‖ ^ p.toReal) (closedBall o r) volume := by
    intro x hx
    have hs : ball x (12*t) ⊆ ball o R :=
      ball_subset_ball' (by unfold t; linarith [mem_closedBall.mp hx])
    exact ⟨ball x t,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x ht),
      (local_moments ht hF (h x t ht hs) p hp hp').integrable_norm_rpow hp0 hp'⟩
  exact (integrable_norm_rpow_iff hF.aestronglyMeasurable.restrict hp0 hp').mp
    ((hi.integrableOn_isCompact (isCompact_closedBall o r)).mono_set ball_subset_closedBall)

end PDEWeak.RoughPoisson
