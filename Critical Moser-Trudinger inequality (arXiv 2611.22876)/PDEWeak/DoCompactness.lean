import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compactness of derivatives on a closed convex set

Each order is handled separately. The uniform limit of the functions is
already fixed, so no diagonal extraction over orders or over time is needed.
The compactness argument follows the use of Arzelà–Ascoli in KE-ball's
DirichletCompactness, with within-derivatives on a general convex set.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Metric Set
open scoped ContDiff NNReal Topology
noncomputable section
namespace PDEWeak

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {u : ℕ → E → F} {v : E → F}

/-- Positive order estimates only. No compactness or convergence is included. -/
def DerivativeBounds (u : ℕ → E → F) (s : Set E) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ≥0, ∀ j x, x ∈ s → ‖iteratedFDerivWithin ℝ (k+1) (u j) s x‖ ≤ C

theorem DerivativeBounds.subseq (h : DerivativeBounds u s) (φ : ℕ → ℕ) :
    DerivativeBounds (fun j => u (φ j)) s := by
  intro k
  obtain ⟨C,hC⟩ := h k
  exact ⟨C,fun j => hC (φ j)⟩

theorem DerivativeBounds.fderiv (h : DerivativeBounds u s) (hs : UniqueDiffOn ℝ s) :
    DerivativeBounds (fun j => fderivWithin ℝ (u j) s) s := by
  intro k
  obtain ⟨C,hC⟩ := h (k+1)
  refine ⟨C,fun j x hx => ?_⟩
  rw [norm_iteratedFDerivWithin_fderivWithin hs hx]
  exact hC j x hx

private theorem first_bound (h : DerivativeBounds u s) (hs : UniqueDiffOn ℝ s) :
    ∃ C : ℝ≥0, ∀ j x, x ∈ s → ‖fderivWithin ℝ (u j) s x‖ ≤ C := by
  obtain ⟨C,hC⟩ := h 0
  refine ⟨C,fun j x hx => ?_⟩
  rw [← norm_iteratedFDerivWithin_one _ (hs x hx)]
  exact hC j x hx

variable [FiniteDimensional ℝ F]

omit [NormedSpace ℝ E] in
private theorem do_ascoli (hk : IsCompact s) {M L : ℝ≥0}
    (hb : ∀ j x, x ∈ s → ‖u j x‖ ≤ M) (hl : ∀ j, LipschitzOnWith L (u j) s) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧
      TendstoUniformlyOn (fun j => u (φ j)) g atTop s := by
  classical
  let : CompactSpace ↥s := isCompact_iff_compactSpace.mp hk
  let p (j : ℕ) : BoundedContinuousFunction ↥s F :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => u j x, (hl j).continuousOn.domRestrict⟩
  have hm (f : BoundedContinuousFunction ↥s F) (x : ↥s) (hf : f ∈ range p) :
      f x ∈ closedBall (0 : F) M := by
    obtain ⟨j,rfl⟩ := hf
    exact mem_closedBall_zero_iff.mpr (hb j x x.property)
  have he : Equicontinuous (fun f : range p => (f.val : ↥s → F)) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r => (L : ℝ) * r)
    · have hc : ContinuousAt (fun r : ℝ => (L : ℝ) * r) 0 := continuousAt_const.mul continuousAt_id
      simpa only [mul_zero] using hc.tendsto
    · intro x y f
      obtain ⟨j,hj⟩ := f.property
      rw [← hj]
      exact (hl j).dist_le_mul x x.property y y.property
  have hcomp := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall _ _) (range p) hm he
  obtain ⟨f,_,φ,hφ,hf⟩ := hcomp.tendsto_subseq (fun j => subset_closure (mem_range_self j))
  have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hf
  refine ⟨φ,fun x => if hx : x ∈ s then f ⟨x,hx⟩ else 0,hφ,?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  rw [Metric.tendstoUniformly_iff] at h
  intro ε hε
  filter_upwards [h ε hε] with j hj x hx
  rw [dif_pos hx]
  exact hj ⟨x,hx⟩

variable [FiniteDimensional ℝ E]

/-- The derivative is identified in the interior, then extended to the
boundary by the closed convex set version of the mean value theorem. -/
theorem do_derivative_subseq (hk : IsCompact s) (hc : Convex ℝ s) (hi : (interior s).Nonempty)
    (hu : ∀ j, ContDiffOn ℝ ∞ (u j) s) (hb : DerivativeBounds u s)
    (hv : TendstoUniformlyOn u v atTop s) :
    DifferentiableOn ℝ v s ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformlyOn (fun j => fderivWithin ℝ (u (φ j)) s)
        (fderivWithin ℝ v s) atTop s := by
  have hs := uniqueDiffOn_convex hc hi
  let D := fun j => fderivWithin ℝ (u j) s
  have hd (j : ℕ) : ContDiffOn ℝ ∞ (D j) s :=
    (hu j).fderivWithin hs (by simp)
  obtain ⟨M,hM⟩ := first_bound hb hs
  obtain ⟨L,hL⟩ := first_bound (hb.fderiv hs) hs
  have hl (j : ℕ) : LipschitzOnWith L (D j) s := by
    apply hc.lipschitzOnWith_of_nnnorm_fderivWithin_le ((hd j).differentiableOn (by simp))
    intro x hx
    exact_mod_cast hL j x hx
  obtain ⟨φ,G,hφ,hG⟩ := do_ascoli hk hM hl
  have hGc : ContinuousOn G s :=
    hG.continuousOn (Eventually.of_forall fun j => (hd (φ j)).continuousOn).frequently
  have hvc : ContinuousOn v s :=
    hv.continuousOn (Eventually.of_forall fun j => (hu j).continuousOn).frequently
  have hD (x : E) (hx : x ∈ interior s) : HasFDerivAt v (G x) x := by
    apply hasFDerivAt_of_tendstoUniformlyOn isOpen_interior (hG.mono interior_subset)
      (f := fun j => u (φ j)) _ _ hx
    · intro j y hy
      exact ((hu (φ j)).differentiableOn (by simp) y (interior_subset hy)).hasFDerivWithinAt.hasFDerivAt
        (mem_interior_iff_mem_nhds.mp hy)
    · intro y hy
      exact (hv.tendsto_at (interior_subset hy)).comp hφ.tendsto_atTop
  have hcl : closure (interior s) = s :=
    (hc.closure_interior_eq_closure_of_nonempty_interior hi).trans hk.isClosed.closure_eq
  have hw (x : E) (hx : x ∈ s) : HasFDerivWithinAt v (G x) s x := by
    rw [← hcl]
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hD y hy).differentiableAt.differentiableWithinAt) hc.interior isOpen_interior
    · intro y hy
      rw [hcl] at hy
      exact (hvc y hy).mono interior_subset
    · apply ((hGc x hx).mono interior_subset).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hD y hy).fderiv.symm
  refine ⟨fun x hx => (hw x hx).differentiableWithinAt, φ, hφ, hG.congr_right ?_⟩
  intro x hx
  exact ((hw x hx).fderivWithin (hs x hx)).symm

private theorem do_limit_order (hk : IsCompact s) (hc : Convex ℝ s) (hi : (interior s).Nonempty)
    (k : ℕ) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) s) (hb : DerivativeBounds u s)
    (hv : TendstoUniformlyOn u v atTop s) : ContDiffOn ℝ k v s := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact hv.continuousOn (Eventually.of_forall fun j => (hu j).continuousOn).frequently
  | succ k ih =>
    have hs := uniqueDiffOn_convex hc hi
    obtain ⟨hd,φ,hφ,hD⟩ := do_derivative_subseq hk hc hi hu hb hv
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs).mpr
    refine ⟨by simp, fderivWithin ℝ v s, ?_,fun x hx => (hd x hx).hasFDerivWithinAt⟩
    exact ih (fun j => (hu (φ j)).fderivWithin hs (by simp)) ((hb.fderiv hs).subseq φ) hD

theorem do_smooth_limit (hk : IsCompact s) (hc : Convex ℝ s) (hi : (interior s).Nonempty)
    (hu : ∀ j, ContDiffOn ℝ ∞ (u j) s) (hb : DerivativeBounds u s)
    (hv : TendstoUniformlyOn u v atTop s) : ContDiffOn ℝ ∞ v s :=
  contDiffOn_infty.mpr fun k => do_limit_order hk hc hi k hu hb hv

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem second_within {f : E → F} {x : E} (hx : s ∈ 𝓝 x) :
    fderivWithin ℝ (fderivWithin ℝ f s) s x = fderiv ℝ (fderiv ℝ f) x := by
  rw [fderivWithin_of_mem_nhds hx]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [eventually_eventually_nhds.mpr hx] with y hy
  exact fderivWithin_of_mem_nhds hy

/-- One subsequence gives both first and second derivatives, at any
interior point of the compact set. -/
theorem do_two_derivatives (hk : IsCompact s) (hc : Convex ℝ s) (hi : (interior s).Nonempty)
    (hu : ∀ j, ContDiffOn ℝ ∞ (u j) s) (hb : DerivativeBounds u s)
    (hv : TendstoUniformlyOn u v atTop s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x, s ∈ 𝓝 x →
      Tendsto (fun j => fderiv ℝ (u (φ j)) x) atTop (𝓝 (fderiv ℝ v x)) ∧
      Tendsto (fun j => fderiv ℝ (fderiv ℝ (u (φ j))) x) atTop (𝓝 (fderiv ℝ (fderiv ℝ v) x)) := by
  have hs := uniqueDiffOn_convex hc hi
  obtain ⟨_,φ,hφ,hD⟩ := do_derivative_subseq hk hc hi hu hb hv
  obtain ⟨_,ψ,hψ,hH⟩ := do_derivative_subseq hk hc hi
    (fun j => (hu (φ j)).fderivWithin hs (by simp)) ((hb.fderiv hs).subseq φ) hD
  refine ⟨φ ∘ ψ,hφ.comp hψ,fun x hx => ⟨?_,?_⟩⟩
  · simpa only [fderivWithin_of_mem_nhds hx, Function.comp_def] using
      (hD.tendsto_at (mem_of_mem_nhds hx)).comp hψ.tendsto_atTop
  · simpa only [second_within hx, Function.comp_def] using hH.tendsto_at (mem_of_mem_nhds hx)

end PDEWeak
