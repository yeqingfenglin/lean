import PDEWeak.DoCompactness
import KEBall.DirichletLocalHolder

/-!
# Compactness of a single positive-time slice

A uniform bound and a common Hölder modulus for the second derivative
suffice. Only derivatives within the closed ball are used at the boundary.
The argument adapts the Arzelà–Ascoli step of KE-ball's
DirichletLocalHessianLimit to within-derivatives of both orders.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
open Filter Metric Set KEBall
open scoped ContDiff NNReal Topology
noncomputable section
namespace PDEWeak

variable {n : ℕ}

/-- The real second derivative within the closed unit ball. -/
def sliceHessian (w : E n → ℝ) :=
  fderivWithin ℝ (fderivWithin ℝ w (closedUnitBall n)) (closedUnitBall n)

private theorem slice_unique_diff (n : ℕ) : UniqueDiffOn ℝ (closedUnitBall n) :=
  uniqueDiffOn_convex (convex_closedBall (0 : E n) 1)
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩

section Compactness
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {u : ℕ → E n → F} {v : E n → F} {α H G : ℝ≥0}

private theorem slice_ascoli (ha : 0 < α)
    (hb : ∀ j, ∀ x ∈ closedUnitBall n, ‖u j x‖ ≤ G)
    (hh : ∀ j, HolderOnWith H α (u j) (closedUnitBall n)) :
    ∃ (φ : ℕ → ℕ) (g : E n → F), StrictMono φ ∧
      TendstoUniformlyOn (fun j => u (φ j)) g atTop (closedUnitBall n) := by
  classical
  let S := ↥(closedUnitBall n)
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E n) 1)
  let p (j : ℕ) : BoundedContinuousFunction S F :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => u j x, ((hh j).continuousOn ha).domRestrict⟩
  have hm (f : BoundedContinuousFunction S F) (x : S) (hf : f ∈ range p) :
      f x ∈ closedBall (0 : F) G := by
    obtain ⟨j,rfl⟩ := hf
    exact mem_closedBall_zero_iff.mpr (hb j x x.property)
  have he : Equicontinuous (fun f : range p => (f.val : S → F)) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r => (H : ℝ) * r ^ (α : ℝ))
    · have hc : ContinuousAt (fun r : ℝ => (H : ℝ) * r ^ (α : ℝ)) 0 :=
        continuousAt_const.mul (Real.continuous_rpow_const α.coe_nonneg).continuousAt
      simpa only [Real.zero_rpow (show (α : ℝ) ≠ 0 by exact_mod_cast ha.ne'),mul_zero]
        using hc.tendsto
    · intro x y f
      obtain ⟨j,hj⟩ := f.property
      rw [← hj]
      exact (hh j).dist_le x.property y.property
  have hcomp := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall _ _) (range p) hm he
  obtain ⟨f,_,φ,hφ,hf⟩ := hcomp.tendsto_subseq (fun j => subset_closure (mem_range_self j))
  have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hf
  refine ⟨φ,fun x => if hx : x ∈ closedUnitBall n then f ⟨x,hx⟩ else 0,hφ,?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  rw [Metric.tendstoUniformly_iff] at h
  intro ε hε
  filter_upwards [h ε hε] with j hj x hx
  rw [dif_pos hx]
  exact hj ⟨x,hx⟩

/-- Identify a derivative of the fixed uniform limit, first in the open
ball and then on the sphere. Retain both the modulus and the subsequence. -/
private theorem slice_derivative (ha : 0 < α)
    (hs : ∀ j, ContDiffOn ℝ ∞ (u j) (closedUnitBall n))
    (hb : ∀ j, ∀ x ∈ closedUnitBall n, ‖fderivWithin ℝ (u j) (closedUnitBall n) x‖ ≤ G)
    (hh : ∀ j, HolderOnWith H α (fderivWithin ℝ (u j) (closedUnitBall n)) (closedUnitBall n))
    (hv : TendstoUniformlyOn u v atTop (closedUnitBall n)) :
    ContDiffOn ℝ 1 v (closedUnitBall n) ∧
      HolderOnWith H α (fderivWithin ℝ v (closedUnitBall n)) (closedUnitBall n) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoUniformlyOn (fun j => fderivWithin ℝ (u (φ j)) (closedUnitBall n))
          (fderivWithin ℝ v (closedUnitBall n)) atTop (closedUnitBall n) := by
  obtain ⟨φ,D,hφ,hD⟩ := slice_ascoli ha hb hh
  have hc : ContinuousOn v (closedUnitBall n) :=
    hv.continuousOn (Eventually.of_forall fun j => (hs j).continuousOn).frequently
  have hd : ContinuousOn D (closedUnitBall n) :=
    hD.continuousOn (Eventually.of_forall fun j => (hh (φ j)).continuousOn ha).frequently
  have hint (x : E n) (hx : x ∈ unitBall n) : HasFDerivAt v (D x) x := by
    apply hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hD.mono ball_subset_closedBall)
      (f := fun j => u (φ j)) _ _ hx
    · intro j y hy
      exact ((hs (φ j)).differentiableOn (by simp) y
        (ball_subset_closedBall hy)).hasFDerivWithinAt.hasFDerivAt (closedBall_mem_nhds_of_mem hy)
    · intro y hy
      exact (hv.tendsto_at (ball_subset_closedBall hy)).comp hφ.tendsto_atTop
  have hcl : closure (unitBall n) = closedUnitBall n := closure_ball _ one_ne_zero
  have hw (x : E n) (hx : x ∈ closedUnitBall n) :
      HasFDerivWithinAt v (D x) (closedUnitBall n) x := by
    rw [← hcl]
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hint y hy).differentiableAt.differentiableWithinAt)
      (convex_ball _ _) isOpen_ball
    · intro y hy
      rw [hcl] at hy
      exact (hc y hy).mono ball_subset_closedBall
    · apply ((hd x hx).mono ball_subset_closedBall).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hint y hy).fderiv.symm
  have hlim : TendstoUniformlyOn (fun j => fderivWithin ℝ (u (φ j)) (closedUnitBall n))
      (fderivWithin ℝ v (closedUnitBall n)) atTop (closedUnitBall n) :=
    hD.congr_right fun x hx => ((hw x hx).fderivWithin (slice_unique_diff n x hx)).symm
  refine ⟨?_,?_,φ,hφ,hlim⟩
  · apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0)
      (slice_unique_diff n)).mpr
    exact ⟨by simp,D,contDiffOn_zero.mpr hd,hw⟩
  · intro x hx y hy
    exact le_of_tendsto ((hlim.tendsto_at hx).edist (hlim.tendsto_at hy))
      (Eventually.of_forall fun j => hh (φ j) x hx y hy)

end Compactness

/-- The limit has a continuous second derivative all the way to the sphere
and a local two-point Hölder bound for its second derivative in the interior. -/
theorem do_slice_compact {w : ℕ → E n → ℝ} {v : E n → ℝ} {α H G : ℝ≥0}
    (ha : 0 < α) (hs : ∀ j, ContDiffOn ℝ ∞ (w j) (closedUnitBall n))
    (hg : ∀ j, ∀ x ∈ closedUnitBall n, ‖fderivWithin ℝ (w j) (closedUnitBall n) x‖ ≤ G)
    (hb : ∀ j, ∀ x ∈ closedUnitBall n, ‖sliceHessian (w j) x‖ ≤ H)
    (hh : ∀ j, HolderOnWith H α (sliceHessian (w j)) (closedUnitBall n))
    (hv : TendstoUniformlyOn w v atTop (closedUnitBall n)) :
    ContDiffOn ℝ 2 v (closedUnitBall n) ∧ ∀ x ∈ unitBall n, HasDirichletHolderAt 2 α v x := by
  have hdiff (j : ℕ) : ContDiffOn ℝ ∞ (fderivWithin ℝ (w j) (closedUnitBall n))
      (closedUnitBall n) := (hs j).fderivWithin (slice_unique_diff n) (by simp)
  have hl (j : ℕ) : LipschitzOnWith H (fderivWithin ℝ (w j) (closedUnitBall n))
      (closedUnitBall n) := by
    apply (convex_closedBall (0 : E n) 1).lipschitzOnWith_of_nnnorm_fderivWithin_le
      ((hdiff j).differentiableOn (by simp))
    intro x hx
    exact_mod_cast hb j x hx
  obtain ⟨hc,_,φ,_,hφ⟩ := slice_derivative zero_lt_one hs hg (fun j => (hl j).holderOnWith) hv
  obtain ⟨hd,hholder,_⟩ := slice_derivative ha (fun j => hdiff (φ j))
    (fun j => hb (φ j)) (fun j => hh (φ j)) hφ
  have hc2 : ContDiffOn ℝ 2 v (closedUnitBall n) := by
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 1)
      (slice_unique_diff n)).mpr
    exact ⟨by simp,_,hd,fun x hx => (hc.differentiableOn (by simp) x hx).hasFDerivWithinAt⟩
  have he (x : E n) (hx : x ∈ unitBall n) : sliceHessian v x = fderiv ℝ (fderiv ℝ v) x := by
    unfold sliceHessian
    have hK : closedUnitBall n ∈ 𝓝 x := closedBall_mem_nhds_of_mem hx
    rw [fderivWithin_of_mem_nhds hK]
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hy)
  refine ⟨hc2,?_⟩
  intro x hx
  obtain ⟨r,hr,hrx⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hx)
  refine ⟨r,hr,hc2.mono (hrx.trans ball_subset_closedBall),H,dirichlet_holderOn_iterated_two_iff.mpr ?_⟩
  intro y hy z hz
  rw [← he y (hrx hy),← he z (hrx hz)]
  exact hholder y (ball_subset_closedBall (hrx hy)) z (ball_subset_closedBall (hrx hz))

end PDEWeak
