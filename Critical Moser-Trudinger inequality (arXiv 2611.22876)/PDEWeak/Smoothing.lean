import PDEWeak.Profile
import PDEWeak.Parabolic

/-! # Reduction of Proposition 3.3 to a short-time smoothing theorem

Only existence of a classical flow with a single smooth positive-time
slice is a hypothesis. The comparison with the explicit weak evolution
is proved here, with no abstract parabolic uniqueness assumption.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff
open KEBall.BedfordTaylor
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak

variable {n : ℕ} {Λ : ℝ} {u v : ComplexModel n → ℝ}

/-- A restricted version of the existence and smoothing input in Theorem 3.1.
The initial function need not solve any elliptic equation. A terminal
time strictly between zero and one is sufficient. -/
def ShortTimeSmoothing (n : ℕ) : Prop :=
  ∀ (v : ComplexModel n → ℝ), Continuous v →
    IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) v →
    EqOn v 0 (sphere (0 : ComplexModel n) 1) →
    ∀ b : ℝ, 0 < b → ∃ (T : ℝ) (V : ℝ → ComplexModel n → ℝ), 0 < T ∧ T < 1 ∧
      ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ closedBall (0 : ComplexModel n) 1) ∧
      EqOn (V 0) v (closedBall (0 : ComplexModel n) 1) ∧
      (∀ t ∈ Icc 0 T, EqOn (V t) 0 (sphere (0 : ComplexModel n) 1)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ ball (0 : ComplexModel n) 1,
        ContDiffAt ℝ 2 (V t) x ∧ (complexHessian (V t) x).PosDef ∧
        ∃ d, HasDerivAt (fun s => V s x) d t ∧
          (complexHessian (V t) x).det.re = ((1-t)^n*b) * Real.exp d) ∧
      ContDiffOn ℝ ∞ (V T) (closedBall (0 : ComplexModel n) 1)

/-- Identification on the entire cylinder for any supplied classical flow. -/
theorem BoundedSolution.flow_eq (h : BoundedSolution Λ u) (hn : 0 < n)
    (hv : Continuous v) (he : EqOn v u (complexUnitBall n))
    (hb : EqOn v 0 (sphere (0 : ComplexModel n) 1))
    {T : ℝ} (hT : 0 < T) (hT1 : T < 1) {V : ℝ → ComplexModel n → ℝ}
    (hc : ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ closedBall (0 : ComplexModel n) 1))
    (hi : EqOn (V 0) v (closedBall (0 : ComplexModel n) 1))
    (hbV : ∀ t ∈ Icc 0 T, EqOn (V t) 0 (sphere (0 : ComplexModel n) 1))
    (heq : ∀ t ∈ Ioc 0 T, ∀ x ∈ ball (0 : ComplexModel n) 1,
      ContDiffAt ℝ 2 (V t) x ∧ (complexHessian (V t) x).PosDef ∧
      ∃ d, HasDerivAt (fun s => V s x) d t ∧
        (complexHessian (V t) x).det.re = ((1-t)^n * coefficient Λ u) * Real.exp d) :
    ∀ t ∈ Icc 0 T, EqOn (V t) (fun x => (1-t) * v x) (closedBall (0 : ComplexModel n) 1) := by
  apply parabolic_agree hn hT (W := fun t x => (1-t) * v x)
    (D := fun _ x => -v x) (c := fun t => (1-t)^n * coefficient Λ u) _ hc _ _ _ _ _ heq
  · exact ((continuous_const.sub continuous_fst).mul (hv.comp continuous_snd)).continuousOn
  · intro x hx
    simp [hi hx]
  · intro t ht x hx
    simp only [hbV t ht hx, hb hx, Pi.zero_apply, mul_zero]
  · intro t ht
    exact mul_pos (pow_pos (sub_pos.mpr (ht.2.trans_lt hT1)) n) (h.coefficient_pos hn)
  · exact fun _ ht => h.profile hn hv he (ht.2.trans_lt hT1)
  · intro t ht x hx
    refine ⟨hv.neg.continuousAt, ?_⟩
    simpa using (((hasDerivAt_id' t).const_sub (1:ℝ)).mul_const (v x))

/-- If the classical short-time problem is solvable, every bounded weak
solution has a smooth representative on the closed ball, with its original
determinant equation on the interior. -/
theorem BoundedSolution.smooth_of_flow (h : BoundedSolution Λ u) (hn : 0 < n)
    (flow : ShortTimeSmoothing n) :
    ∃ w : ComplexModel n → ℝ, ContDiffOn ℝ ∞ w (closedBall (0 : ComplexModel n) 1) ∧
      EqOn w u (complexUnitBall n) ∧ EqOn w 0 (sphere (0 : ComplexModel n) 1) ∧
      (∀ x ∈ complexUnitBall n, (complexHessian w x).PosDef) ∧
      (∀ x ∈ complexUnitBall n, (complexHessian w x).det.re =
        coefficient Λ u * Real.exp (-w x)) := by
  obtain ⟨_,v,_,hv,hpsh,he,hb,_⟩ := h.exists_global_extension hn
  obtain ⟨T,V,hT,hT1,hc,hi,hbV,heq,hs⟩ :=
    flow v hv hpsh hb _ (h.coefficient_pos hn)
  have heT := h.flow_eq hn hv he hb hT hT1 hc hi hbV heq T ⟨hT.le,le_rfl⟩
  have ha : 0 < 1-T := sub_pos.mpr hT1
  let w := (1-T)⁻¹ • V T
  have hw : ContDiffOn ℝ ∞ w (closedBall (0 : ComplexModel n) 1) :=
    hs.const_smul ((1-T)⁻¹)
  have hwv : EqOn w v (closedBall (0 : ComplexModel n) 1) := by
    intro x hx
    change (1-T)⁻¹ * V T x = v x
    rw [heT hx, inv_mul_cancel_left₀ ha.ne']
  have hwu : EqOn w u (complexUnitBall n) := fun _ hx =>
    (hwv (ball_subset_closedBall hx)).trans (he hx)
  have hwb : EqOn w 0 (sphere (0 : ComplexModel n) 1) :=
    (hwv.mono sphere_subset_closedBall).trans hb
  have hV (x : ComplexModel n) (hx : x ∈ complexUnitBall n) :=
    heq T ⟨hT,le_rfl⟩ x hx
  have hpos (x : ComplexModel n) (hx : x ∈ complexUnitBall n) :
      (complexHessian w x).PosDef := by
    unfold w
    rw [complexHessian_smul (hV x hx).1]
    exact (hV x hx).2.1.smul (show (0:ℂ) < ↑((1-T)⁻¹) by exact_mod_cast inv_pos.mpr ha)
  refine ⟨w, hw, hwu, hwb, hpos, ?_⟩
  have hcw : ContinuousOn w (complexUnitBall n) :=
    hw.continuousOn.mono ball_subset_closedBall
  have hew := h.toBT_of_eqOn hn hcw hwu
  intro x hx
  have h2 : ContDiffAt ℝ 2 w x := (hw.contDiffAt (closedBall_mem_nhds_of_mem hx)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hf : ContinuousAt (fun y => coefficient Λ u * Real.exp (-w y)) x :=
    continuousAt_const.mul (Real.continuous_exp.continuousAt.comp h2.continuousAt.neg)
  have hm : IsLocalMax (fun y => w y - w y) x := by
    simp only [sub_self]
    exact isLocalMax_const
  exact le_antisymm (hew.det_at_min hn hcw hx hf h2 (hpos x hx) hm)
    (hew.det_at_max hn hcw hx hf h2 (hpos x hx) hm)

end PDEWeak
