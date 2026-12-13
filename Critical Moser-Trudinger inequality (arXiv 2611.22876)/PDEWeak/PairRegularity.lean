import PDEWeak.PairBoundary
import KEBall.MoserTrudingerGibbsClosedC2
import KEBall.DirichletCompactness
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# Closed-ball regularity for limits of smooth Gibbs pairs

The argument adapts the KE-ball modules MoserTrudingerGibbsInteriorLimit,
MoserTrudingerGibbsHessianHolderLimit and MoserTrudingerGibbsClosedC2
(Apache 2.0). The common limit of the input and output determines the
density, without any appeal to entropy convergence.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1200000

open Filter MeasureTheory Metric Set KEBall KEBall.MoserTrudinger
open scoped ComplexOrder ContDiff NNReal Topology

namespace PDEWeak

variable {n : ℕ}
local notation "ν[" n "]" => Measure.restrict (volume0 n) (unitBall n)

/-- Compactness of the output gradients and identification of their limit. -/
private theorem output_compact (hn : 0 < n) {G H : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H)
    {v : ℕ → E n → ℝ} (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hz : ∀ j x, x ∈ unitSphere n → v j x = 0)
    (hg : ∀ j x, x ∈ closedUnitBall n → ‖fderiv ℝ (v j) x‖ ≤ G)
    (hh : ∀ j x, x ∈ closedUnitBall n → ‖realHessian (v j) x‖ ≤ H)
    {w : E n → ℝ} (hu : TendstoUniformlyOn v w atTop (closedUnitBall n)) :
    ∃ (ι : ℕ → ℕ) (Dw : E n → E n →L[ℝ] ℝ), StrictMono ι ∧
      TendstoUniformlyOn (fun j => v (ι j)) w atTop (closedUnitBall n) ∧
      TendstoUniformlyOn (fun j => fderiv ℝ (v (ι j))) Dw atTop (closedUnitBall n) ∧
      (∀ x ∈ unitBall n, HasFDerivAt w (Dw x) x) ∧
      LipschitzOnWith ⟨H, hH⟩ Dw (closedUnitBall n) := by
  let : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_E]; omega)
  obtain ⟨z, hzS⟩ := NormedSpace.sphere_nonempty (x := (0 : E n)) (r := 1).mpr zero_le_one
  have hzC : z ∈ closedUnitBall n := sphere_subset_closedBall hzS
  have hAmp (j : ℕ) (x : E n) (hx : x ∈ closedUnitBall n) : ‖v j x‖ ≤ G * 2 := by
    have hLip : LipschitzOnWith ⟨G, hG⟩ (v j) (closedUnitBall n) := by
      apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) _ _ (convex_closedBall (0 : E n) 1)
      · exact fun y _ => (hv j).differentiable (by simp) y
      · intro y hy
        exact_mod_cast hg j y hy
    have hdist : dist x z ≤ 2 := by
      have h := dist_triangle_right x z 0
      linarith [mem_closedBall.mp hx, mem_closedBall.mp hzC]
    have h := hLip.dist_le_mul x hx z hzC
    rw [hz j z hzS, dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdist hG)
  have hDiag (j : ℕ) (x : E n) (hx : x ∈ closedUnitBall n) (a : E n) (ha : ‖a‖ = 1) :
      |realHessian (v j) x a a| ≤ H := by
    have h := (realHessian (v j) x a).le_opNorm a
    have h' := (realHessian (v j) x).le_opNorm a
    rw [ha, mul_one, Real.norm_eq_abs] at h
    rw [ha, mul_one] at h'
    exact h.trans (h'.trans (hh j x hx))
  obtain ⟨ι, _, Dw, hι, _, hDU, _, hLip⟩ :=
    exists_subseq_dirichlet_C1_of_uniform_hessian (u := v)
      (K := ⟨G, hG⟩) (D := ⟨H, hH⟩)
      (fun j => ⟨univ, isOpen_univ, subset_univ _, (hv j).contDiffOn⟩) hAmp hg hDiag
  have hU : TendstoUniformlyOn (fun j => v (ι j)) w atTop (closedUnitBall n) := by
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    exact fun ε hε => hι.tendsto_atTop.eventually (hu ε hε)
  refine ⟨ι, Dw, hι, hU, hDU, ?_, hLip⟩
  intro x hx
  exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hDU.mono ball_subset_closedBall)
    (fun j y _ => ((hv (ι j)).differentiable (by simp) y).hasFDerivAt)
    (fun y hy => hU.tendsto_at (ball_subset_closedBall hy)) hx

private theorem pair_hessian_limit {v : ℕ → E n → ℝ} {w : E n → ℝ}
    {Dw : E n → E n →L[ℝ] ℝ} {α K H : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hNorm : ∀ j x, x ∈ closedUnitBall n → ‖realHessian (v j) x‖ ≤ H)
    (hHolder : ∀ j (p : E n) (R : ℝ), 0 < R → R ≤ 1 → closedBall p (2 * R) ⊆ unitBall n →
      ∀ x ∈ ball p (R / 2), ∀ y ∈ ball p (R / 2),
        ‖realHessian (v j) x - realHessian (v j) y‖ ≤ (K * (8 / R : ℝ) ^ α) * ‖x - y‖ ^ α)
    (hU : TendstoUniformlyOn v w atTop (closedUnitBall n))
    (hDU : TendstoUniformlyOn (fun j => fderiv ℝ (v j)) Dw atTop (closedUnitBall n)) :
    ∃ β M : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 ≤ M ∧
      ∀ (p : E n) (R : ℝ), 0 < R → R ≤ 1 → closedBall p (2 * R) ⊆ unitBall n →
        ∀ x ∈ ball p (R / 2), ∀ y ∈ ball p (R / 2),
          ‖realHessian w x - realHessian w y‖ ≤ (M * (4 / R : ℝ) ^ β) * ‖x - y‖ ^ β := by
  refine ⟨α, K * (2 : ℝ) ^ α, hα, hα1, by positivity, ?_⟩
  intro p R hR hR1 hBall
  have hSub : ball p (R / 2) ⊆ closedUnitBall n :=
    ((ball_subset_ball (by linarith : R / 2 ≤ 2 * R)).trans ball_subset_closedBall).trans
      (hBall.trans ball_subset_closedBall)
  let β : ℝ≥0 := ⟨α, hα.le⟩
  let KL : ℝ≥0 := ⟨K * (8 / R : ℝ) ^ α, by positivity⟩
  have hβ : 0 < β := hα
  have hMod (j : ℕ) : HolderOnWith KL β (fderiv ℝ (fderiv ℝ (v j))) (ball p (R / 2)) :=
    dirichlet_holderOnWith_of_norm_bound (by positivity) hα.le (hHolder j p R hR hR1 hBall)
  have hLim := hessian_holder_of_uniform_firstJet_limit_on_ball
    hv (N := (⟨H, hH⟩ : ℝ≥0)) hβ (hU.mono hSub) (hDU.mono hSub)
    (fun j x hx => hNorm j x (hSub hx)) hMod
  intro x hx y hy
  have h := hLim.dist_le hx hy
  simp only [dist_eq_norm] at h
  change ‖realHessian w x - realHessian w y‖ ≤
    (K * (8 / R : ℝ) ^ α) * ‖x - y‖ ^ α at h
  have he : (8 / R : ℝ) ^ α = (2 : ℝ) ^ α * (4 / R : ℝ) ^ α := by
    rw [show (8 / R : ℝ) = 2 * (4 / R) by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 4 / R)]
  exact h.trans_eq (by rw [he]; ring)

/-- Closed-ball C² regularity and an interior Hölder exponent for the common
limit. The approximating inputs and outputs need not be consecutive iterates. -/
theorem closed_two_of_pairs (hn : 2 ≤ n) {γ B D G H : ℝ} (hγ : 0 < γ)
    (hD : 0 < D) (hG : 0 ≤ G) (hH : 0 ≤ H) {q v : ℕ → E n → ℝ}
    (hq : ∀ j, ContDiff ℝ ∞ (q j)) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hz : ∀ j x, x ∈ unitSphere n → v j x = 0)
    (hp : ∀ j x, x ∈ unitBall n → (complexHessian (v j) x).PosDef)
    (he : ∀ j x, x ∈ unitBall n → (complexHessian (v j) x).det.re = gibbsDensity γ (q j) x)
    (hb : ∀ j x, x ∈ closedUnitBall n → -B ≤ q j x ∧ q j x ≤ 0)
    (ht : ∀ j x, x ∈ closedUnitBall n → (complexHessian (v j) x).trace.re ≤ D)
    (hgq : ∀ j x, x ∈ closedUnitBall n → ‖fderiv ℝ (q j) x‖ ≤ G)
    (hgv : ∀ j x, x ∈ closedUnitBall n → ‖fderiv ℝ (v j) x‖ ≤ G)
    (hhq : ∀ j x, x ∈ closedUnitBall n → ‖realHessian (q j) x‖ ≤ H)
    (hhv : ∀ j x, x ∈ closedUnitBall n → ‖realHessian (v j) x‖ ≤ H)
    {w : E n → ℝ} (hw : ContinuousOn w (closedUnitBall n))
    (hu : TendstoUniformlyOn v w atTop (closedUnitBall n))
    (hqu : TendstoUniformlyOn q w atTop (closedUnitBall n)) :
    ContDiffOn ℝ 2 w (closedUnitBall n) ∧
      ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ ∀ x ∈ unitBall n, HasDirichletHolderAt 2 α w x := by
  have hn0 : 0 < n := by omega
  have f : PairFamily γ B D q v := ⟨hq, hv, hp, he, hb, ht⟩
  obtain ⟨ι, Dw, hι, hU, hDU, hDw, hLip⟩ := output_compact hn0 hG hH hv hz hgv hhv hu
  have hDcl (x : E n) (hx : x ∈ closedUnitBall n) :=
    hasFDerivWithinAt_dirichlet_closedBall hw hLip.continuousOn hDw hx
  have hw0 (x : E n) (hx : x ∈ unitSphere n) : w x = 0 := by
    apply tendsto_nhds_unique (hu.tendsto_at (sphere_subset_closedBall hx))
    exact tendsto_const_nhds.congr (fun j => (hz j x hx).symm)
  have hPower := f.rotation_limit hn hγ.le hD hG hz hgq (ι := ι) hDU
  obtain ⟨α, K, hα, hα1, hK, hHolder⟩ := f.hessian_holder hn hγ.le hD hG hH hgq hhq hhv
  have hPass := pair_hessian_limit hα hα1 hK hH (fun j => hv (ι j))
    (fun j => hhv (ι j)) (fun j => hHolder (ι j)) hU hDU
  let β : ℝ≥0 := ⟨α, hα.le⟩
  have hβ : 0 < β := hα
  have hβ1 : β ≤ 1 := hα1
  have hLocal (p : E n) (hp : p ∈ unitBall n) :
      ∃ r : ℝ, 0 < r ∧ closedBall p r ⊆ unitBall n ∧ ∃ C : ℝ≥0, ∀ j,
        (∀ x ∈ closedBall p r, ‖fderiv ℝ (fderiv ℝ (v (ι j))) x‖ ≤ C) ∧
        HolderOnWith C β (fderiv ℝ (fderiv ℝ (v (ι j)))) (closedBall p r) := by
    have hpN : ‖p‖ < 1 := mem_ball_zero_iff.mp hp
    let R : ℝ := (1 - ‖p‖) / 4
    have hR : 0 < R := by dsimp [R]; positivity
    have hR1 : R ≤ 1 := by dsimp [R]; linarith [norm_nonneg p]
    have hBall : closedBall p (2 * R) ⊆ unitBall n := by
      intro x hx
      apply mem_ball_zero_iff.mpr
      have hdist : ‖x - p‖ ≤ 2 * R := by simpa only [dist_eq_norm] using mem_closedBall.mp hx
      have hnorm := norm_le_norm_sub_add x p
      dsimp [R] at hdist
      linarith
    have hSmall : closedBall p (R / 4) ⊆ ball p (R / 2) := closedBall_subset_ball (by linarith)
    have hSub : closedBall p (R / 4) ⊆ unitBall n :=
      (closedBall_subset_closedBall (by linarith : R / 4 ≤ 2 * R)).trans hBall
    let KL : ℝ≥0 := ⟨K * (8 / R : ℝ) ^ α, by positivity⟩
    refine ⟨R / 4, by positivity, hSub, max ⟨H, hH⟩ KL, ?_⟩
    intro j
    have hMod : HolderOnWith KL β (fderiv ℝ (fderiv ℝ (v (ι j)))) (ball p (R / 2)) :=
      dirichlet_holderOnWith_of_norm_bound (by positivity) hα.le (hHolder (ι j) p R hR hR1 hBall)
    refine ⟨?_, (hMod.mono hSmall).mono_const (le_max_right _ _)⟩
    intro x hx
    exact (hhv (ι j) x (ball_subset_closedBall (hSub hx))).trans (le_max_left _ _)
  have hAM (j : ℕ) : AEMeasurable (q (ι j)) ν[n] := (hq (ι j)).continuous.aemeasurable
  have hWM : AEMeasurable w ν[n] := (hw.mono ball_subset_closedBall).aemeasurable measurableSet_ball
  have hAB (j : ℕ) : ∀ᵐ x ∂ν[n], q (ι j) x ∈ Icc (-B) 0 := by
    filter_upwards [ae_restrict_mem (μ := volume0 n) measurableSet_ball] with x hx
    exact hb (ι j) x (ball_subset_closedBall hx)
  have hAL : ∀ᵐ x ∂ν[n], Tendsto (fun j => q (ι j) x) atTop (𝓝 (w x)) := by
    filter_upwards [ae_restrict_mem (μ := volume0 n) measurableSet_ball] with x hx
    exact (hqu.tendsto_at (ball_subset_closedBall hx)).comp hι.tendsto_atTop
  obtain ⟨hZW, _, _, hDL⟩ := gibbsDensity_tendsto_of_ae_of_bounded hn0 hγ.le hAM hWM hAB hAL
  have hfC : ContinuousOn (gibbsDensity γ w) (closedUnitBall n) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hw)).div_const _
  have hfPos (x : E n) (_hx : x ∈ closedUnitBall n) : 0 < gibbsDensity γ w x :=
    div_pos (Real.exp_pos _) (zero_lt_one.trans_le hZW)
  obtain ⟨hw2, hwHolder, hwPos, hwEq⟩ :=
    interior_classical_limit_of_uniform_firstJet_and_local_hessian_holder
      (fun j => hv (ι j)) hβ hU hDU hLocal (hfC.mono ball_subset_closedBall)
      (fun x hx => hfPos x (ball_subset_closedBall hx)) (fun j => hp (ι j))
      (fun j => he (ι j)) hDL
  refine ⟨contDiffOn_two_dirichlet_of_rotation_boundary_power hn0 hw hw2 hDcl hDw hLip
    hw0 hPass hPower hfC hfPos hwPos hwEq, β / 2, by positivity, (half_lt_self hβ).trans_le hβ1, ?_⟩
  intro x hx
  obtain ⟨r, hr, hC, hMod⟩ := hwHolder x hx
  exact ⟨r, hr, hC, HolderOnWith.exists_holderOnWith_of_le hMod (half_lt_self hβ).le
    Metric.isBounded_ball⟩

end PDEWeak
