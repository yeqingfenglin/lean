import PDEWeak.GreenGradient
import PDEWeak.LLZNorm

/-!
# Lemma A.1. Gradient regularity from the Green averaging error

Only the two inequalities on the Green error are needed. The proof
works for a function continuous on the given domain, with no initial
differentiability assumption. We use a continuous extension on a slightly
smaller ball and restrict the averaging radii so that all averages there
remain unchanged. The constants are uniform in the centre and the function.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
open Metric Set MeasureTheory InteriorCMA
open scoped Topology ContDiff ENNReal
noncomputable section
namespace PDEWeak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a r R t₀ : ℝ}

/-- Agreement on the averaging ball suffices even if the two functions
have no regularity outside that ball. -/
private theorem green_on_ball {u v : E → ℝ} {x : E} {t : ℝ}
    (ht : 0 < t) (he : EqOn v u (closedBall x t)) :
    green v t x = green u t x := by
  unfold green
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.le] at hs
  dsimp only [ballMean]
  rw [setAverage_eq,setAverage_eq]
  congr 2
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  apply he
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_right hs.1 (mem_closedBall_zero_iff.mp hz)).trans hs.2

/-- Lemma A.1 with a prescribed bound M on the outer ball. In particular,
subharmonicity is not needed separately once the lower bound on the
averaging error is given. -/
theorem lemma_A_1 (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r) (hrR : r < R)
    (ht₀ : 0 < t₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (o : E) (u : E → ℝ) (M K : ℝ),
      0 ≤ M → 0 ≤ K → ball o R ⊆ Ω → ContinuousOn u Ω →
      (∀ x ∈ ball o R, |u x| ≤ M) →
      (∀ x ∈ ball o R, ∀ t : ℝ, 0 < t → t < t₀ →
        0 ≤ green u t x - u x ∧ green u t x - u x ≤ K*t^(1+a)) →
      ContDiffOn ℝ 1 u (ball o r) ∧
        c1HolderNorm u (ball o r) a ≤ ENNReal.ofReal (C*(M+K)) := by
  obtain ⟨s,hrs,hsR⟩ := exists_between hrR
  obtain ⟨b,hsb,hbR⟩ := exists_between hsR
  obtain ⟨D,hD,hgrad⟩ := GreenGradient.green_gradient_uniform (E := E) ha ha1 hr hrs
    (lt_min ht₀ (sub_pos.mpr hsb))
  refine ⟨1+2*D,by positivity,?_⟩
  intro Ω o u M K hM hK hΩ hu hub herr
  have hi : closedBall o b ⊆ ball o R := closedBall_subset_ball hbR
  have hc := continuousOn_iff_continuous_domRestrict.mp (hu.mono (hi.trans hΩ))
  obtain ⟨v,hv⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall ⟨_,hc⟩
  have he : EqOn v u (closedBall o b) :=
    fun x hx => DFunLike.congr_fun hv ⟨x,hx⟩
  have hsub : ball o s ⊆ closedBall o b :=
    (ball_subset_ball hsb.le).trans ball_subset_closedBall
  have hbound (x : E) (hx : x ∈ ball o s) : |v x| ≤ M := by
    rw [he (hsub hx)]
    exact hub x (hi (hsub hx))
  have hgreen (x : E) (hx : x ∈ ball o s) (t : ℝ) (ht : 0 < t)
      (ht' : t < min t₀ (b-s)) : |green v t x - v x| ≤ K*t^(1+a) := by
    have hsmall : closedBall x t ⊆ closedBall o b := by
      intro z hz
      apply mem_closedBall.mpr
      linarith [dist_triangle z x o,mem_ball.mp hx,mem_closedBall.mp hz,(lt_min_iff.mp ht').2]
    obtain ⟨hn,hb⟩ := herr x (hi (hsub hx)) t ht (lt_min_iff.mp ht').1
    rwa [green_on_ball ht (he.mono hsmall),he (hsub hx),abs_of_nonneg hn]
  obtain ⟨hg,hd⟩ := hgrad o v M K hM hK v.continuous hbound hgreen
  have he' := he.mono ((ball_subset_ball hrs.le).trans hsub)
  have heq (x : E) (hx : x ∈ ball o r) : ⇑v =ᶠ[𝓝 x] u :=
    he'.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)
  have hA : 0 ≤ D*(M+K) := by positivity
  have hh : holderSeminormOn (fderiv ℝ u) (ball o r) a ≤ ENNReal.ofReal (D*(M+K)) := by
    apply (holderSeminormOn_le_iff ha.le hA).mpr
    intro x hx y hy
    rw [← (heq y hy).fderiv_eq,← (heq x hx).fderiv_eq]
    exact hg.holder x hx y hy
  constructor
  · rw [← zero_add (1:ℕ∞ω),contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun x hx => ((hg.diff x hx).congr_of_eventuallyEq (heq x hx).symm).differentiableWithinAt,
      by simp,contDiffOn_zero.mpr ((holderSeminormOn_le_iff_holderOnWith.mp hh).continuousOn
        (Real.toNNReal_pos.mpr ha))⟩
  have hsize : supNormOn u (ball o r) ≤ ENNReal.ofReal M := by
    apply (supNormOn_le_iff hM).mpr
    intro x hx
    rw [Real.norm_eq_abs]
    exact hub x (ball_subset_ball hrR.le hx)
  have hder : supNormOn (fderiv ℝ u) (ball o r) ≤ ENNReal.ofReal (D*(M+K)) := by
    apply (supNormOn_le_iff hA).mpr
    intro x hx
    rw [← (heq x hx).fderiv_eq]
    exact hd x hx
  apply (add_le_add (add_le_add hsize hder) hh).trans
  rw [← ENNReal.ofReal_add hM hA,← ENNReal.ofReal_add (add_nonneg hM hA) hA]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The version with the actual supremum on the open ball. Compact
containment ensures this supremum is finite. -/
theorem lemma_A_1_sup (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r) (hrR : r < R)
    (ht₀ : 0 < t₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (o : E) (u : E → ℝ) (K : ℝ),
      0 ≤ K → closedBall o R ⊆ Ω → ContinuousOn u Ω →
      (∀ x ∈ ball o R, ∀ t : ℝ, 0 < t → t < t₀ →
        0 ≤ green u t x - u x ∧ green u t x - u x ≤ K*t^(1+a)) →
      ContDiffOn ℝ 1 u (ball o r) ∧
        c1HolderNorm u (ball o r) a ≤ ENNReal.ofReal
          (C*((supNormOn u (ball o R)).toReal+K)) := by
  obtain ⟨C,hC,h⟩ := lemma_A_1 (E := E) ha ha1 hr hrR ht₀
  refine ⟨C,hC,?_⟩
  intro Ω o u K hK hi hu herr
  obtain ⟨B,hB⟩ := (isCompact_closedBall o R).exists_bound_of_continuousOn (hu.mono hi)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB o (mem_closedBall_self (hr.trans hrR).le))
  have hsup : supNormOn u (ball o R) ≠ ⊤ :=
    (((supNormOn_le_iff hB0).mpr
      (fun x hx => hB x (ball_subset_closedBall hx))).trans_lt ENNReal.ofReal_lt_top).ne
  refine h Ω o u _ K ENNReal.toReal_nonneg hK (ball_subset_closedBall.trans hi) hu ?_ herr
  intro x hx
  rw [← Real.norm_eq_abs]
  exact (supNormOn_le_iff ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal hsup).ge x hx

end PDEWeak
