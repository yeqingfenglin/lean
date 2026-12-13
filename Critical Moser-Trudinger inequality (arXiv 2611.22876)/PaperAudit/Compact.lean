import PolarBase
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Analysis.Calculus.MeanValue

/-! Compactness of approximating tests. We keep the energy bound on the
smooth approximants. No differentiability of the limit is required. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open KEBall Set Filter Metric Topology
noncomputable section
namespace PaperAudit

abbrev DiscMap := C(E 1, ℝ)

def tests (L B : ℝ) : Set DiscMap := {w | GoodTest L B w}
def limits (L B : ℝ) : Set DiscMap := closure (tests L B)

variable {L B : ℝ}

theorem test_lip {w : E 1 → ℝ} (h : GoodTest L B w) : LipschitzWith L.toNNReal w := by
  apply lipschitzWith_of_nnnorm_fderiv_le (h.smooth.differentiable one_ne_zero)
  intro x
  exact show ‖fderiv ℝ w x‖ ≤ (L.toNNReal : ℝ) from
    (h.bound x).trans (Real.le_coe_toNNReal L)

theorem limits_compact (L B : ℝ) : IsCompact (limits L B) := by
  letI : T2Space (UniformOnFun (E 1) ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering
      (eq_univ_iff_forall.mpr (fun x => mem_sUnion_of_mem (mem_singleton x) isCompact_singleton))
  have h := ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact
    (α := E 1) (β := ℝ)
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun w : DiscMap => (w : E 1 → ℝ)) (𝔖 := {K | IsCompact K})
    (fun K hK => hK) h.isClosedEmbedding ?_ ?_
  · intro K _
    exact (LipschitzWith.uniformEquicontinuous
      (fun w : tests L B => (w.val : E 1 → ℝ)) L.toNNReal
      (fun w => test_lip w.property)).equicontinuous.equicontinuousOn K
  · intro K _ x _
    obtain ⟨z,hz⟩ := exists_norm_eq (E 1) (zero_le_one : (0:ℝ) ≤ 1)
    refine ⟨closedBall (0:ℝ) (L.toNNReal * dist x z), isCompact_closedBall _ _, ?_⟩
    intro w hw
    have hw' : GoodTest L B w := hw
    have hb := (test_lip hw').dist_le_mul x z
    rw [hw'.outside z hz.ge] at hb
    exact hb

theorem limits_outside {w : DiscMap} (h : w ∈ limits L B)
    (x : E 1) (hx : 1 ≤ ‖x‖) : w x = 0 := by
  exact closure_minimal (s := tests L B) (t := {w : DiscMap | w x = 0})
    (fun v hv => (show GoodTest L B v from hv).outside x hx)
    (isClosed_eq (continuous_eval_const x) continuous_const) h

theorem approx_on_disc {w : DiscMap} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v : DiscMap in 𝓝 w, ∀ x ∈ closedUnitBall 1, |w x - v x| < ε := by
  have hU := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (show Tendsto (fun v : DiscMap => v) (𝓝 w) (𝓝 w) from tendsto_id) (closedUnitBall 1) (isCompact_closedBall _ _)
  simpa only [id_eq, Real.dist_eq] using Metric.tendstoUniformlyOn_iff.mp hU ε hε

theorem limits_pol {w : DiscMap} (h : w ∈ limits L B) {e : E 1} {t : ℝ}
    (step : ∀ f : E 1 → ℝ, GoodTest L B f → ∀ ε : ℝ, 0 < ε →
      ∃ v, GoodTest L B v ∧ ∀ x, |v x - pol e t f x| ≤ ε) :
    ∃ v ∈ limits L B, ∀ x, v x = pol e t w x := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (show w ∈ closure (tests L B) from h)
  have hstep (j : ℕ) : ∃ v ∈ tests L B,
      ∀ x, |v x - pol e t (f j) x| ≤ 1 / ((j:ℝ)+1) := by
    obtain ⟨v,hv,ha⟩ := step (f j) (hf j) _ (by positivity : 0 < 1 / ((j:ℝ)+1))
    exact ⟨⟨v,hv.smooth.continuous⟩,hv,ha⟩
  choose v hv ha using hstep
  obtain ⟨g,hg,σ,hσ,hlim⟩ := (limits_compact L B).tendsto_subseq
    (fun j => subset_closure (hv j) : ∀ j, v j ∈ limits L B)
  refine ⟨g,hg,?_⟩
  intro x
  have hF (y : E 1) : Tendsto (fun j => f (σ j) y) atTop (𝓝 (w y)) :=
    ((continuous_eval_const y).tendsto w).comp (ht.comp hσ.tendsto_atTop)
  have hG : Tendsto (fun j => v (σ j) x) atTop (𝓝 (g x)) :=
    ((continuous_eval_const x).tendsto g).comp hlim
  have hP : Tendsto (fun j => pol e t (f (σ j)) x) atTop (𝓝 (pol e t w x)) := by
    unfold pol
    split_ifs
    · exact (hF x).max (hF _)
    · exact (hF x).min (hF _)
  have hle := le_of_tendsto_of_tendsto' (hG.sub hP).abs
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop) (fun j => ha (σ j) x)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

end PaperAudit
