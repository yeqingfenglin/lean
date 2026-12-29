import CheegerColding.LimitContraction
import CheegerColding.BlowDownBasic
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Translation invariance of Euclidean limits of renormalized volume

On a strictly convex normed space, contractions with centers going
to infinity converge to translations. Applying compact radial comparison
at these centers identifies the limiting measure even in lower dimension.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.Regular] {n : ℕ}

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem radial_translation {S : Set E} {t : ℝ} (ht : t < 1) (v : E) :
    radialImage ((1-t)⁻¹ • v) t S ⊆ (fun x => v + t • x) '' S := by
  rintro y ⟨x,hx,hxy,hyp⟩
  let p := (1-t)⁻¹ • v
  have h : y = AffineMap.lineMap p x t := by
    apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
    · rw [dist_comm p y,dist_comm p x]
      exact hyp
    · rw [dist_comm y x,dist_comm p x]
      exact hxy
  refine ⟨x,hx,?_⟩
  rw [h,AffineMap.lineMap_apply_module]
  dsimp only [p]
  rw [smul_inv_smul₀ (sub_ne_zero.mpr ht.ne')]

/-- At zero curvature a compact set cannot lose mass under translation. -/
theorem compact_translate_le (h : CompactRadialComparison n 0 μ) (v : E)
    {S : Set E} (hS : IsCompact S) : μ.real S ≤ μ.real ((v + ·) '' S) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hc : IsCompact ((v + ·) '' S) := hS.image (continuous_const.add continuous_id)
  obtain ⟨U,hU,hs,hc',hl⟩ := compact_neighborhood_measure (μ := μ) hc hε
  have he : ∀ᶠ t : ℝ in 𝓝 1, ∀ x ∈ S, v + t • x ∈ U := by
    apply hS.eventually_forall_of_forall_eventually
    intro x hx
    have hp : Continuous (fun w : ℝ × E => v + w.1 • w.2) := by fun_prop
    exact (hp.tendsto (1,x)).eventually (hU.mem_nhds (by simp only [one_smul]; exact hs ⟨x,hx,rfl⟩))
  have ht : Tendsto (fun t : ℝ => (t^n)⁻¹ * μ.real (closure U)) (𝓝[<] 1)
      (𝓝 (μ.real (closure U))) := by
    have h₁ : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [one_pow,inv_one,one_mul] using
      ((h₁.pow n).inv₀ (by simp)).mul_const (μ.real (closure U))
  refine le_trans (ge_of_tendsto ht ?_) hl
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with t hi ht₁ ht₀
  let p := (1-t)⁻¹ • v
  obtain ⟨R,hR,hsub⟩ := hS.isBounded.subset_ball_lt 0 p
  have h₁ := h p hR ht₀ (mem_Iio.mp ht₁).le hS hsub
  simp only [contractionFactor,zero_mul,Real.exp_zero,one_pow,one_mul] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ hc'.measure_lt_top.ne)
    (by positivity))
  exact (radial_translation (mem_Iio.mp ht₁) v).trans
    (image_subset_iff.mpr fun x hx => subset_closure (hi x hx))

theorem invariant_of_radial (h : CompactRadialComparison n 0 μ) : μ.IsAddLeftInvariant := by
  have hle (v : E) {S : Set E} (hS : MeasurableSet S) : μ S ≤ μ ((v + ·) ⁻¹' S) := by
    rw [hS.measure_eq_iSup_isCompact μ]
    refine iSup_le fun K => iSup_le fun hK => iSup_le fun hk => ?_
    have hsub : ((-v + ·) '' K) ⊆ (v + ·) ⁻¹' S := by
      rintro _ ⟨x,hx,rfl⟩
      simpa only [mem_preimage,add_neg_cancel_left] using hK hx
    refine le_trans ?_ (measure_mono hsub)
    have hc := hk.image (continuous_const.add continuous_id : Continuous (-v + ·))
    exact (ENNReal.toReal_le_toReal hk.measure_lt_top.ne hc.measure_lt_top.ne).mp
      (compact_translate_le h (-v) hk)
  constructor
  intro v
  ext S hS
  have hv : Measurable (v + ·) := measurable_const.add measurable_id
  rw [Measure.map_apply hv hS]
  refine le_antisymm ?_ (hle v hS)
  refine (hle (-v) (hS.preimage hv)).trans (measure_mono ?_)
  intro x hx
  simpa only [mem_preimage,add_neg_cancel_left] using hx

/-- Normalization at a single ball removes the Haar scalar. -/
theorem normalized_euclidean {j : ℕ} {ν : Measure (Flat j)} [ν.Regular]
    (h : CompactRadialComparison n 0 ν) (h₁ : ν (ball 0 1) = 1) :
    ν = (volume (ball (0 : Flat j) 1))⁻¹ • volume := by
  let _ := invariant_of_radial h
  have he := Measure.isAddLeftInvariant_eq_smul_of_regular ν volume
  rw [← Measure.coe_nnreal_smul] at he
  rw [he,Measure.smul_apply,smul_eq_mul] at h₁
  have hn : volume (ball (0 : Flat j) 1) ≠ 0 :=
    isOpen_ball.measure_ne_zero _ (nonempty_ball.mpr zero_lt_one)
  have ht : volume (ball (0 : Flat j) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hcoeff := congrArg (fun x : ℝ≥0∞ => x * (volume (ball (0 : Flat j) 1))⁻¹) h₁
  simp only [mul_assoc,ENNReal.mul_inv_cancel hn ht,mul_one,one_mul] at hcoeff
  rw [he,hcoeff]

end CheegerColding.BlowDown
