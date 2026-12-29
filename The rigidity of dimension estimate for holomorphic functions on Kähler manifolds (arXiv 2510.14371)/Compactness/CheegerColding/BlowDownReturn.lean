import CheegerColding.BlowDownPointed
import CheegerColding.MeasuredLimit
import CheegerColding.RescaledSlopes

/-!
# Transport of renormalized tests to the original manifold

The support of a fixed test is separated from the boundary of the
comparison ball. Consequently the growing domain used in a Borel
return system can be replaced by that one ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

universe u
variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {m : ℕ}

/-- The volume weight from the homothety cancels upon normalization. -/
theorem scaled_normalized (M : RicciModel m 0 X) (r : Ioi (0 : ℝ)) :
    ∃ (W : Type u) (_ : MetricSpace W) (_ : MeasurableSpace W) (_ : BorelSpace W)
        (N : RicciModel m 0 W) (e : X ≃ W), Measurable e ∧
        (∀ a b, dist (e a) (e b) = dist a b / r.val) ∧
        ∀ x, N.normalizedVolume (e x) = Measure.map e
          ((M.volume (ball x r.val))⁻¹ • M.volume) := by
  obtain ⟨W,d,b,hB,N,e,he,hv⟩ := M.exists_set_rescaling r
  let _ : MetricSpace W := d
  let _ : MeasurableSpace W := b
  let _ : BorelSpace W := hB
  have hL : LipschitzWith (r.val⁻¹).toNNReal e := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [he,Real.coe_toNNReal _ (inv_pos.mpr r.property).le,div_eq_inv_mul]
  have hm := hL.continuous.measurable
  let P : ℝ → Prop := fun k => ∃ N : RicciModel m k W, ∀ x, N.normalizedVolume (e x) =
    Measure.map e ((M.volume (ball x r.val))⁻¹ • M.volume)
  have h : P (0 * r.val) := by
    refine ⟨N,fun x => ?_⟩
    ext S hS
    have h₁ : ENNReal.ofReal (r.val⁻¹)^(m+1) ≠ 0 :=
      pow_ne_zero _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr r.property)).ne'
    have h₂ : ENNReal.ofReal (r.val⁻¹)^(m+1) ≠ ⊤ :=
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    rw [RicciModel.normalizedVolume,Measure.smul_apply,smul_eq_mul,hv,hv,
      preimage_scaled_ball r.property he,one_mul,Measure.map_apply hm hS,Measure.smul_apply,
      smul_eq_mul,← ENNReal.div_eq_inv_mul,← ENNReal.div_eq_inv_mul,
      ENNReal.mul_div_mul_left _ _ h₁ h₂]
  rw [zero_mul] at h
  obtain ⟨N',hv'⟩ := h
  exact ⟨W,d,b,hB,N',e,hm,he,hv'⟩

section Return

variable {Z : Type*} [MetricSpace Z] [ProperSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {o : Z} {W : ℕ → Type*} [∀ i, MetricSpace (W i)]
    [∀ i, MeasurableSpace (W i)] [∀ i, BorelSpace (W i)] {p : ∀ i, W i}
    {L : PointedLimit o W p}

omit [MeasurableSpace Z] [BorelSpace Z] in
theorem support_margin {G : Z → ℝ} {R : ℝ} (hs : tsupport G ⊆ ball o R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ tsupport G, dist z o + δ < R := by
  have hc : IsCompact (tsupport G) :=
    (isCompact_closedBall o R).of_isClosed_subset (isClosed_tsupport _) (hs.trans ball_subset_closedBall)
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ tsupport G, dist z o + t < R := by
    apply hc.eventually_forall_of_forall_eventually
    intro z hz
    have hh : Continuous (fun w : ℝ × Z => dist w.2 o + w.1) := by fun_prop
    exact (hh.tendsto (0,z)).eventually (gt_mem_nhds (by simpa using mem_ball.mp (hs hz)))
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists

theorem push_integral_eq (A : L.BorelInverse) (ν : ∀ i, Measure (W i))
    {R : ℝ} {G : Z → ℝ} (hG : Continuous G) (hs : tsupport G ⊆ ball o R) :
    ∀ᶠ i in atTop, (∫ z, G z ∂A.push ν i) = ∫ y in ball (p i) R, G (A.pull i y) ∂ν i := by
  obtain ⟨δ,hδ,h⟩ := support_margin hs
  filter_upwards [A.grows.eventually (eventually_ge_atTop R),A.tracks 1 zero_lt_one δ hδ]
    with i hi ht
  rw [PointedLimit.BorelInverse.push,integral_map (A.measurable i).aemeasurable
    hG.aestronglyMeasurable,← integral_indicator measurableSet_closedBall,
    ← integral_indicator measurableSet_ball]
  congr 1
  ext y
  by_cases hy : y ∈ ball (p i) R
  · rw [indicator_of_mem (ball_subset_closedBall (ball_subset_ball hi hy)),indicator_of_mem hy]
  rw [indicator_of_notMem hy]
  by_cases hy' : y ∈ closedBall (p i) (A.radius i)
  · rw [indicator_of_mem hy']
    by_contra! hn
    have hm : A.pull i y ∈ tsupport G := subset_closure hn
    have hd := ht y hy' o (mem_closedBall_self zero_le_one)
    rw [L.base] at hd
    exact hy (mem_ball.mpr (by linarith only [(abs_le.mp hd).1,h _ hm]))
  · rw [indicator_of_notMem hy']

end Return

end CheegerColding.BlowDown
