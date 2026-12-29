import CheegerColding.HoleCover
import CheegerColding.HoleDensity
import CheegerColding.TangentCover
import CheegerColding.RankLayer

/-!
# The projected volume of a null compact chart is zero
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

universe u
variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}
    {w : ℕ → ℝ≥0∞} {j : ℕ} {S : Set Y} {D r : ℝ}

omit [MeasurableSpace Y] [BorelSpace Y] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] in
theorem PointedLimit.regular_tangent (L : PointedLimit o X p)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hz : IsRegularPoint.{0} j z) :
    Nonempty (TangentAt z (0 : EuclideanSpace ℝ (Fin j))) := by
  obtain ⟨T,dT,v,hT,_,⟨A⟩⟩ := L.exists_tangent M hk z
  obtain ⟨e⟩ := hz T v A
  let f := (IsometryEquiv.addRight (e v)).trans e.symm
  have hf : f 0 = v := by change e.symm (0 + e v) = v; simp
  exact ⟨⟨A.scale,A.vanishes,A.limit.relabel f hf⟩⟩

private theorem radius_of_sum {I : Finset ℕ} {s : ℕ → ℝ} {a ε : ℝ}
    (hp : ∀ i ∈ I, 0 < s i) (ha : 0 < a) (hε : ε < 1)
    (h : (∑ i ∈ I, (s i)^j) ≤ ε * a^j) (i : ℕ) (hi : i ∈ I) :
    s i ≤ a := by
  refine (lt_of_pow_lt_pow_left₀ j ha.le ?_).le
  exact (Finset.single_le_sum (f := fun l => (s l)^j)
    (fun l hl => (pow_pos (hp l hl) j).le) hi).trans_lt
    (h.trans_lt (mul_lt_of_lt_one_left (pow_pos ha j) hε))

theorem MeasuredLimit.null_chart_volume [μ.IsOpenPosMeasure]
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    {f : Y → EuclideanSpace ℝ (Fin j)}
    (hS : IsCompact S) (hf : Continuous f) (hD : 0 < D) (hbi : BiLipOn D S f)
    (hr : 0 < r) (hc : S ⊆ controlSet D r f)
    (hreg : ∀ x ∈ S, IsRegularPoint.{0} j x) (hzero : μ S = 0) : volume (f '' S) = 0 := by
  let _ := H.regular
  by_contra hpos
  obtain ⟨x,hx,hd⟩ := chart_density_point hS hf hpos hD
  obtain ⟨A⟩ := L.regular_tangent M hk (hreg x hx)
  obtain ⟨τ,hτ,hcov⟩ := A.cover_bound (EuclideanSpace.basisFun (Fin j) ℝ) hm M hk hw H
    (by norm_num : (0:ℝ) < 1/2)
  let ε := min τ (1/2)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ht : Tendsto (fun i => (A.scale i).val) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ A.vanishes
      (Eventually.of_forall fun i => (A.scale i).property)
  have hl := A.vanishes.const_mul (1/4)
  have hl' := (hl.const_mul (2*D*D)).add hl
  simp only [mul_zero,add_zero] at hl hl'
  obtain ⟨i,hi,hd',hR,hR'⟩ := (hcov.and ((ht.eventually (hd ε he)).and
    ((hl.eventually (gt_mem_nhds hr)).and (hl'.eventually (gt_mem_nhds hr))))).exists
  let R := 1/4 * (A.scale i).val
  have ha := (A.scale i).property
  have hp : 0 < R := mul_pos (by norm_num) ha
  have hμ : ENNReal.ofReal (1/2) * μ (ball x R) < μ (ball x R \ S) := by
    have hhalf : ENNReal.ofReal (1/2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
    rw [measure_sdiff_null hzero]
    exact (ENNReal.mul_lt_mul_left (measure_ball_pos μ x hp).ne'
      measure_ball_lt_top.ne hhalf).trans_eq (one_mul _)
  obtain ⟨T,hT,hcomp,hpT⟩ := (measurableSet_ball.diff hS.measurableSet).exists_lt_isCompact_of_ne_top
    (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne) hμ
  obtain ⟨I,b,s,hs,hp',hs'⟩ := complementary_cover hS hf hbi hc hx hD hR hR' hcomp
    (nonempty_of_measure_ne_zero (bot_le.trans_lt hpT).ne') hT
  have hsum := le_of_mul_le_mul_right (hs'.trans hd') (euclideanUnitBallVolume_pos j)
  have hbound := hi I b s (fun n hn => ⟨hp' n hn,radius_of_sum hp' ha he' hsum n hn⟩)
    (hsum.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos ha j).le))
  exact hpT.not_ge ((measure_mono (subset_inter (hT.trans sdiff_subset) hs)).trans hbound)

end CheegerColding