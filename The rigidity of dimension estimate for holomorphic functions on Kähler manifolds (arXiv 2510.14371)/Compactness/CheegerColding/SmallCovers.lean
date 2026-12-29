import CheegerColding.SmallImage
import CheegerColding.TargetFrame

/-!
# Uniform nonconcentration on smooth spaces approaching a Euclidean space of any rank
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric GradientEstimate

variable {m j : ℕ} {q : ℝ}

/-- A family of sufficiently small total power cost covers at most a
prescribed proportion of the ball. Centers need not lie inside the ball. -/
def CoverBound (j : ℕ) (q τ : ℝ) {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (o : X) : Prop :=
  ∀ (I : Finset ℕ) (z : ℕ → X) (r : ℕ → ℝ), (∀ i ∈ I, 0 < r i ∧ r i ≤ 1) →
    (∑ i ∈ I, (r i)^j) ≤ τ →
    μ (ball o (1/4) ∩ ballUnion I z r) ≤ ENNReal.ofReal q * μ (ball o (1/4))

private theorem choose_cover_constants (hq : 0 < q) (C L G δ : ℝ) (j : ℕ) :
    ∃ ρ τ : ℝ, 0 < ρ ∧ 0 < τ ∧
      (2 * (C * ((2*L)^j * targetBall j 1 * τ) / targetBall j ρ +
        variationCost j C L * ρ) + δ⁻¹ * ρ) * G < q := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ((ht.const_mul (variationCost j C L) |>.const_mul 2).add
    (ht.const_mul δ⁻¹)).mul_const G
  simp only [mul_zero,add_zero,zero_mul] at hh
  obtain ⟨ρ,hρ,hρ'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hh.eventually (gt_mem_nhds hq))).exists
  have hf : Continuous (fun τ : ℝ =>
      (2 * (C * ((2*L)^j * targetBall j 1 * τ) / targetBall j ρ +
        variationCost j C L * ρ) + δ⁻¹ * ρ) * G) := by fun_prop
  have hp := hf.continuousAt.tendsto.comp ht
  simp only [Function.comp_def,mul_zero,zero_div,zero_add] at hp
  obtain ⟨τ,hτ,hτ'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hp.eventually (gt_mem_nhds hρ'))).exists
  exact ⟨ρ,τ,hρ,hτ,hτ'⟩

theorem euclidean_cover_bound (hm : 0 < m) (j : ℕ) (hq : 0 < q) :
    ∃ τ : ℝ, 0 < τ ∧
    ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]
      [MeasurableSpace V] [BorelSpace V] (_e : OrthonormalBasis (Fin j) ℝ V)
      {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
      [∀ i, BorelSpace (X i)] {p : ∀ i, X i} {k : ℕ → ℝ}
      (_P : PointedLimit (0:V) X p) (M : ∀ i, RicciModel m (k i) (X i)),
      Tendsto k atTop (𝓝 0) →
      ∀ᶠ i in atTop, CoverBound j q τ (M i).volume (p i) := by
  let G := growthConstant (m+1) 1 5 (1/4)
  let L := harmonicLip m
  have hL : 0 < L := harmonicLip_pos m
  obtain ⟨C,hC⟩ := exists_gramBounds j L
  obtain ⟨δ,hδ,hg⟩ := gramWeight_lower j
  obtain ⟨ρ,τ,hρ,hτ,hsmall⟩ := choose_cover_constants hq C L G δ j
  refine ⟨τ,hτ,?_⟩
  intro V _ _ _ _ _ e X _ _ _ p k P M hk
  obtain ⟨A⟩ := P.exists_borelInverse
  filter_upwards [A.harmonic_frame hm M hk e hρ,hk.eventually (gt_mem_nhds zero_lt_one)]
    with i hi hk'
  let _ := (M i).connected
  let _ := (M i).proper
  let _ := (M i).charts
  let _ := (M i).smooth
  obtain ⟨u,hu⟩ := hi
  intro I z r hr hs
  obtain ⟨F,Ω,hF,hΩ,hsub,hf,hv,hmap⟩ := hu.small_image (M i).complete
    (M i).intrinsic hL hr z
  let μ := (M i).volume
  let B := ball (p i) (1/4)
  let S := B ∩ ballUnion I z r
  have hS : MeasurableSet S := (isOpen_ball.inter (isOpen_ballUnion _ _ _)).measurableSet
  have hsb : S ⊆ B := inter_subset_left
  have h := hu.preimage_bound (M i).intrinsic hL.le hC hδ hg hρ hΩ hf hF hsub hS
    (hsb.trans (ball_subset_ball (by norm_num))) hmap
  have hG : μ.real (ball (p i) 5) ≤ G * μ.real B := real_ball_growth (M i).D (M i).complete
    (M i).intrinsic (M i).nonneg hk'.le (M i).ricci (p i) (by norm_num) (by norm_num)
  have hc := hC.pos
  have ht := targetBall_pos j hρ
  have ht' := targetBall_pos j zero_lt_one
  have hv' := hv.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have ha : 0 ≤ variationCost j C L := by
    have := fixedProfile.pos
    unfold variationCost coefficientCost
    positivity
  have hfinal : μ.real S ≤ q * μ.real B := by
    apply h.trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsmall.le (measureReal_nonneg (μ := μ) (s := B)))
    rw [mul_assoc _ G]
    gcongr
    exact hG
  have hfin : μ S ≠ ⊤ := measure_ne_top_of_subset hsb measure_ball_lt_top.ne
  have he := ENNReal.ofReal_le_ofReal hfinal
  rw [ENNReal.ofReal_mul hq.le,measureReal_def,measureReal_def,ENNReal.ofReal_toReal hfin,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne] at he
  exact he

end CheegerColding