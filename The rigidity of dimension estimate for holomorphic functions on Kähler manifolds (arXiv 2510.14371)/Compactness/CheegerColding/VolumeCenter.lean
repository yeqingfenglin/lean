import CheegerColding.AverageDyadic

/-!
# Selecting a center with small frame error and small volume deficit

The two integrands in the hypothesis are ordinary real functions.
The weighted sum over all scales is measured separately. Relative
volume comparison removes any lower volume condition on the sources.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {m : ℕ} {k R ρ ε τ : ℝ} {o : X}

omit [MetricSpace X] [BorelSpace X] in
theorem lintegral_ofReal_bound {A : Set X} (hfin : μ A ≠ ⊤)
    {E : X → ℝ} (hi : IntegrableOn E A μ) (hn : ∀ x, 0 ≤ E x) {c : ℝ} (hc : 0 ≤ c)
    (he : (∫ x in A, E x ∂μ) ≤ c * μ.real A) :
    (∫⁻ x in A, ENNReal.ofReal (E x) ∂μ) ≤ ENNReal.ofReal c * μ A := by
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
  have hb := ENNReal.ofReal_le_ofReal he
  rwa [ENNReal.ofReal_mul hc,Measure.real,ENNReal.ofReal_toReal hfin] at hb

theorem small_ennreal_factor (C : ℝ≥0∞) (hc : C ≠ ⊤) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ C * ENNReal.ofReal t < ENNReal.ofReal ε := by
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hh := ENNReal.Tendsto.const_mul ht (Or.inr hc)
  rw [mul_zero] at hh
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hh.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))).exists

theorem RicciModel.large_ball (M : RicciModel m k X) (hk : k ≤ 1)
    (o : X) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    M.volume (ball o 5) ≤ ENNReal.ofReal (growthConstant (m+1) 1 5 ρ) * M.volume (ball o ρ) := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  apply (volume_growth M.D (by omega) M.complete M.intrinsic M.nonneg (z := o) hρ
    (by linarith : ρ ≤ 5) (by
      intro y _
      simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_mul] using M.ricci y)).trans
  unfold growthConstant
  gcongr
  exact le_rfl

theorem many_volume_centers (m : ℕ) (C : ℝ≥0∞) (hc : C ≠ ⊤)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {k : ℝ}
        (M : RicciModel m k X), k ≤ 1 → ∀ o : X, ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ A E : X → ℝ, Continuous A → Continuous E → (∀ y, 0 ≤ A y) → (∀ y, 0 ≤ E y) →
        (∫ y in ball o 5, A y ∂M.volume) ≤ τ * M.volume.real (ball o 5) →
        (∫ y in ball o 5, E y ∂M.volume) ≤ τ * M.volume.real (ball o 5) →
        ∃ S : Set X, MeasurableSet S ∧ S ⊆ ball o ρ ∧
          M.volume.real (ball o ρ) / 2 ≤ M.volume.real S ∧
          ∀ p ∈ S, A p ≤ ε ∧ C * dyadicCost (m+1) M.volume E R p ≤ ENNReal.ofReal ε := by
  let W := ENNReal.ofReal (growthConstant (m+1) 1 5 ρ)
  let K := 1 + C * (2 * scaleConstant (m+1))
  have hK : K * W ≠ ⊤ := by
    have := scaleConstant_ne_top (m+1)
    unfold K W
    finiteness
  let r := ε/2
  have hr : 0 < r := half_pos hε
  obtain ⟨τ,hτ,hsmall⟩ := small_ennreal_factor _ hK hr
  refine ⟨τ,hτ,?_⟩
  intro X _ _ _ k M hk o R hR hR₁ A E hA hE hAn hEn ha he
  let _ := M.proper
  let μ := M.volume
  let U := ball o ρ
  let B := ball o 5
  let P := fun x => ENNReal.ofReal (A x) + C * dyadicCost (m+1) μ E R x
  have hbound {f : X → ℝ} (hf : Continuous f) (hn : ∀ y, 0 ≤ f y)
      (hi : (∫ y in B, f y ∂μ) ≤ τ * μ.real B) :
      (∫⁻ y in B, ENNReal.ofReal (f y) ∂μ) ≤ ENNReal.ofReal τ * μ B :=
    lintegral_ofReal_bound measure_ball_lt_top.ne
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall o 5) |>.mono_set ball_subset_closedBall)
      hn hτ.le hi
  have hP : (∫⁻ x in U, P x ∂μ) < ENNReal.ofReal r * μ U := by
    have hpos : μ U ≠ 0 := isOpen_ball.measure_ne_zero _ (nonempty_ball.mpr hρ)
    have hfin : μ U ≠ ⊤ := measure_ball_lt_top.ne
    unfold P
    have hm : Measurable (fun x => ENNReal.ofReal (A x)) := (ENNReal.continuous_ofReal.comp hA).measurable
    rw [lintegral_add_left hm,
      lintegral_const_mul _ (measurable_dyadicCost _ _ hE _)]
    have h₁ := (lintegral_mono_set (ball_subset_ball (by linarith : ρ ≤ 5))).trans (hbound hA hAn ha)
    have h₂ := (lintegral_mono_set (ball_subset_ball hρ₁)).trans (M.average_dyadic hk o hR hR₁ hE)
    refine lt_of_le_of_lt (add_le_add h₁ (mul_le_mul_right
      (h₂.trans (mul_le_mul_right (hbound hE hEn he) _)) C)) ?_
    calc
      _ = K * (ENNReal.ofReal τ * μ B) := by unfold K; rw [add_mul,one_mul]; ac_rfl
      _ ≤ K * (ENNReal.ofReal τ * (W * μ U)) :=
        mul_le_mul_right (mul_le_mul_right (M.large_ball hk o hρ hρ₁) _) _
      _ = K * W * ENNReal.ofReal τ * μ U := by ac_rfl
      _ < _ := ENNReal.mul_lt_mul_left hpos hfin hsmall
  let S := U ∩ {p | P p < ENNReal.ofReal ε}
  have hm : Measurable P := ((ENNReal.continuous_ofReal.comp hA).measurable).add
    (measurable_const.mul (measurable_dyadicCost _ _ hE _))
  have hS : MeasurableSet S := measurableSet_ball.inter (measurableSet_lt hm measurable_const)
  have hsu : S ⊆ U := inter_subset_left
  have hu : μ U ≠ ⊤ := measure_ball_lt_top.ne
  have hb : ENNReal.ofReal ε * μ (U \ S) < ENNReal.ofReal r * μ U := by
    apply lt_of_le_of_lt _ hP
    rw [← setLIntegral_const]
    refine le_trans ?_ (lintegral_mono_set (sdiff_subset (s := U) (t := S)))
    exact setLIntegral_mono' (measurableSet_ball.diff hS) fun p hp =>
      le_of_not_gt fun hlt => hp.2 ⟨hp.1,hlt⟩
  have hreal := ENNReal.toReal_strict_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal hε.le] at hreal
  change ε * μ.real (U \ S) < ε/2 * μ.real U at hreal
  rw [measureReal_sdiff hsu hS hu] at hreal
  refine ⟨S,hS,hsu,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hε
    change ε * (μ.real U / 2) ≤ ε * μ.real S
    linarith only [hreal]
  · intro p hp
    have hlt : P p < ENNReal.ofReal ε := hp.2
    exact ⟨((ENNReal.ofReal_lt_ofReal_iff hε).mp (lt_of_le_of_lt le_self_add hlt)).le,
      le_add_self.trans hlt.le⟩

theorem select_volume_center (m : ℕ) (C : ℝ≥0∞) (hc : C ≠ ⊤)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {k : ℝ}
        (M : RicciModel m k X), k ≤ 1 → ∀ o : X, ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ A E : X → ℝ, Continuous A → Continuous E → (∀ y, 0 ≤ A y) → (∀ y, 0 ≤ E y) →
        (∫ y in ball o 5, A y ∂M.volume) ≤ τ * M.volume.real (ball o 5) →
        (∫ y in ball o 5, E y ∂M.volume) ≤ τ * M.volume.real (ball o 5) →
        ∃ p ∈ ball o ρ, A p ≤ 1/2 ∧ C * dyadicCost (m+1) M.volume E R p ≤ ENNReal.ofReal ε := by
  obtain ⟨τ,hτ,H⟩ := many_volume_centers m C hc hρ hρ₁ (lt_min (by norm_num : (0:ℝ) < 1/2) hε)
  refine ⟨τ,hτ,?_⟩
  intro X _ _ _ k M hk o R hR hR₁ A E hA hE hAn hEn ha he
  let _ := M.proper
  obtain ⟨S,_,hsub,hvol,hgood⟩ := H M hk o R hR hR₁ A E hA hE hAn hEn ha he
  have hp : 0 < M.volume.real (ball o ρ) :=
    ENNReal.toReal_pos (isOpen_ball.measure_ne_zero _ (nonempty_ball.mpr hρ)) measure_ball_lt_top.ne
  obtain ⟨p,hp'⟩ : S.Nonempty := by
    by_contra! h
    simp [h] at hvol
    linarith
  obtain ⟨hg,hcost⟩ := hgood p hp'
  exact ⟨p,hsub hp',hg.trans (min_le_left _ _),
    hcost.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))⟩

end CheegerColding
