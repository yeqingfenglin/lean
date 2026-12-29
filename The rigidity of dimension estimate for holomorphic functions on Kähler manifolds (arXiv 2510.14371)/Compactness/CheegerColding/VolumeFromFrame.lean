import CheegerColding.VolumeCenter
import CheegerColding.ApproximateFrame

/-!
# A quantitative lower volume estimate from harmonic coordinates

The input consists of two average bounds for a tuple of harmonic
functions. A nearby center on which the Gram matrix can be inverted
is selected simultaneously for all dyadic scales.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric
open scoped ContDiff Manifold Bundle

theorem choose_volume_margin (c : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ c - ε < (c-ρ)*(1-ρ)^n := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := (ht.const_sub c).mul ((ht.const_sub 1).pow n)
  rw [sub_zero,sub_zero,one_pow,mul_one] at hh
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((ht.eventually (gt_mem_nhds zero_lt_one)).and
      (hh.eventually (lt_mem_nhds (sub_lt_self c hε))))).exists

theorem volume_from_frame (m : ℕ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {k : ℝ}
        (M : RicciModel m k X), k ≤ 1 → ∀ o : X, ∀ u : Fin (m+1) → X → ℝ,
        (letI := M.charts
         letI := M.smooth
         ApproximateFrame M.D o L η u) →
          euclideanUnitBallVolume (m+1) - ε < M.volume.real (ball o 1) := by
  let C := ENNReal.ofReal (fluxConstant (m+1) (inverseLip m L))
  let c := euclideanUnitBallVolume (m+1)
  obtain ⟨ρ,hρ,hρ₁,hc⟩ := choose_volume_margin c (m+1) hε
  obtain ⟨τ,hτ,H⟩ := select_volume_center m C ENNReal.ofReal_ne_top hρ hρ₁.le hρ
  obtain ⟨η,hη,hη',hb⟩ := choose_frame_tolerance m L hτ
  refine ⟨η,hη,?_⟩
  intro X _ _ _ k M hk o u F
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  let _ := M.proper
  let E := frameHess M.D u L (τ/2)
  let R := 1-ρ
  have hR : 0 < R := sub_pos.mpr hρ₁
  have he : Continuous E := continuous_frameHess M.D F.smooth L _
  have hn : ∀ y, 0 ≤ E y := frameHess_nonneg M.D u L (half_pos hτ)
  obtain ⟨p,hp,hg,hcost⟩ := H M hk o R hR (sub_le_self _ hρ.le)
    (coordinateGram M.D u) E (continuous_coordinateGram M.D F.smooth) he
    (coordinateGram_nonneg _ _) hn
    (F.gram.trans (mul_le_mul_of_nonneg_right hη' measureReal_nonneg)) (F.bound (half_pos hτ) hb)
  have hsub : ball p R ⊆ ball o 1 := ball_subset_ball' (by unfold R; linarith [mem_ball.mp hp])
  have hs := hsub.trans (ball_subset_ball (by norm_num : (1:ℝ) ≤ 5))
  obtain ⟨w,hF⟩ := exists_frame_of_gram hL (half_pos hτ) F.smooth F.compact
    (fun i y hy => F.harmonic i y (hs hy)) (fun i y hy => F.lip i y (hs hy)) hR hg
  have hv := (M.volume_deficit p hR (inverseLip_nonneg m L) he hn hF).trans hcost
  have hle : c - M.volume.real (ball p R) / R^(m+1) ≤ ρ :=
    (ENNReal.ofReal_le_ofReal_iff hρ.le).mp hv
  have hd : (c-ρ)*R^(m+1) ≤ M.volume.real (ball p R) :=
    (le_div_iff₀ (pow_pos hR _)).mp (by linarith only [hle])
  exact hc.trans_le (hd.trans (measureReal_mono hsub measure_ball_lt_top.ne))

end CheegerColding
