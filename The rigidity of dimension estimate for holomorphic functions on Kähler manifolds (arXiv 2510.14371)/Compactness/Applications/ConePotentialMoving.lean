import Applications.ConePotentialRestore

/-!
# A radial potential at a definite fraction of every scale

Bishop–Gromov comparison finds a multiplicative interval with arbitrarily
small volume-ratio drop. For a widening sequence of these intervals the
normalized ball volumes converge to the Euclidean power law, even with
varying centers.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

open Set Filter Metric MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal

namespace CheegerColding.ConePotential

open GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

variable (M : RicciModel m 0 X)

open BlowDown RiemannianMetric

/-- A definite fraction of each outer radius has small volume drop on
the entire multiplicative interval of prescribed relative width. -/
theorem good_scale {t ε : ℝ} (ht : 1 ≤ t) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : X) (R : ℝ), 0 < R →
      ∃ s ∈ Icc (c*R) R, ratio M q (s/t) ≤ ratio M q (t*s) + ε := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have h (N : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (q : X) (R : ℝ), 0 < R →
      (∃ s ∈ Icc (c*R) R, ratio M q (s/t) ≤ ratio M q (t*s) + ε) ∨
      ratio M q R + (N:ℝ)*ε ≤ euclideanUnitBallVolume (m+1) := by
    induction N with
    | zero =>
      refine ⟨1,one_pos,fun q R hR => Or.inr ?_⟩
      simpa using ratio_le_euclidean M q hR
    | succ N ih =>
      obtain ⟨a,ha,h⟩ := ih
      refine ⟨min (1/t) (a/t/t),by positivity,fun q R hR => ?_⟩
      have h₁ := div_le_self hR.le ht
      have h₂ := div_le_self (div_pos hR ht').le ht
      by_cases hg : ratio M q (R/t/t) ≤ ratio M q (t*(R/t)) + ε
      · apply Or.inl
        refine ⟨R/t,⟨?_,h₁⟩,hg⟩
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le).trans_eq (by ring)
      · rcases h q (R/t/t) (by positivity) with ⟨s,hs,he⟩ | hbad
        · apply Or.inl
          refine ⟨s,⟨?_,hs.2.trans (h₂.trans h₁)⟩,he⟩
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le).trans
            ((show a/t/t * R = a * (R/t/t) by ring).trans_le hs.1)
        · apply Or.inr
          rw [mul_div_cancel₀ _ ht'.ne'] at hg
          rw [Nat.cast_succ]
          linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (euclideanUnitBallVolume (m+1) / ε)
  obtain ⟨c,hc,hc'⟩ := h N
  refine ⟨c,hc,fun q R hR => (hc' q R hR).resolve_right ?_⟩
  exact not_le.mpr (lt_of_lt_of_le ((div_lt_iff₀ hε).mp hN)
    (le_add_of_nonneg_left (ratio_nonneg M q hR)))

private theorem uniform_ratios {v : ℝ} (hv : 0 < v)
    (hl : ∀ (q : X) (R : ℝ), 0 < R → v ≤ ratio M q R)
    (p : ℕ → X) (r : ℕ → Ioi (0:ℝ))
    (h : ∀ i, ratio M (p i) ((r i).val/((i:ℝ)+1)) ≤
      ratio M (p i) (((i:ℝ)+1)*(r i).val) + 1/((i:ℝ)+1))
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun i => (ratio M (p i) (r i).val)⁻¹ * ratio M (p i) (s*(r i).val))
      atTop (𝓝 1) := by
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat.div_const v)
  rw [zero_div] at he
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he
  have ht : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop s),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hs)] with i hi hi'
  let a : ℝ := (i:ℝ)+1
  have ha : 1 ≤ a := by unfold a; simp
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hr : 0 < (r i).val := (r i).property
  have hr₁ := div_le_self hr.le ha
  have hr₂ := le_mul_of_one_le_left hr.le ha
  have hs₁ : (r i).val / a ≤ s*(r i).val := by
    rw [show (r i).val / a = 1/a*(r i).val by ring]
    exact mul_le_mul_of_nonneg_right hi'.le hr.le
  have hs₂ := mul_le_mul_of_nonneg_right hi hr.le
  have hanti := ratio_antitone M (p i)
  have h₁ := hanti (div_pos hr ha') hr hr₁
  have h₂ := hanti hr (mul_pos ha' hr) hr₂
  have h₃ := hanti (div_pos hr ha') (mul_pos hs hr) hs₁
  have h₄ := hanti (mul_pos hs hr) (mul_pos ha' hr) hs₂
  have hv' := hl (p i) _ hr
  have hp := hv.trans_le hv'
  rw [Real.dist_eq,← div_eq_inv_mul,div_sub_one hp.ne',abs_div,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right ?_ hp.le).trans
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 1/a) hv hv')
  specialize h i
  change ratio M (p i) ((r i).val/a) ≤ ratio M (p i) (a*(r i).val) + 1/a at h
  change |ratio M (p i) (s*(r i).val) - ratio M (p i) (r i).val| ≤ 1/a
  exact abs_le.mpr ⟨by linarith only [h,h₁,h₄],by linarith only [h,h₂,h₃]⟩

/-- Uniform radius selection. No common good radius for all centers is
required, only a common positive lower bound on its relative size. -/
theorem radial_scales (hm : 0 < m) {v : ℝ} (hv : 0 < v)
    (hl : ∀ (q : X) (R : ℝ), 0 < R → v ≤ ratio M q R)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : X) (R : ℝ), 0 < R →
      ∃ s ∈ Icc (c*R) R, Radial M q s δ := by
  by_contra! hn
  choose c hc h using fun i : ℕ => good_scale M (show 1 ≤ (i:ℝ)+1 by simp)
    (show 0 < 1/((i:ℝ)+1) by positivity)
  choose p R hR hbad using fun i => hn (c i) (hc i)
  choose s hs he using fun i => h i (p i) (R i) (hR i)
  let r : ℕ → Ioi (0:ℝ) := fun i =>
    ⟨s i,lt_of_lt_of_le (mul_pos (hc i) (hR i)) (hs i).1⟩
  let w := fun i => (ratio M (p i) (r i).val)⁻¹
  have hw (i : ℕ) : 0 < w i := inv_pos.mpr (hv.trans_le (hl _ _ (r i).property))
  have hvol (b : ℝ) (hb : 0 < b) :
      Tendsto (fun i => w i * (@RicciModel.volume m 0 X (M.scaledSpace (r i)) _
        (inferInstance : BorelSpace X) (scaled M (r i))).real
          (letI := M.scaledSpace (r i); ball (p i) b))
        atTop (𝓝 (1 * b^(m+1))) := by
    have ht := (uniform_ratios M hv hl p r he hb).mul_const (b^(m+1))
    refine ht.congr (fun i => ?_)
    rw [mul_assoc]
    refine congrArg (fun x : ℝ => w i * x) ?_
    apply Eq.trans _ (M.scaled_ball_volume (r i) (p i) b).symm
    change M.volume.real (ball (p i) (b*(r i).val)) / (b*(r i).val)^(m+1) * b^(m+1) = _
    rw [mul_pow]
    field_simp
  obtain ⟨η,hη,happrox⟩ := normalization_tolerance hm hδ
  have he' := @quadratic_approximation m (fun _ => (0:ℝ)) w
    1 64 2 (fun _ => X)
    (fun i => M.scaledSpace (r i)) (fun _ => inferInstance) (fun _ => inferInstance)
    p hm (fun i => scaled M (r i)) tendsto_const_nhds hw one_pos hvol
    (by norm_num) (by norm_num) η hη
  obtain ⟨i,ε,F,hF,htor,hmean⟩ := he'.exists
  have ha : AtScale M (r i) (p i) δ :=
    @happrox X (M.scaledSpace (r i)) _ (inferInstance : BorelSpace X)
      (scaled M (r i)) (p i) ε F hF htor hmean
  exact hbad i (s i) (hs i) (realize M ha)

end CheegerColding.ConePotential
