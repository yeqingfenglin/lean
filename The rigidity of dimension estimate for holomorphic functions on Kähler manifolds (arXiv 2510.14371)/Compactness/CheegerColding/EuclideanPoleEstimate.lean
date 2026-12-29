import CheegerColding.PrescribedPole
import CheegerColding.PoleMeasure
import CheegerColding.VolumeCenter

/-!
# Small upper slopes on smooth sequences approaching any Euclidean space

The dimension of the target is independent of the dimension of the source.
The same distance to the poles works for every sequence and all triples.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

variable {m : ℕ} {ε q : ℝ}

theorem euclidean_pole_estimate (hm : 0 < m) (hε : 0 < ε) (hq : 0 < q) :
    ∃ t : ℝ, 6 < t ∧
    ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]
      [MeasurableSpace V] [BorelSpace V]
      {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
      [∀ i, BorelSpace (X i)] {p : ∀ i, X i} {k : ℕ → ℝ}
      (L : PointedLimit (0:V) X p) (M : ∀ i, RicciModel m (k i) (X i)),
      Tendsto k atTop (𝓝 0) →
    ∀ {a b d : V} {c : ℝ}, ‖a‖ = 1 → ‖b‖ = 1 → ‖d‖ = 1 → 0 ≤ c → c ≤ 2 → c • d = a + b →
      ∀ᶠ i in atTop, (M i).volume (slopeBad (p i) (1/32) (1/16) ε 0
        (poleRelation (L.sample i (t • a)) (L.sample i (t • b)) (L.sample i (t • d)) c)) ≤
          ENNReal.ofReal q * (M i).volume (ball (p i) (1/32)) := by
  let W := ENNReal.ofReal (growthConstant (m+1) 1 5 (1/32))
  let C := 3 * correctionCost m (ε/5) * W
  have hC : C ≠ ⊤ := by
    have := correctionCost_ne_top m (ε/5)
    unfold C W
    finiteness
  obtain ⟨τ,hτ,hq'⟩ := small_ennreal_factor _ hC hq
  let δ := min τ (min 1 (ε/5 / (2*harmonicLip m)))
  have hL := harmonicLip_pos m
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hη : 2*harmonicLip m*δ ≤ ε/5 := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : C * ENNReal.ofReal δ ≤ ENNReal.ofReal q :=
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (min_le_left τ _)) C).trans hq'.le
  refine ⟨poleScale δ,poleScale_gt hδ,?_⟩
  intro V _ _ _ _ _ X _ _ _ p k L M hk a b d c ha hb hd hc hc' he
  obtain ⟨A⟩ := L.exists_borelInverse
  filter_upwards [A.unit_height hm M hk ha hδ,A.unit_height hm M hk hb hδ,
    A.unit_height hm M hk hd hδ,A.prescribed_pole ha hδ hδ',A.prescribed_pole hb hδ hδ',
    A.prescribed_pole hd hδ hδ',hk.eventually (gt_mem_nhds zero_lt_one)]
      with i h₁ h₂ h₃ h₄ h₅ h₆ hi
  let _ := (M i).connected
  let _ := (M i).charts
  let _ := (M i).smooth
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  obtain ⟨w,hw⟩ := h₃
  have h := hu.pole_measure hv hw hm (M i).complete (M i).intrinsic (M i).nonneg hi.le
    (M i).ricci hδ hc hc' (by intro y; rw [← real_inner_smul_right,he,inner_add_right])
    hδ' (by positivity) hη h₄ h₅ h₆
  rw [show 5*(ε/5) = ε by ring] at h
  have hvol := (M i).large_ball hi.le (p i) (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  refine (h.trans (mul_le_mul_right hvol _)).trans ?_
  apply le_trans _ (mul_le_mul_left hsmall _)
  unfold C W
  exact le_of_eq (by ac_rfl)

end CheegerColding
