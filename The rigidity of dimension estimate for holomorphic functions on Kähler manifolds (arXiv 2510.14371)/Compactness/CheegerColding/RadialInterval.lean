import CheegerColding.SegmentDerivative
import CheegerColding.TimeCost

/-!
# Radial averaging beyond an arbitrary positive time

Contract a measurable set of endpoints towards a single fixed mark.
The cost is integrated in time after the marginal estimate, so this
argument never chooses a joint family of minimizing segments.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric
open scoped ENNReal

def radialIntervalConstant (m : ℕ) (R s : ℝ) :=
  ENNReal.ofReal (Real.exp R ^ m) * ENNReal.ofReal (s^(m+1))⁻¹

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

theorem radial_interval_bound (D : LeviCivitaData g)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    {o : X} {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    {B : Set X} (hB : MeasurableSet B) (hsub : B ⊆ ball o R)
    {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    (∫⁻ z in B, ∫⁻ t in Ioo s 1, segmentMinimum f o z t ∂volume ∂g.volumeMeasure) ≤
      radialIntervalConstant m R s * ∫⁻ z in ball o R, f z ∂g.volumeMeasure := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have hm : Measurable (Function.uncurry (segmentMinimum f o)) :=
    (measurable_segmentMinimum_of_lowerSemicontinuous hf).comp
      ((measurable_const (a := o) |>.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  let A := radialIntervalConstant m R s * ∫⁻ z in ball o R, f z ∂g.volumeMeasure
  refine le_trans (b := ∫⁻ _t in Ioo s 1, A ∂volume) (setLIntegral_mono' measurableSet_Ioo ?_) ?_
  · intro t ht
    have ht' := hs.trans ht.1
    obtain ⟨plan,h₁,h₂,hgeo⟩ := measureContraction_of_ricci D (by omega) hc hd hk hR
      (by intro x _; simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_mul]
            using hRic x) hB hsub ht' ht.2.le
    have hm' : Measurable (fun z => segmentMinimum f o z t) :=
      (measurable_segmentMinimum_of_lowerSemicontinuous hf).comp
        ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    rw [← h₁,lintegral_map hm' measurable_fst]
    calc
      _ ≤ ∫⁻ u, f u.2 ∂plan := by
        refine lintegral_mono_ae ?_
        filter_upwards [hgeo] with u hu
        apply segmentMinimum_le f (z := u.2)
        · rw [dist_comm o u.2,hu.2,dist_comm]
        · rw [dist_comm u.2 u.1,hu.1,dist_comm]
      _ = ∫⁻ z, f z ∂(plan.map Prod.snd) := (lintegral_map hf.measurable measurable_snd).symm
      _ ≤ _ := by
        apply (lintegral_mono' h₂ le_rfl).trans
        rw [lintegral_smul_measure,smul_eq_mul]
        unfold A radialIntervalConstant
        simp only [Nat.add_sub_cancel]
        have := ht.1.le
        have : k * R ≤ R := mul_le_of_le_one_left hR.le hk'
        gcongr
  · rw [setLIntegral_const,Real.volume_Ioo]
    exact mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr (by linarith))

theorem radial_select_lsc (D : LeviCivitaData g)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    {o : X} {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    {B : Set X} (hB : MeasurableSet B) (hsub : B ⊆ ball o R)
    {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f) {ε : ℝ≥0∞}
    (hi : radialIntervalConstant m R s * (∫⁻ z in ball o R, f z ∂g.volumeMeasure) <
      ε * g.volumeMeasure B) :
    ∃ z ∈ B, ∃ γ, SmoothSegment g o z γ ∧
      (∫⁻ t in Ioo s 1, f (γ t) ∂volume) < ε := by
  have hb := (radial_interval_bound D hc hd hk hk' hRic hR hs hB hsub hf).trans_lt hi
  have hu := ae_restrict_of_ae_restrict_of_subset hsub (ae_unique_segment g (by omega) hc hd o R hR)
  by_contra! hn
  apply hb.not_ge
  rw [← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [hu,ae_restrict_mem hB] with z hz hzB
  obtain ⟨γ,hγ⟩ := smoothSegment_of_complete hc hd o z
  refine (hn z hzB γ hγ).trans_eq (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hl := hγ.legs t ⟨(hs.trans ht.1).le,ht.2.le⟩
  exact (segmentMinimum_eq f hl.1 hl.2 (hz t (hs.trans ht.1) ht.2)).symm

end CheegerColding