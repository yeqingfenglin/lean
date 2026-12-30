import Applications.ConeFrameBasic
import CheegerColding.VolumeGrowth
import CheegerColding.SegmentPoincare
import CheegerColding.AuxiliaryChoice

/-!
# Restricting mean bounds and radial oscillations

The radial defect is small on a ball around the original center.
A two-point Poincaré estimate transports this information to a ball
around a point separated from the center.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {q x : X} {R δ ε s a c : ℝ} {u : X → ℝ} {b : Fin k → X → ℝ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "E" => EuclideanSpace ℝ (Fin (m+1))



def frameCost (m : ℕ) (c : ℝ) := (2/c)^(m+1)

theorem frameCost_pos (m : ℕ) (hc : 0 < c) : 0 < frameCost m c := by
  unfold frameCost
  positivity

variable [ConnectedSpace X]

theorem frame_volume (D : LeviCivitaData g) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hr : ∀ x v, 0 ≤ D.ricci x v v) (hR : 0 < R) (hc' : 0 < c)
    (hx : dist q x ≤ R/4) (hs : c*R ≤ s) (hs' : s ≤ R) :
    g.volumeMeasure.real (ball q R) ≤ frameCost m c * g.volumeMeasure.real (ball x s) := by
  have hp := mul_pos hc' hR
  have hs₀ : ball q R ⊆ ball x (2*R) := ball_subset_ball' (by linarith [dist_comm q x])
  have h := (measure_mono hs₀ (μ := g.volumeMeasure)).trans
    (volume_growth D (by omega) hc hd (le_refl 0) hp (by linarith)
      (by intro y _ v; simpa using hr y v))
  have he : growthConstant (m+1) 0 (2*R) (c*R) = frameCost m c := by
    rw [growthConstant,mul_div_mul_right _ _ hR.ne']
    simp [frameCost,← inv_pow]
  rw [he] at h
  have hf := KahlerRigidity.CheegerColding.volume_ball_ne_top hc hd x s (hp.trans_le hs)
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
    (h.trans (mul_le_mul_right (measure_mono (ball_subset_ball hs)) _))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (frameCost_pos _ hc').le] at h'
  exact h'

omit [ConnectedSpace X] in
theorem frame_restrict {f : X → ℝ} {L t : ℝ}
    (hf : MeanBound g.volumeMeasure (ball q R) f t) (hn : ∀ y, 0 ≤ f y) (ht : 0 ≤ t)
    (hs : ball x s ⊆ ball q R)
    (hv : g.volumeMeasure.real (ball q R) ≤ L * g.volumeMeasure.real (ball x s)) :
    MeanBound g.volumeMeasure (ball x s) f (t*L) := by
  refine ⟨hf.integrable.mono_set hs,?_⟩
  rw [mul_assoc]
  exact (setIntegral_mono_set hf.integrable (Eventually.of_forall hn)
    (Eventually.of_forall hs)).trans (hf.le.trans (mul_le_mul_of_nonneg_left hv ht))

theorem radial_oscillation (D : LeviCivitaData g) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hr : ∀ x v, 0 ≤ D.ricci x v v) (hR : 0 < R) (hc' : 0 < c)
    (hx : dist q x ≤ R/4) (hs : c*R ≤ s) (hs' : s ≤ R/12)
    {f : X → ℝ} (hf : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ f)
    {t w : ℝ} (ht : 0 ≤ t)
    (hg : MeanBound g.volumeMeasure (ball q R) (fun y => g.tangentNorm y (D.gradient f y)) t)
    (hw : ∀ y ∈ ball q (c*R), |f y| ≤ w) :
    MeanBound g.volumeMeasure (ball x s) (fun y => |f y|)
      (w + R * (2:ℝ)^(m+1) * t * (frameCost m c)^2) := by
  let _ := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  let μ := g.volumeMeasure
  let A := ball x s
  let B := ball q (c*R)
  let U := ball q (R/3)
  let V := ball q R
  let F := fun y => max (|f y|-w) 0
  have hp := mul_pos hc' hR
  have hA : A ⊆ U := ball_subset_ball' (by linarith [dist_comm q x])
  have hB : B ⊆ U := ball_subset_ball (by linarith)
  have hV : U ⊆ V := ball_subset_ball (by linarith)
  have hfin : μ V ≠ ⊤ := KahlerRigidity.CheegerColding.volume_ball_ne_top hc hd _ _ hR
  have hI : IntegrableOn F A μ :=
    integrable_ball_of_continuous ((hf.continuous.abs.sub continuous_const).max continuous_const) _ _
  have hN : ∀ y, 0 ≤ F y := fun _ => le_max_right _ _
  have hF : (∫⁻ y in A, ENNReal.ofReal (F y) ∂μ) * μ B ≤
      (∫⁻ y in U, ∫⁻ z in U, ENNReal.ofReal |f y - f z| ∂μ ∂μ) := by
    rw [← lintegral_mul_const' _ _ (ne_top_of_le_ne_top hfin (measure_mono (hB.trans hV)))]
    apply le_trans _ (lintegral_mono_set hA)
    apply setLIntegral_mono' measurableSet_ball
    intro y _
    rw [← setLIntegral_const]
    apply le_trans _ (lintegral_mono_set hB)
    apply setLIntegral_mono' measurableSet_ball
    intro z hz
    have h₁ := abs_add_le (f y - f z) (f z)
    rw [sub_add_cancel] at h₁
    exact ENNReal.ofReal_le_ofReal (max_le (by linarith [hw z hz]) (abs_nonneg _))
  have ho := poincare_pair D (by omega) hc hd (le_refl 0) (o := q)
    (by positivity : 0 < R/3) (by intro y _ v; simpa using hr y v) hf
  rw [show 3*(R/3) = R by ring,segmentConstant_zero] at ho
  have hb : (∫⁻ y in A, ENNReal.ofReal (F y) ∂μ) * μ B ≤
      ENNReal.ofReal R * (μ V * 2^(m+1) * (ENNReal.ofReal t * μ V)) :=
    (hF.trans ho).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
      (mul_le_mul' (mul_le_mul_left (measure_mono hV) _)
        (hg.lintegral hfin (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ht)))
  have hh := ENNReal.toReal_mono (b := ENNReal.ofReal R * (μ V * 2^(m+1) *
    (ENNReal.ofReal t * μ V))) (by finiteness) hb
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hN)] at hh
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hR.le,ENNReal.toReal_ofReal ht,ENNReal.toReal_ofReal
      (integral_nonneg hN)] at hh
  have hVA := frame_volume D hc hd hr hR hc' hx hs (by linarith)
  have hVB := frame_volume D hc hd hr hR hc' (q := q) (x := q)
    (by rw [dist_self]; linarith) (le_refl _) (by linarith)
  have hBp : 0 < μ.real B := ENNReal.toReal_pos
    (KahlerRigidity.CheegerColding.volume_ball_pos q _ hp).ne'
    (ne_top_of_le_ne_top hfin (measure_mono (hB.trans hV)))
  have hbound : MeanBound μ A F (R * (2:ℝ)^(m+1) * t * (frameCost m c)^2) := by
    refine ⟨hI,?_⟩
    apply le_of_mul_le_mul_right _ hBp
    change (∫ y in A, F y ∂μ) * μ.real B ≤ R * (μ.real V * 2^(m+1) * (t * μ.real V)) at hh
    refine hh.trans ?_
    have hL := frameCost_pos m hc'
    calc
      _ ≤ R * ((frameCost m c * μ.real A) * 2^(m+1) *
        (t * (frameCost m c * μ.real B))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_right hVA (by positivity))
          (mul_le_mul_of_nonneg_left hVB ht) (by positivity) (by positivity)) hR.le
      _ = _ := by ring
  refine ((MeanBound.const (ne_top_of_le_ne_top hfin (measure_mono (hA.trans hV))) w).add
    hbound).mono measurableSet_ball (integrable_ball_of_continuous hf.continuous.abs _ _) ?_
  intro y _
  exact sub_le_iff_le_add'.mp (le_max_left _ _)

end CheegerColding.ConePotential
