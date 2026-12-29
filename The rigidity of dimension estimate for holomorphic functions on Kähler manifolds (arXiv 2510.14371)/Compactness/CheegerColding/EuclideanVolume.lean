import CheegerColding.EuclideanFrame
import CheegerColding.VolumeFromFrame
import CheegerColding.VolumeCone
import CheegerColding.Relabel

/-!
# Volume convergence at a full-dimensional Euclidean limit

No noncollapse is assumed. A frame of harmonic functions controls the
lower bound on the unit ball. Bishop–Gromov supplies the upper bound.
Recentering and rescaling prove convergence of arbitrary balls.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric
open scoped Manifold ContDiff Bundle

variable {m : ℕ} {k : ℕ → ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] {o : Y}

theorem PointedLimit.euclidean_unit_volume
    (L : PointedLimit (0 : EuclideanSpace ℝ (Fin (m+1))) X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0)) :
    Tendsto (fun i => (M i).volume.real (ball (p i) 1)) atTop
      (𝓝 (euclideanUnitBallVolume (m+1))) := by
  obtain ⟨A⟩ := L.exists_borelInverse
  have ht := tendsto_model_zero (m+1) hk zero_lt_one
  rw [modelVolume_zero_curvature (by omega : 1 ≤ m+1),one_pow,mul_one] at ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η,hη,H⟩ := volume_from_frame m (harmonicLip_pos m).le hε
  have hf := A.approximate_frame hm M hk (EuclideanSpace.basisFun (Fin (m+1)) ℝ) hη
  filter_upwards [hf,hk.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with i hi hki ht'
  obtain ⟨u,hu⟩ := hi
  have h₁ := H (M i) hki.le _ u hu
  have h₂ := ((M i).volume_le_model le_rfl (p i) zero_lt_one).trans_lt ht'
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h₁,h₂]

theorem PointedLimit.euclidean_volume (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    (e : Y ≃ᵢ EuclideanSpace ℝ (Fin (m+1))) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun i => (M i).volume.real (ball (p i) R)) atTop
      (𝓝 (euclideanUnitBallVolume (m+1) * R^(m+1))) := by
  let r : Ioi (0:ℝ) := ⟨R,hR⟩
  choose Z dZ bZ hZ N f hf hv using fun i => (M i).exists_volume_rescaling r
  let _ : ∀ i, MetricSpace (Z i) := dZ
  let _ : ∀ i, MeasurableSpace (Z i) := bZ
  let _ : ∀ i, BorelSpace (Z i) := hZ
  let B := (L.scaleEquiv r f hf).relabel (Rescaling.centeredEquiv r e o)
    (Rescaling.centeredEquiv_zero r e o)
  have hk' : Tendsto (fun i => k i * r.val) atTop (𝓝 0) := by simpa using hk.mul_const r.val
  have ht := B.euclidean_unit_volume hm N hk'
  refine (ht.mul_const (R^(m+1))).congr' (Eventually.of_forall fun i => ?_)
  rw [hv,one_mul]
  exact div_mul_cancel₀ _ (pow_pos hR _).ne'

theorem PointedLimit.euclidean_sample_volume (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    (e : Y ≃ᵢ EuclideanSpace ℝ (Fin (m+1))) (y : Y) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun i => (M i).volume.real (ball (L.sample i y) R)) atTop
      (𝓝 (euclideanUnitBallVolume (m+1) * R^(m+1))) :=
  (L.recenter y).euclidean_volume hm M hk e hR

end CheegerColding
