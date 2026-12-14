import KahlerRigidity.CheegerColding.RadialTransport
import KahlerRigidity.CheegerColding.IntrinsicBalls
import KahlerRigidity.CheegerColding.ExponentialVolume
import KahlerRigidity.CheegerColding.Dilation
import KahlerRigidity.CheegerColding.RadialJacobian
import KahlerRigidity.LiuCoordinates

/-!
# From the Ricci tensor to radial measure contraction

The exponential chart is taken about the pole on a ball large enough
to contain the source ball. The preceding change of variables accounts
for the exceptional cut locus. Shrinkage in tangent coordinates accounts
for the real-dimensional power in the second marginal estimate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Metric PoincareMT
open scoped Manifold ContDiff Bundle ENNReal

namespace KahlerRigidity.CheegerColding

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X}

/-- The source measure contraction inequality at arbitrary centers. -/
theorem measureContraction_of_ricci (D : LeviCivitaData g)
    (hm : 1 ≤ m) (hdim : m = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hric : ∀ x, ∀ v : TangentSpace (𝓡 m) x, 0 ≤ D.ricci x v v) :
    MeasureContraction g.volumeMeasure n := by
  let _ : ProperSpace X := Liu.proper_of_complete hc hd
  intro x z R s hR hs hs'
  let L := R + dist x z
  have hL : 0 < L := add_pos_of_pos_of_nonneg hR dist_nonneg
  have hsub : ball x R ⊆ g.ball z L := by
    rw [← metric_ball_eq_intrinsic hd]
    exact ball_subset_ball' le_rfl
  obtain ⟨e,U,hU,hu,he,hinj,hnull,hmaps,hshrink⟩ :=
    exists_radial_chart g z hm hL (g.isCompact_closure_ball_of_metricComplete hc z L)
      D (fun y _ => hric y)
  have hJ := exponentialVolume_density_aemeasurable g hU hu he
  have ha := sub_pos.mpr hs'
  have ha' := sub_le_self (1 : ℝ) hs.le
  have hdom := exponentialVolume_dilation_le hU hJ ha (fun v hv => by
    obtain ⟨hm,hj,_⟩ := hshrink v hv (1-s) ha ha'
    exact ⟨hm,ENNReal.ofReal_le_ofReal hj⟩)
  have hem := exponentialVolume_aemeasurable g hU hu he
  have hmap := exponentialVolume_map g z hU hu he hinj hnull hmaps
  rw [← hdim]
  refine radial_transport (ENNReal.ofReal_pos.mpr (pow_pos ha m)).ne'
    hem (by fun_prop) hdom measurableSet_ball hsub hmap ?_
  have hmem := (withDensity_absolutelyContinuous (volume.restrict U)
    (fun v => ENNReal.ofReal (g.pullbackVolumeDensity e v))).ae_le
    (ae_restrict_mem hU)
  filter_upwards [hmem] with v hv
  obtain ⟨_,_,hv₀,hv₁,hv₂⟩ := hshrink v hv (1-s) ha ha'
  rw [sub_sub_cancel] at hv₂
  rw [dist_comm (e v) z,dist_comm (e ((1-s) • v)) z,hd,hd,hd,hv₀,hv₁,hv₂,
    ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg ha.le (norm_nonneg _)),
    ENNReal.toReal_ofReal (mul_nonneg hs.le (norm_nonneg _))]
  exact ⟨rfl,rfl⟩

end KahlerRigidity.CheegerColding
