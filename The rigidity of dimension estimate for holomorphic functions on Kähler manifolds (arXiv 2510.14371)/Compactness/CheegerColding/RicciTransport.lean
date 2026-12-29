import CheegerColding.RadialTransport
import CheegerColding.AnnularComparison
import CheegerColding.ExponentialVolume
import CheegerColding.Dilation
import CheegerColding.RadialJacobian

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

namespace CheegerColding

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X}

/-- A transport plan from any measurable subset of a ball to its
radial contraction at time t, measured from the pole. The target stays
in the same ball. The distortion coefficient is one at zero curvature
apart from the inverse Euclidean Jacobian. -/
theorem measureContraction_sharp (D : LeviCivitaData g)
    (hm : 1 ≤ m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k)
    {z : X} {L : ℝ} (hL : 0 < L)
    (hric : ∀ x ∈ ball z L, ∀ v : TangentSpace (𝓡 m) x,
      -(((m:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v)
    {A : Set X} (hA : MeasurableSet A) (hsub : A ⊆ ball z L)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ plan : Measure (X × X), plan.map Prod.fst = g.volumeMeasure.restrict A ∧
      plan.map Prod.snd ≤ (ENNReal.ofReal (Real.exp (k*(1-t)*L)^(m-1)) * ENNReal.ofReal (t^m)⁻¹) •
        g.volumeMeasure.restrict (ball z L) ∧
      ∀ᵐ p ∂plan, dist p.1 p.2 = (1-t) * dist p.1 z ∧ dist p.2 z = t * dist p.1 z := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have heq : ball z L = g.ball z L := by
    ext y
    change dist y z < L ↔ g.edist z y < ENNReal.ofReal L
    rw [dist_comm, hd, ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top z y)]
  rw [heq] at hric hsub ⊢
  obtain ⟨e,U,hU,hu,he,hinj,hnull,hmaps,hshrink⟩ :=
    exists_radial_chart_sharp g z hm hL (g.isCompact_closure_ball_of_metricComplete hc z L)
      D hk hric
  have hJ := exponentialVolume_density_aemeasurable g hU hu he
  have hdom := exponentialVolume_dilation_le (C := ENNReal.ofReal (Real.exp (k*(1-t)*L)^(m-1)))
    hU hJ ht (fun v hv => by
      obtain ⟨hmem,hj,_⟩ := hshrink v hv t ht ht'
      refine ⟨hmem,?_⟩
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hj)
  have hem := exponentialVolume_aemeasurable g hU hu he
  have hmap := exponentialVolume_map g z hU hu he hinj hnull hmaps
  refine radial_transport hem (by fun_prop) hdom hA hsub hmap ?_
  have hmem := (withDensity_absolutelyContinuous (volume.restrict U)
    (fun v => ENNReal.ofReal (g.pullbackVolumeDensity e v))).ae_le
    (ae_restrict_mem hU)
  filter_upwards [hmem] with v hv
  obtain ⟨_,_,hv₀,hv₁,hv₂⟩ := hshrink v hv t ht ht'
  rw [dist_comm (e v) z,dist_comm (e (t • v)) z,hd,hd,hd,hv₀,hv₁,hv₂,
    ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg ht.le (norm_nonneg _)),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr ht') (norm_nonneg _))]
  exact ⟨rfl,rfl⟩

/-- A transport plan from any measurable subset of a ball to its
radial contraction at time t, measured from the pole. The target stays
in the same ball. The distortion coefficient is one at zero curvature
apart from the inverse Euclidean Jacobian. -/
theorem measureContraction_of_ricci (D : LeviCivitaData g)
    (hm : 1 ≤ m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k)
    {z : X} {L : ℝ} (hL : 0 < L)
    (hric : ∀ x ∈ ball z L, ∀ v : TangentSpace (𝓡 m) x,
      -(((m:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v)
    {A : Set X} (hA : MeasurableSet A) (hsub : A ⊆ ball z L)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ plan : Measure (X × X), plan.map Prod.fst = g.volumeMeasure.restrict A ∧
      plan.map Prod.snd ≤ (ENNReal.ofReal (Real.exp (k*L)^(m-1)) * ENNReal.ofReal (t^m)⁻¹) •
        g.volumeMeasure.restrict (ball z L) ∧
      ∀ᵐ p ∂plan, dist p.1 p.2 = (1-t) * dist p.1 z ∧ dist p.2 z = t * dist p.1 z := by
  obtain ⟨plan,hfst,hsnd,hgeo⟩ :=
    measureContraction_sharp D hm hc hd hk hL hric hA hsub ht ht'
  refine ⟨plan,hfst,hsnd.trans ?_,hgeo⟩
  apply Measure.le_iff.mpr
  intro s _
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  have hle := mul_le_of_le_one_right hk (sub_le_self 1 ht.le)
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle hL.le)
  gcongr

end CheegerColding
