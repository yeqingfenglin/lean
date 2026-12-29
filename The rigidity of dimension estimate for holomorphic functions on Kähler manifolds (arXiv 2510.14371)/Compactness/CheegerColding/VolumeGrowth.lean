import CheegerColding.RicciTransport
import PoincareLib.Geometry.Riemannian.Heat.Energy.VolumeSupport
import PoincareLib.Geometry.Riemannian.Measure.LocalFinite

/-! # Relative volume growth from radial contraction -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Metric Set PoincareMT
open scoped Manifold ContDiff Bundle ENNReal

namespace CheegerColding

/-- Euclidean power growth with an exponential curvature correction. -/
def growthConstant (n : ℕ) (k L r : ℝ) : ℝ :=
  Real.exp (k*L)^(n-1) * ((r/L)^n)⁻¹

theorem growthConstant_nonneg (n : ℕ) (k : ℝ) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    0 ≤ growthConstant n k L r := by unfold growthConstant; positivity

variable {n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X}

/-- The pole and the outer radius can vary freely. No lower bound on
the volume of the unit ball occurs in this comparison. -/
theorem volume_growth (D : LeviCivitaData g)
    (hn : 1 ≤ n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k)
    {z : X} {r L : ℝ} (hr : 0 < r) (hrL : r ≤ L)
    (hric : ∀ x ∈ ball z L, ∀ v : TangentSpace (𝓡 n) x,
      -(((n:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v) :
    g.volumeMeasure (ball z L) ≤
      ENNReal.ofReal (growthConstant n k L r) * g.volumeMeasure (ball z r) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have hL := hr.trans_le hrL
  have ht : 0 < r/L := by positivity
  obtain ⟨plan,hfst,hsnd,hgeo⟩ := measureContraction_of_ricci D hn hc hd hk hL hric
    measurableSet_ball (Subset.refl _) ht ((div_le_one hL).mpr hrL)
  have hmem : ∀ᵐ a ∂plan, a.1 ∈ ball z L := by
    apply (ae_map_iff measurable_fst.aemeasurable measurableSet_ball).mp
    rw [hfst]
    exact ae_restrict_mem measurableSet_ball
  have him : (univ : Set (X × X)) ≤ᵐ[plan] Prod.snd ⁻¹' ball z r := by
    filter_upwards [hmem,hgeo] with a ha he _
    change dist a.2 z < r
    rw [he.2]
    exact (mul_lt_mul_of_pos_left (mem_ball.mp ha) ht).trans_eq (div_mul_cancel₀ _ hL.ne')
  have heq : g.volumeMeasure (ball z L) = plan univ := by
    have h := congrArg (fun μ : Measure X => μ univ) hfst
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter] using h.symm
  rw [heq,growthConstant,ENNReal.ofReal_mul (by positivity)]
  have hbound := Measure.le_iff'.mp hsnd (ball z r)
  rw [Measure.map_apply measurable_snd measurableSet_ball, Measure.smul_apply,
    smul_eq_mul,Measure.restrict_apply measurableSet_ball,
    inter_eq_left.mpr (ball_subset_ball hrL)] at hbound
  exact (measure_mono_ae him).trans hbound

end CheegerColding
