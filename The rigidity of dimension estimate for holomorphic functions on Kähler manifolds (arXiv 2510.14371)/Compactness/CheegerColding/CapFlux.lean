import CheegerColding.CapTest
import CheegerColding.TorsionTest
import CheegerColding.HarmonicDefect

/-!
# The integrated radial flux of the torsion test

A single cap with twice the test radius majorizes the test uniformly.
Only a weighted difference of the first two radial moments enters the
upper bound, along with a curvature correction.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

variable {o : X} {F : X → ℝ} {R ε k : ℝ} {D : LeviCivitaData g}

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem squaredFlux_zero (D : LeviCivitaData g) (o : X)
    {x : X} (hx : x ∉ tsupport F) : squaredFlux D o F x = 0 := by
  simp [squaredFlux,radialPair_zero D o hx,image_eq_zero_of_notMem_tsupport hx]

theorem TorsionTest.squaredFlux_integrable (h : TorsionTest D o R ε F) :
    Integrable (squaredFlux D o F) g.volumeMeasure := by
  have hsub : Function.support (squaredFlux D o F) ⊆ tsupport F :=
    fun _ hx => Classical.byContradiction fun hy => hx (squaredFlux_zero D o hy)
  rw [← integrableOn_iff_integrable_of_support_subset hsub]
  have hs : IsCompact (tsupport F) := h.compact
  exact ((h.smooth.continuous.continuousOn.integrableOn_compact hs).const_mul _).add
    (IntegrableOn.continuousOn_mul (continuous_const.dist continuous_id).continuousOn
      (D.integral_distance_mul_laplacian o h.smooth h.compact).1.integrableOn hs)

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem TorsionTest.cap_bound (h : TorsionTest D o R ε F) (hR : 0 < R) (x : X) :
    0 ≤ F x ∧ F x ≤ torsionBound m R / R^2 * radialCap (2*R) (dist o x) := by
  have hM := torsionBound_pos m hR
  refine ⟨(h.bounds x).1,?_⟩
  by_cases hx : x ∈ tsupport F
  · have hr : dist o x < R := by rw [dist_comm]; exact mem_ball.mp (h.support hx)
    rw [radialCap_of_le (by linarith : dist o x ≤ 2*R)]
    apply (h.bounds x).2.trans
    calc
      _ = torsionBound m R / R^2 * R^2 := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := by gcongr; linarith
  · rw [image_eq_zero_of_notMem_tsupport hx]
    unfold radialCap
    positivity

theorem TorsionTest.squaredFlux_bound (h : TorsionTest D o R ε F)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    (hR : 0 < R) :
    (∫ x in ball o R, squaredFlux D o F x ∂g.volumeMeasure) ≤ torsionBound m R / R^2 *
      ∫ x in ball o (2*R), capError (m+1) k (2*R) (dist o x) ∂g.volumeMeasure := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let C := torsionBound m R / R^2
  let A := fun x => capError (m+1) k (2*R) (dist o x)
  have hA : Continuous A := (capError_continuous _ _ _).comp (continuous_const.dist continuous_id)
  have hz (x : X) (hx : x ∉ ball o (2*R)) : A x = 0 :=
    capError_zero _ _ (le_of_not_gt fun ht => hx (mem_ball.mpr (by rwa [dist_comm])))
  have hs : HasCompactSupport A := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o (2*R))
    exact fun x hx => ball_subset_closedBall (Classical.byContradiction fun hn => hx (hz x hn))
  have hi := (hA.integrable_of_hasCompactSupport (μ := g.volumeMeasure) hs).const_mul C
  have hf := h.squaredFlux_integrable
  have hsf : HasCompactSupport (squaredFlux D o F) := by
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport F) from h.compact)
    exact fun x hx => Classical.byContradiction fun hn => hx (squaredFlux_zero D o hn)
  have ht := integral_rayTestMajorant_nonneg D hm hc hk hRic o (hi.sub hf)
    ((hs.mul_left (f := fun _ => C)).sub hsf) (cap_rayTest D hd hk h.smooth (h.cap_bound hR))
  simp only [Pi.sub_apply] at ht
  rw [integral_sub hi hf,integral_const_mul,sub_nonneg] at ht
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => squaredFlux_zero D o (fun hy => hx (h.support hy))),
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact ht

end CheegerColding