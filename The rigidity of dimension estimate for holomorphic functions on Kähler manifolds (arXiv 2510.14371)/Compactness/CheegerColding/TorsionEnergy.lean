import CheegerColding.CapFlux

/-!
# Energy and height defects for quadratic potentials

Subtracting the signed weak flux before integrating keeps the height
error with a positive coefficient. The remaining terms are radial
moments and the global Dirichlet energy inequality.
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

theorem TorsionTest.integral_energy_le (h : TorsionTest D o R ε F) :
    (∫ x in ball o R, energy D F x ∂g.volumeMeasure) ≤
      ((m:ℝ)+1) * ∫ x in ball o R, F x ∂g.volumeMeasure := by
  have he (x : X) (hx : x ∉ ball o R) : energy D F x = 0 := by
    have hy : x ∉ tsupport F := fun ha => hx (h.support ha)
    simp [energy,D.gradient_eq_zero_of_notMem_tsupport hy]
  have hf (x : X) (hx : x ∉ ball o R) : F x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ha => hx (h.support ha))
  have hi := h.smooth.continuous.integrable_of_hasCompactSupport (μ := g.volumeMeasure) h.compact
  have hu := integral_mono (hi.const_mul (-((m:ℝ)+1)))
    (D.integrable_mul_laplacian h.smooth h.smooth h.compact)
    (fun x => (mul_le_mul_of_nonneg_right (h.laplace x) (h.bounds x).1).trans_eq (mul_comm _ _))
  rw [integral_const_mul,D.integral_mul_laplacian h.smooth h.smooth h.compact,neg_mul,
    neg_le_neg_iff] at hu
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero he,
    setIntegral_eq_integral_of_forall_compl_eq_zero hf]
  exact hu

def torsionDefect (D : LeviCivitaData g) (o : X) (R ε : ℝ) (F : X → ℝ) (x : X) :=
  energy D F x + dist o x ^ 2 + 2 * dist o x * radialPair D o F x +
    ((m:ℝ)+1) * (F x - (R^2 - dist o x ^ 2)/2 + ε)

theorem TorsionTest.defect_lower (h : TorsionTest D o R ε F) :
    ∀ᵐ x ∂g.volumeMeasure,
      (g.tangentNorm x (D.gradient F x) - dist o x)^2 + (F x - (R^2 - dist o x ^ 2)/2 + ε) ≤
      torsionDefect D o R ε F x := by
  filter_upwards [ae_radialPair_le D o] with x hx
  have hg := mul_le_mul_of_nonneg_left (abs_le.mp (hx F)).1 (dist_nonneg (x := o) (y := x))
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
    (show 0 ≤ F x - (R^2 - dist o x ^ 2)/2 + ε by linarith only [h.lower x])
  unfold torsionDefect
  linarith only [hg,ht,gradNorm_sq D F x]

theorem TorsionTest.defect_nonneg (h : TorsionTest D o R ε F) :
    ∀ᵐ x ∂g.volumeMeasure, 0 ≤ torsionDefect D o R ε F x := by
  filter_upwards [h.defect_lower] with x hx
  exact le_trans (add_nonneg (sq_nonneg _) (by linarith only [h.lower x])) hx

/-- A bound written entirely in terms of the distribution of radii. -/
def torsionMomentBound (m : ℕ) (k R ε : ℝ) (μ : Measure X) (o : X) :=
  (1+((m:ℝ)+1)/2)*(∫ x in ball o R, dist o x ^ 2 ∂μ) +
    μ.real (ball o R) * (((m:ℝ)+1)*(ε-R^2/2)) +
    2 * (torsionBound m R / R^2 *
      ∫ x in ball o (2*R), capError (m+1) k (2*R) (dist o x) ∂μ)

set_option maxHeartbeats 600000 in
theorem TorsionTest.integral_defect (h : TorsionTest D o R ε F)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    (hR : 0 < R) :
    IntegrableOn (torsionDefect D o R ε F) (ball o R) g.volumeMeasure ∧
    (∫ x in ball o R, torsionDefect D o R ε F x ∂g.volumeMeasure) ≤
      torsionMomentBound m k R ε g.volumeMeasure o := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let n := (m:ℝ)+1
  let μ := g.volumeMeasure.restrict (ball o R)
  have hi : Integrable (energy D F) μ :=
    (D.integrable_inner_gradient h.smooth h.smooth h.compact).integrableOn
  have hj : Integrable F μ :=
    (h.smooth.continuous.integrable_of_hasCompactSupport h.compact).integrableOn
  have ha := hi.sub' (hj.const_mul n)
  have hb := (show Integrable (squaredFlux D o F) μ from h.squaredFlux_integrable.integrableOn).const_mul 2
  have hc' : Integrable (fun x => dist o x ^ 2) μ :=
    ((continuous_const.dist continuous_id).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall o R) |>.mono_set ball_subset_closedBall
  have hd' : Integrable (fun _ => n*(ε-R^2/2)) μ :=
    (continuousOn_const.integrableOn_compact
      (isCompact_closedBall o R)).mono_set ball_subset_closedBall
  have heq : torsionDefect D o R ε F = fun x =>
      (energy D F x - n * F x) + 2 * squaredFlux D o F x +
      (1+n/2)*dist o x ^ 2 + n*(ε-R^2/2) := by
    ext x
    unfold torsionDefect squaredFlux n
    ring
  have hg := hc'.const_mul (1+n/2)
  have hab : Integrable (fun x => energy D F x - n * F x + 2 * squaredFlux D o F x) μ :=
    ha.add hb
  have habg : Integrable (fun x => energy D F x - n * F x + 2 * squaredFlux D o F x +
      (1+n/2)*dist o x ^ 2) μ := hab.add hg
  rw [heq]
  dsimp only
  refine ⟨habg.add hd',?_⟩
  rw [integral_add habg hd',setIntegral_const,smul_eq_mul,integral_add hab hg,
    integral_add ha hb,integral_sub hi (hj.const_mul n),integral_const_mul,integral_const_mul,
    integral_const_mul]
  unfold torsionMomentBound
  dsimp only [μ,n]
  linarith only [h.integral_energy_le,h.squaredFlux_bound hm hc hd hk hRic hR]

end CheegerColding