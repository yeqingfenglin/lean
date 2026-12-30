import PoincareLib.Geometry.Riemannian.Measure.Balls
import KahlerRigidity.ExtremalSplitGaussian
import KahlerRigidity.ChengYau
import KahlerRigidity.LiuRicci
import PoincareLib.Geometry.Riemannian.ScalarOperators.Divergence.Regularity

/-!
# Heat densities and polynomially bounded harmonic functions

The frequency argument needs a smooth positive heat solution with
polynomial moments of the natural parabolic order. Its hypotheses
do not require any global curvature bound.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit

open PoincareMT PoincareMT.LeviCivitaData MeasureTheory
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 m)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 m)


def energy (D : LeviCivitaData g) (u : X → ℝ) (x : X) : ℝ :=
  g.inner x (D.gradient u x) (D.gradient u x)

theorem inner_nonneg (g : RiemannianMetric m X) (x : X) (w : TX x) :
    0 ≤ g.inner x w w := by
  by_cases hw : w = 0
  · simp [hw]
  · exact (g.pos x w hw).le

theorem energy_nonneg (D : LeviCivitaData g) (u : X → ℝ) (x : X) :
    0 ≤ energy D u x := inner_nonneg g x _

theorem energy_smooth (D : LeviCivitaData g) {u : X → ℝ}
    (hu : ContMDiff IR R ∞ u) : ContMDiff IR R ∞ (energy D u) :=
  D.contMDiff_inner_gradient hu hu

variable [MeasurableSpace X] [BorelSpace X]

structure HeatDensity (D : LeviCivitaData g) (p : X) (H : ℝ × X → ℝ) : Prop where
  smooth : ContMDiffOn (𝓘(ℝ,ℝ).prod IR) R ∞ H (Ioi 0 ×ˢ univ)
  positive : ∀ t, 0 < t → ∀ x, 0 < H (t,x)
  equation : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => H (s,x))
    (D.laplacian (fun y => H (t,y)) x) t
  moment : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t →
    Integrable (fun x => dist p x ^ k * H (t,x)) g.volumeMeasure ∧
      (∫ x, dist p x ^ k * H (t,x) ∂g.volumeMeasure) ≤ C * (Real.sqrt t)^k

theorem HeatDensity.smoothAt {H : ℝ × X → ℝ} {p : X}
    (h : HeatDensity D p H) {t : ℝ} (ht : 0 < t) (x : X) :
    ContMDiffAt (𝓘(ℝ,ℝ).prod IR) R ∞ H (t,x) :=
  h.smooth.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)

theorem HeatDensity.slice {H : ℝ × X → ℝ} {p : X}
    (h : HeatDensity D p H) {t : ℝ} (ht : 0 < t) :
    ContMDiff IR R ∞ (fun y => H (t,y)) :=
  fun x => (h.smoothAt ht x).comp _ (contMDiffAt_const.prodMk contMDiffAt_id)

theorem HeatDensity.moment_even {H : ℝ × X → ℝ} {p : X}
    (h : HeatDensity D p H) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t →
      Integrable (fun x => dist p x ^ (2*d) * H (t,x)) g.volumeMeasure ∧
      (∫ x, dist p x ^ (2*d) * H (t,x) ∂g.volumeMeasure) ≤ C * t^d := by
  obtain ⟨C,hC,hm⟩ := h.moment (2*d)
  refine ⟨C,hC,fun t ht => ?_⟩
  simpa only [pow_mul (Real.sqrt t),Real.sq_sqrt ht.le] using hm t ht

/-- The moment input follows from the one-sided Gaussian estimate and
scale-invariant upper volume comparison. -/
theorem heatDensity_of_gaussian {H : ℝ × X → ℝ} {p : X}
    (hsm : ContMDiffOn (𝓘(ℝ,ℝ).prod IR) R ∞ H (Ioi 0 ×ˢ univ))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < H (t,x))
    (heq : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => H (s,x))
      (D.laplacian (fun y => H (t,y)) x) t)
    (hb : ∀ r > 0, 0 < g.volumeMeasure.real (Metric.ball p r) ∧
      g.volumeMeasure (Metric.ball p r) < ⊤)
    (hg : ∀ r s : ℝ, 0 < r → r ≤ s → g.volumeMeasure.real (Metric.ball p s) ≤
      (s/r)^m * g.volumeMeasure.real (Metric.ball p r))
    {A : ℝ} (hA : 0 < A) (hgauss : ∀ t, 0 < t → ∀ y, H (t,y) ≤
      A / g.volumeMeasure.real (Metric.ball p (Real.sqrt t)) *
        Real.exp (-dist p y^2/(192*t))) : HeatDensity D p H := by
  refine ⟨hsm,hpos,heq,?_⟩
  intro k
  have hs : 0 < ∑' j : ℕ, ((j:ℝ)+1)^(m+k) * Real.exp (-(j:ℝ)^2 / 192) := by
    simpa only [zero_mul,zero_sub,neg_div] using
      (Poincare.MeasureTheory.GaussianMoment.tsum_weight_pos (m+k) 0
        (show (0:ℝ)<192 by norm_num))
  refine ⟨_,mul_pos hA hs,?_⟩
  intro t ht
  have hcont : Continuous (fun y => H (t,y)) :=
    hsm.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨ht,mem_univ _⟩)
  let F := fun y => dist p y ^ k * H (t,y)
  have hF : Continuous F := (continuous_const.dist continuous_id).pow _ |>.mul hcont
  have hF' (y : X) : ‖F y‖ = F y :=
    Real.norm_of_nonneg (mul_nonneg (by positivity) (hpos t ht y).le)
  have hr := Real.sqrt_pos.mpr ht
  obtain ⟨hi,hb'⟩ := gaussian_moment g.volumeMeasure p m k hA.le hr (hb _ hr).1
    (fun s h => (hb s h).2) (fun s => hg _ s hr) hF.aestronglyMeasurable
    (fun y => by
      rw [hF',Real.sq_sqrt ht.le,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgauss t ht y) (by positivity))
  simp only [hF'] at hb'
  exact ⟨hi,hb'⟩

end KahlerRigidity.ExtremalSplit
