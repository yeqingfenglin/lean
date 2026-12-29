import CheegerColding.CoefficientDerivative
import CheegerColding.DifferenceEnergy

/-!
# Testing harmonic coordinates with a polynomial weight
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
  {D : LeviCivitaData g} {j : ℕ} {o : X} {u : Fin j → X → ℝ} {L η R C : ℝ}
  {χ : X → ℝ} {v : Fin j → ℝ}

theorem green_mean (D : LeviCivitaData g) (o : X) {f w : X → ℝ}
    (hf : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ f) (hf' : HasCompactSupport f)
    (hh : ∀ x ∈ ball o 5, D.laplacian f x = 0)
    (hw : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ w)
    (hχ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ χ) (hs : tsupport χ ⊆ ball o 5) :
    MeanBound g.volumeMeasure (ball o 5)
      (fun x => χ x * mvfderiv (𝓡 (m+1)) w x (D.gradient f x) +
        w x * mvfderiv (𝓡 (m+1)) χ x (D.gradient f x)) 0 := by
  have h := green_difference D hf hf' (hf.sub hw) hχ (fun x hx => hh x (hs hx)) o
  simp only [sub_sub_cancel] at h
  refine ⟨h.1.integrableOn,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,h.2,zero_mul]
  intro x hx
  have ht : x ∉ tsupport χ := fun h => hx (hs h)
  rw [image_eq_zero_of_notMem_tsupport ht,← D.inner_gradient χ,
    D.gradient_eq_zero_of_notMem_tsupport ht]
  simp

def coefficientCost (C L R : ℝ) := C * (2 * L^2) * (1+1) + C * (R * L)

variable [ProperSpace X]

theorem HarmonicCoordinates.weighted_mean (h : HarmonicCoordinates D o L η u)
    (hL : 0 ≤ L) (hC : GramBounds j L C)
    (hχ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ χ) (hs : tsupport χ ⊆ ball o 5)
    (hq : ∀ x, χ x ∈ Icc 0 1) (hg : ∀ x, g.tangentNorm x (D.gradient χ x) ≤ R)
    {w : X → ℝ} (hw : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ w) (hw' : ∀ x, w x ∈ Icc 0 1)
    (hv : ‖v‖ ≤ 1) (i : Fin j) :
    MeanBound g.volumeMeasure (ball o 5) (fun x => weightedCoefficient D u χ v i x *
      mvfderiv (𝓡 (m+1)) w x (D.gradient (u i) x)) (coefficientCost C L R) := by
  let a := weightedCoefficient D u χ v i
  have ha := weightedCoefficient_smooth D h.smooth hχ v i
  have hs' : tsupport a ⊆ ball o 5 := tsupport_mul_subset_left.trans hs
  have ht := green_mean D o (h.smooth i) (h.compact i) (h.harmonic i) hw ha hs'
  have hc := hC.pos
  have hcst (t) := MeanBound.const (μ := g.volumeMeasure) (S := ball o 5) measure_ball_lt_top.ne t
  have hm := ht.add ((((hcst 1).add h.hess).mul (by positivity : 0 ≤ C * (2*L^2))).add
    (hcst (C*(R*L))))
  rw [zero_add] at hm
  apply hm.mono measurableSet_ball
  · let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hd : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞
        (fun x => g.inner x (D.gradient w x) (D.gradient (u i) x)) :=
      fun x => (D.contMDiffAt_gradient (hw x)).inner_bundle (D.contMDiffAt_gradient (h.smooth i x))
    simp_rw [← D.inner_gradient w]
    exact integrable_ball_of_continuous (ha.continuous.mul hd.continuous) _ _
  intro x hx
  have hb := coefficient_derivative_bound D hL hC h.smooth (fun l => h.lip l x hx)
    hχ (hq x) (hg x) hv i
  have hp := (mul_le_of_le_one_left (abs_nonneg _) (hw' x).2).trans hb
  rw [← abs_of_nonneg (hw' x).1,← abs_mul] at hp
  rw [add_assoc]
  exact le_add_of_nonneg_right (neg_le_iff_add_nonneg.mp (abs_le.mp hp).1)

end CheegerColding