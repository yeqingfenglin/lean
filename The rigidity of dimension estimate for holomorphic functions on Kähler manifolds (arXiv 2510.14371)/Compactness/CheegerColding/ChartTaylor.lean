import CheegerColding.GramParseval
import CheegerColding.ApproximateFrame

/-!
# Taylor control of the distortion of a coordinate map

The distance error is the sum of an initial Gram error and an
integrated Hessian error along one regular segment.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

def frameMap {X : Type*} {n : ℕ} (u : Fin n → X → ℝ) (p : X) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => u i p)

theorem norm_le_components {m : ℕ} {w : EuclideanSpace ℝ (Fin (m+1))}
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |w i| ≤ a) : ‖w‖ ≤ ((m+1:ℕ):ℝ)*a := by
  have hm : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin (m+1), a^2 := Finset.sum_le_sum fun i _ => by
      simpa using pow_le_pow_left₀ (abs_nonneg (w i)) (h i) 2
    _ = ((m+1:ℕ):ℝ)*a^2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hm]) (sq_nonneg _)

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {o p x : X} {L η : ℝ} {u : Fin (m+1) → X → ℝ}
  {γ : ℝ → X}

theorem approximate_direction (D : LeviCivitaData g) (u : Fin (m+1) → X → ℝ)
    (hg : coordinateGram D u p ≤ 1/2)
    (hl : ∀ i, g.tangentNorm p (D.gradient (u i) p) ≤ L)
    (y : X) (hy : y = p) (w : TangentSpace (𝓡 (m+1)) y) :
    |(∑ i, (mvfderiv (𝓡 (m+1)) (u i) y w)^2) - (g.tangentNorm y w)^2| ≤
      2*L^2*coordinateGram D u p*(g.tangentNorm y w)^2 := by
  subst y
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let v (i) := D.gradient (u i) p
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 (m+1)) p) = m+1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+1))) = m+1
    simp
  have hv : gramError v ≤ 1/2 := hg
  have hm (i) : ‖v i‖ ≤ L := hl i
  simp_rw [← D.inner_gradient]
  exact gram_parseval hdim hv hm w

theorem SmoothSegment.frame_distance (h : SmoothSegment g p x γ) (hpx : UniqueInterpolation p x)
    (D : LeviCivitaData g) (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i))
    (hg : coordinateGram D u p ≤ 1/2)
    (hl : ∀ i, g.tangentNorm p (D.gradient (u i) p) ≤ L)
    {E : X → ℝ} (he : Continuous E) (hn : ∀ y, 0 ≤ E y)
    (hb : ∀ i y, Real.sqrt (hessianSq D (u i) y) ≤ E y) :
    |dist (frameMap u p) (frameMap u x) - dist p x| ≤
      (2*L^2*coordinateGram D u p + ((m+1:ℕ):ℝ)*dist p x *
        (timeCost (fun z => ENNReal.ofReal (E z)) p x).toReal)*dist p x := by
  let w : EuclideanSpace ℝ (Fin (m+1)) := WithLp.toLp 2 fun i => deriv (u i ∘ γ) 0
  let T := (timeCost (fun z => ENNReal.ofReal (E z)) p x).toReal
  have h₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hnorm : |‖w‖ - dist p x| ≤ 2*L^2*coordinateGram D u p*dist p x := by
    apply abs_norm_error (norm_nonneg _) dist_nonneg
    rw [EuclideanSpace.real_norm_sq_eq]
    have h₁ (i) := (h.chain_deriv h₀ (((hu i) _).mdifferentiableAt (by simp))).deriv
    change |(∑ i, (deriv (u i ∘ γ) 0)^2) - _| ≤ _
    simp_rw [h₁]
    have ha := approximate_direction D u hg hl _ h.start (mfderiv 𝓘(ℝ,ℝ) (𝓡 (m+1)) γ 0 1)
    rwa [h.speed 0 h₀] at ha
  have ht : 0 ≤ T := ENNReal.toReal_nonneg
  have hv : ‖frameMap u x - frameMap u p - w‖ ≤ ((m+1:ℕ):ℝ)*(dist p x^2*T) := by
    apply norm_le_components (by positivity)
    intro i
    exact (h.first_order hpx D (hu i) he hn (fun _ _ => hb i _)).2
  rw [dist_comm (frameMap u p),dist_eq_norm]
  exact (abs_sub_le _ ‖w‖ _).trans
    ((add_le_add ((abs_norm_sub_norm_le _ _).trans hv) hnorm).trans_eq (by unfold T; ring))

end CheegerColding
