import CheegerColding.HeightMean

/-!
# An energy comparison with smooth Lipschitz functions

The harmonic term in the expansion of the energy difference is a
boundary term controlled by the first derivative of a cutoff.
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
  {D : LeviCivitaData g} {o : X} {δ : ℝ} {u v f χ : X → ℝ}

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem gradient_subtract (D : LeviCivitaData g)
    (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u)
    (hv : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ v) (x : X) :
    D.gradient (fun y => u y - v y) x = D.gradient u x - D.gradient v x := by
  apply (g.inner_isInvertible x).injective
  ext w
  rw [map_sub,sub_apply,D.inner_gradient,D.inner_gradient,D.inner_gradient,
    mvfderiv_fun_sub ((hu x).mdifferentiableAt (by simp)) ((hv x).mdifferentiableAt (by simp))]
  rfl

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem gradient_difference_energy (D : LeviCivitaData g)
    (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u)
    (hv : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ v) (x : X) :
    energy D (fun y => u y - v y) x =
      2 * mvfderiv (𝓡 (m+1)) (fun y => u y - v y) x (D.gradient u x) +
        energy D v x - energy D u x := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [← D.inner_gradient,← gradNorm_sq,← gradNorm_sq,← gradNorm_sq,gradient_subtract D hu hv]
  let a := D.gradient u x
  let b := D.gradient v x
  change ‖a-b‖^2 = 2 * inner ℝ (a-b) a + ‖b‖^2 - ‖a‖^2
  rw [norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm b a]
  ring

theorem green_difference (D : LeviCivitaData g)
    (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u) (hu' : HasCompactSupport u)
    (hv : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ v)
    (hχ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ χ)
    (hh : ∀ x ∈ tsupport χ, D.laplacian u x = 0) (o : X) :
    let w := fun y => u y - v y
    let F := fun x => χ x * mvfderiv (𝓡 (m+1)) w x (D.gradient u x) +
      w x * mvfderiv (𝓡 (m+1)) χ x (D.gradient u x)
    Integrable F g.volumeMeasure ∧ (∫ x, F x ∂g.volumeMeasure) = 0 := by
  let w := fun y => u y - v y
  let φ := fun y => χ y * w y
  have hw : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ w := hu.sub hv
  have hφ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ φ := hχ.mul hw
  obtain ⟨hi,he⟩ := green_distance_test D o hu hu' (fun y _ => φ y) hφ.continuous
    (by intro a e r; exact (smooth_in_chart hφ a).comp (e a,r) contDiffAt_fst)
  have hz : (fun x => φ x * D.laplacian u x) = fun _ => (0:ℝ) := by
    ext x
    by_cases hx : x ∈ tsupport χ
    · simp [hh x hx]
    · simp [φ, image_eq_zero_of_notMem_tsupport hx]
  rw [hz,integral_zero,eq_neg_iff_add_eq_zero,zero_add] at he
  have hF : (fun x => mvfderiv (𝓡 (m+1)) φ x (D.gradient u x)) = fun x =>
      χ x * mvfderiv (𝓡 (m+1)) w x (D.gradient u x) +
        w x * mvfderiv (𝓡 (m+1)) χ x (D.gradient u x) := by
    ext x
    unfold φ
    rw [mvfderiv_fun_mul ((hχ x).mdifferentiableAt (by simp))
      ((hw x).mdifferentiableAt (by simp))]
    simp only [add_apply,smul_apply,smul_eq_mul]
  rw [hF] at hi he
  exact ⟨hi,he⟩

end CheegerColding