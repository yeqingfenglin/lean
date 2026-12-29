import CheegerColding.SegmentTaylor

/-!
# First variation on a regular spoke

The radial distance is differentiable at the final point. Its derivative
on the incoming minimizing segment is known on a one-sided neighborhood,
which suffices to identify the full tangent vector.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

theorem norm_equality_velocity {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v w : V) {d : ℝ}
    (hv : ‖v‖ = d) (hw : ‖w‖ ≤ 1) (he : inner ℝ w v = d) :
    v = d • w := by
  have hd : 0 ≤ d := hv ▸ norm_nonneg _
  have h : ‖v - d • w‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hv, real_inner_smul_right, real_inner_comm, he,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hd,mul_pow]
    have hw₂ := pow_le_pow_left₀ (norm_nonneg w) hw 2
    linarith only [mul_le_mul_of_nonneg_left hw₂ (sq_nonneg d)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

variable {y z : X} {γ : ℝ → X}

theorem SmoothSegment.radial_deriv (h : SmoothSegment g y z γ) (D : LeviCivitaData g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hreg : RegularRay g y z)
    {u : X → ℝ} (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u) :
    deriv (u ∘ γ) 1 = dist y z * radialPair D y u z := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let r (x : X) := (g.edist y x).toReal
  have hmd : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) r (γ 1) := by
    rw [h.finish]; exact hreg.2
  have hunit := D.gradient_norm_le_of_distance_lipschitz zero_le_one
    (fun x z => by simpa only [one_mul] using g.abs_toReal_edist_sub_le y x z) hmd
  let v := mfderiv 𝓘(ℝ,ℝ) (𝓡 (m+1)) γ 1 1
  let w := D.gradient r (γ 1)
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hcal : HasDerivWithinAt (r ∘ γ) (dist y z) (Icc 0 1) 1 := by
    have hlin : HasDerivAt (fun s : ℝ => s * dist y z) (dist y z) 1 := by
      simpa using (hasDerivAt_id' (1:ℝ)).mul_const (dist y z)
    apply hlin.hasDerivWithinAt.congr_of_mem _ h1
    intro s hs
    change (g.edist y (γ s)).toReal = s * dist y z
    rw [← hd,(h.legs s hs).1]
  have hdiff := uniqueDiffOn_Icc zero_lt_one 1 h1
  have hinner := ((h.chain_deriv h1 hmd).hasDerivWithinAt.derivWithin hdiff).symm.trans
    (hcal.derivWithin hdiff)
  rw [← D.inner_gradient] at hinner
  have hv : v = dist y z • w :=
    norm_equality_velocity v w (h.speed 1 h1) hunit hinner
  rw [(h.chain_deriv h1 ((hu _).mdifferentiableAt (by simp))).deriv]
  change mvfderiv (𝓡 (m+1)) u (γ 1) v = _
  rw [hv,map_smul,smul_eq_mul,← D.inner_gradient,g.symm]
  change dist y z * g.inner (γ 1) (D.gradient r (γ 1)) (D.gradient u (γ 1)) = _
  rw [D.inner_gradient,h.finish]
  rfl

theorem RegularRay.taylor_sq (h : RegularRay g y z) (D : LeviCivitaData g)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {u : X → ℝ} (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u)
    (ht : timeCost (fun x => ENNReal.ofReal (splittingError D u x)) y z ≠ ⊤) :
    (dist y z * radialPair D y u z - (u z - u y))^2 ≤
      dist y z ^ 4 * (timeCost (fun x => ENNReal.ofReal (splittingError D u x)) y z).toReal := by
  obtain ⟨γ,hγ⟩ := smoothSegment_of_complete hc hd y z
  have hle := hγ.taylor h.1 D hu
  rw [hγ.radial_deriv D hd h hu] at hle
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) hle
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hr
  exact hr

end CheegerColding
