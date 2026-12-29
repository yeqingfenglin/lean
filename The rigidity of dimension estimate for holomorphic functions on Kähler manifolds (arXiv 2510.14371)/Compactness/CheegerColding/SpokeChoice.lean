import CheegerColding.AuxiliaryChoice
import CheegerColding.TriangleSelection

/-!
# Choosing an auxiliary vertex for the cone comparison

The endpoint condition will estimate the potential there. The penalty
on the comparison ball records the potential error at the moving point,
the error integrated along its joining segment and regularity of that
segment.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric
open scoped ENNReal

section Cost

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

structure SpokeCost (g : RiemannianMetric (m+1) X) (f : X → ℝ≥0∞) (y : X)
    (η : ℝ) (T : X → ℝ≥0∞) : Prop where
  endpoint : f y ≤ ENNReal.ofReal η
  value : ∀ x, f x ≤ T x
  joined : ∀ x, timeCost f y x ≤ T x
  regular : ∀ x, T x ≠ ⊤ → RegularRay g y x

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem SpokeCost.mono {f T T' : X → ℝ≥0∞} {y : X} {η η' : ℝ}
    (h : SpokeCost g f y η T) (hη : η ≤ η') (ht : ∀ z, T z ≤ T' z) :
    SpokeCost g f y η' T' :=
  ⟨h.endpoint.trans (ENNReal.ofReal_le_ofReal hη),fun z => (h.value z).trans (ht z),
    fun z => (h.joined z).trans (ht z),fun z hz => h.regular z (ne_top_of_le_ne_top hz (ht z))⟩

end Cost

theorem uniform_spoke (m : ℕ) {R ρ β : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R/2) (hβ : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {X : Type*} [MetricSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
      {g : RiemannianMetric (m+1) X} (D : LeviCivitaData g),
    MetricComplete g → (∀ x y, dist x y = (g.edist x y).toReal) →
    ∀ {k : ℝ}, 0 ≤ k → k ≤ 1 →
    (∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v) →
    ∀ {o : X} {f : X → ℝ≥0∞}, Continuous f →
    (∫⁻ z in ball o (3*(3*R)), f z ∂g.volumeMeasure) ≤
      ENNReal.ofReal δ * g.volumeMeasure (ball o (3*(3*R))) →
    ∀ y ∈ closedBall o (R/2), ∃ y' ∈ ball y ρ, ∃ T,
      Measurable T ∧ SpokeCost g f y' β T ∧
      (∫⁻ w in ball o (3*R), T w ∂g.volumeMeasure) ≤ ENNReal.ofReal (2*β) *
        g.volumeMeasure (ball o (3*R)) := by
  have hR : 0 < R := by linarith
  let W := growthConstant (m+1) 1 (4*(3*R)) ρ
  obtain ⟨θ,hθ,hpair⟩ := uniform_time_cost m (show 0 < 3*R by positivity)
    (half_pos hβ) (ENNReal.ofReal W) ENNReal.ofReal_ne_top
  obtain ⟨δ,hδ,hδθ,hδW⟩ := positive_ratio_scale W (half_pos hβ) hθ
  refine ⟨δ,hδ,?_⟩
  intro X _ _ _ _ _ _ g D hc hd k hk hk' hRic o f hf hi y hy
  let μ := g.volumeMeasure
  let _ : μ.IsOpenPosMeasure := g.volumeMeasure_isOpenPosMeasure
  let _ : ProperSpace X := proper_of_complete hc hd
  let A := ball y ρ
  let V := ball o (3*R)
  let U := ball o (3*(3*R))
  have hay : A ⊆ ball o R := ball_subset_ball' (by linarith [mem_closedBall.mp hy])
  have hav : A ⊆ V := hay.trans (ball_subset_ball (by linarith))
  have hvu : V ⊆ U := ball_subset_ball (by linarith)
  have hwa : μ U ≤ ENNReal.ofReal W * μ A := endpoint_volume_ratio D hc hd hk hk' hRic hρ
    (by linarith : ρ ≤ 3*R) (closedBall_subset_closedBall (by linarith : R/2 ≤ 3*R) hy)
  have hwv := hwa.trans (mul_le_mul_right (measure_mono hav) _)
  have ha := (isOpen_ball.measure_pos μ (nonempty_ball.mpr hρ : A.Nonempty)).ne'
  have hv := (isOpen_ball.measure_pos μ (nonempty_ball.mpr (by positivity) : V.Nonempty)).ne'
  have hh := hpair D hc hd hk hk' hRic measurableSet_ball measurableSet_ball hav
    (Subset.refl V) ha hv hwa hwv hf.measurable
    (hi.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hδθ) _))
  have hbound {B : Set X} (hsub : B ⊆ U) (hw : μ U ≤ ENNReal.ofReal W * μ B) :
      (∫⁻ w in B, f w ∂μ) ≤ ENNReal.ofReal (β/2) * μ B := by
    refine (lintegral_mono_set hsub).trans (hi.trans ((mul_le_mul_right hw _).trans ?_))
    rw [← mul_assoc]
    exact mul_le_mul_left hδW _
  obtain ⟨z,hz,hf',ht⟩ := select_endpoint hf.measurable measurableSet_ball hβ
    measure_ball_lt_top.ne measure_ball_lt_top.ne (hbound (hav.trans hvu) hwa) hh
  obtain ⟨T,hT,hfT,htT,hr,hI⟩ := exists_radial_cost hc hd hR (hay hz) hf
  refine ⟨z,hz,T,hT,⟨hf',hfT,htT,hr⟩,?_⟩
  rw [hI]
  have hfv := (hbound hvu hwv).trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (half_le_self hβ.le)) _)
  refine (add_le_add hfv ht).trans_eq ?_
  rw [← add_mul,← ENNReal.ofReal_add hβ.le hβ.le,two_mul]

end CheegerColding