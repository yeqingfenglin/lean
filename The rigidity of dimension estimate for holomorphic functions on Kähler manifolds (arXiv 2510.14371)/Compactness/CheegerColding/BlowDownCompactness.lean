import CheegerColding.MeasuredCompactness
import CheegerColding.BlowDownGeometry
import CheegerColding.BlowDownReturn

/-!
# Measured compactness in the original manifold

The samples, centers, scales, inverse maps and normalized integrals are
all expressed in the original metric and volume. In particular the
normalizing ball follows the center. The assertions for tests and for
moving balls use the same subsequence.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

open CompactlySupported CompactlySupportedContinuousMap
open PoincareMT RiemannianMetric

universe u
variable {m : ℕ} {X : Type u} [MetricSpace X] [MeasurableSpace X]
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] {o : Z}

/-- Pointed convergence with the original volume divided by the volume
of the ball of radius one in the rescaled metric. The maps back to the
limit are measurable, even if the sample maps need not be. -/
structure NormalizedLimit (o : Z) (μ : Measure X) (ν : Measure Z)
    (r : ℕ → Ioi (0 : ℝ)) (f : ℕ → Z → X) : Prop where
  metric : Approximates o r f
  regular : ν.Regular
  support : ν.IsOpenPosMeasure
  unit : ν (ball o 1) = 1
  spheres : ∀ z : Z, ∀ R : ℝ, 0 < R → ν (sphere z R) = 0
  balls : ∀ z : Z, ∀ R : ℝ, 0 < R → ∀ q : ℕ → X,
    Tendsto (fun i => dist (q i) (f i z) / (r i).val) atTop (𝓝 0) →
    ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 R) →
    Tendsto (fun i => μ.real (ball (q i) ((r i).val * s i)) /
      μ.real (ball (f i o) (r i).val)) atTop (𝓝 (ν.real (ball z R)))
  tests : ∃ a : ℕ → X → Z, (∀ i, Measurable (a i)) ∧
    (∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : X, dist x (f i o) ≤ (r i).val * R → ∀ z ∈ closedBall o R,
        |dist (a i x) z - dist x (f i z) / (r i).val| ≤ ε) ∧
    ∀ R : ℝ, 0 < R → ∀ G : Z → ℝ, Continuous G → tsupport G ⊆ ball o R →
      Tendsto (fun i => (μ.real (ball (f i o) (r i).val))⁻¹ *
        ∫ x in ball (f i o) ((r i).val * R), G (a i x) ∂μ) atTop (𝓝 (∫ z, G z ∂ν))

section Transport

variable [ProperSpace Z] [BorelSpace Z]
    {W : ℕ → Type*} [∀ i, MetricSpace (W i)]
    [∀ i, MeasurableSpace (W i)] [∀ i, BorelSpace (W i)]
    {r : ℕ → Ioi (0 : ℝ)} {c : ℕ → X} {μ : Measure X} {ν : Measure Z}

/-- Pull a measured pointed limit of homothetic copies back to the
original space. Unit-ball normalization cancels the homothety factor. -/
theorem normalizedLimit_of_pointed (e : ∀ i, X ≃ W i)
    (he : ∀ i x y, dist (e i x) (e i y) = dist x y / (r i).val)
    (hm : ∀ i, Measurable (e i)) (N : ∀ i, RicciModel m 0 (W i))
    (hv : ∀ i, (N i).normalizedVolume (e i (c i)) =
      Measure.map (e i) ((μ (ball (c i) (r i).val))⁻¹ • μ))
    (L : PointedLimit o W (fun i => e i (c i)))
    (H : MeasuredLimit L (fun i => (N i).normalizedVolume (e i (c i))) ν)
    (hp : ν.IsOpenPosMeasure) (hu : ν (ball o 1) = 1)
    (hs : ∀ z : Z, ∀ R : ℝ, 0 < R → ν (sphere z R) = 0) :
    NormalizedLimit o μ ν r (fun i z => (e i).symm (L.sample i z)) := by
  let _ : ∀ i, ProperSpace (W i) := fun i => (N i).proper
  let f : ℕ → Z → X := fun i z => (e i).symm (L.sample i z)
  have hf (i : ℕ) (z : Z) : e i (f i z) = L.sample i z := (e i).apply_symm_apply _
  have hc (i : ℕ) : f i o = c i := by simp [f,L.base]
  let σ (i : ℕ) := (N i).normalizedVolume (e i (c i))
  change NormalizedLimit o μ ν r f
  refine ⟨approximates_of_pointed e he c L,H.regular,hp,hu,hs,?_,?_⟩
  · intro z R hR q hq s hsr
    have hq' : Tendsto (fun i => dist (e i (q i)) (L.sample i z)) atTop (𝓝 0) := by
      simpa only [← hf,he] using hq
    have ht := H.ball_volume_tendsto (continuous_modelVolume (m+1) ((0:ℝ)^2))
      (fun _ hr => modelVolume_pos (by omega) (sq_nonneg _) hr)
      (Eventually.of_forall fun i => (N i).normalized_comparison le_rfl (e i (c i)))
      z (fun i => e i (q i)) hq' hR s hsr
    refine ht.1.congr' (Eventually.of_forall fun i => ?_)
    simp only [hc]
    rw [hv,Measure.real,Measure.map_apply (hm i) measurableSet_ball,
      preimage_scaled_ball (r i).property (he i),Measure.smul_apply,smul_eq_mul,
      ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm (s i),div_eq_inv_mul]
    rfl
  · let A := H.inverse
    let a : ℕ → X → Z := fun i x => A.pull i (e i x)
    refine ⟨a,fun i => (A.measurable i).comp (hm i),?_,?_⟩
    · intro R hR ε hε
      filter_upwards [A.grows.eventually (eventually_ge_atTop R),A.tracks R hR ε hε]
        with i hi ht x hx z hz
      have hx' : e i x ∈ closedBall (e i (c i)) (A.radius i) := by
        rw [mem_closedBall,he]
        apply le_trans _ hi
        rw [div_le_iff₀ (r i).property,mul_comm,← hc]
        exact hx
      have h := ht (e i x) hx' z hz
      rw [← hf,he] at h
      exact h
    · intro R _ G hG hS
      have hC : HasCompactSupport G := (isCompact_closedBall o R).of_isClosed_subset
        (isClosed_tsupport _) (hS.trans ball_subset_closedBall)
      let g : C_c(Z,ℝ) := ⟨⟨G,hG⟩,hC⟩
      have ht : Tendsto (fun i => ∫ z, G z ∂A.push σ i) atTop (𝓝 (∫ z, G z ∂ν)) :=
        H.vague g
      refine ht.congr' ?_
      filter_upwards [push_integral_eq A σ hG hS] with i hi
      have hmap : σ i = Measure.map (e i) ((μ (ball (c i) (r i).val))⁻¹ • μ) := hv i
      rw [hi,hmap,setIntegral_map (f := fun x => G (A.pull i x)) measurableSet_ball
        (hG.measurable.comp (A.measurable i)).aestronglyMeasurable (hm i).aemeasurable,
        preimage_scaled_ball (r i).property (he i),Measure.restrict_smul,integral_smul_measure,
        smul_eq_mul,ENNReal.toReal_inv,mul_comm R,hc]
      rfl

end Transport

variable [BorelSpace X]

/-- A prescribed sequence of positive scales and arbitrary centers.
The rank information is for almost every point of this very measure. -/
theorem measured_subsequence (M : RicciModel m 0 X) (hm : 0 < m)
    (c : ℕ → X) (r : ℕ → Ioi (0 : ℝ)) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (o : Y) (ν : Measure Y) (f : ℕ → Y → X),
      StrictMono φ ∧ HasSegments Y ∧ (∀ i, f i o = c (φ i)) ∧
      NormalizedLimit o M.volume ν (r ∘ φ) f ∧
      ∀ᵐ y ∂ν, ∃ j ≤ m+1, TangentAt y (0 : Flat j) ∧ IsRegularPoint.{0} j y := by
  choose W d b hB N e hm' he hv using fun i => scaled_normalized M (r i)
  let _ : ∀ i, MetricSpace (W i) := d
  let _ : ∀ i, MeasurableSpace (W i) := b
  let _ : ∀ i, BorelSpace (W i) := hB
  obtain ⟨φ,Y,dY,hY,bY,hBY,o,L,ν,hφ,hseg,⟨H⟩,_,hp,hu,_,hvol,hreg⟩ :=
    ricci_measured_compactness (fun i => e i (c i)) N (K := 0) (fun _ => le_rfl)
  let _ : MetricSpace Y := dY
  let _ : ProperSpace Y := hY
  let _ : MeasurableSpace Y := bY
  let _ : BorelSpace Y := hBY
  refine ⟨φ,Y,dY,hY,bY,hBY,o,ν,_,hφ,hseg,?_,
    normalizedLimit_of_pointed (r := r ∘ φ) (c := c ∘ φ) (fun i => e (φ i))
      (fun i => he (φ i)) (fun i => hm' (φ i)) (fun i => N (φ i))
      (fun i => hv (φ i) _) L H hp hu (fun z R hR => (hvol z R hR).1),?_⟩
  · intro i
    exact (congrArg (e (φ i)).symm (L.base i)).trans ((e (φ i)).symm_apply_apply _)
  · filter_upwards [hreg hm] with y hy
    obtain ⟨j,hj,ht,hr⟩ := hy
    exact ⟨j,hj,tangentAt_iff.mpr ht,hr⟩

end CheegerColding.BlowDown
