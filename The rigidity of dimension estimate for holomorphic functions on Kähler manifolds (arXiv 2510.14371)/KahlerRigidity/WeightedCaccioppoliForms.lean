import KahlerRigidity.WeightedWeak
import PoincareLib.Geometry.Riemannian.Heat.Dirichlet.Compactness.Localization

/-!
# Weighted energy and localization

The product rule for the antiholomorphic differential gives an exact
identity with a scalar error term. A second estimate allows the two
factors in the pairing to carry different exponential weights.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

open UniformSpace PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => (EuclideanSpace ℝ (Fin m))
set_option quotPrecheck false in
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
set_option quotPrecheck false in
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))


def form (g : RiemannianMetric m X) (φ : X → ℝ) (U V : TM) : ℝ :=
  ∫ x, g.inner x (U x) (V x) * Real.exp (-φ x) ∂g.volumeMeasure

omit [MeasurableSpace X] [BorelSpace X] in
theorem inner_nonneg (g : RiemannianMetric m X) (x : X) (v : TangentSpace Iᵣ x) :
    0 ≤ g.inner x v v := by
  by_cases h : v = 0
  · simp [h]
  exact (g.pos x v h).le

theorem form_nonneg (g : RiemannianMetric m X) (φ : X → ℝ) (U : TM) :
    0 ≤ form g φ U U := integral_nonneg fun x =>
      mul_nonneg (inner_nonneg g x (U x)) (Real.exp_pos _).le

theorem form_integrable {φ : X → ℝ} (g : RiemannianMetric m X) (hφ : Continuous φ)
    {U V : TM} (hu : ContMDiff Iᵣ IT ∞ (T% U)) (hv : ContMDiff Iᵣ IT ∞ (T% V))
    (cv : HasCompactSupport V) :
    Integrable (fun x => g.inner x (U x) (V x) * Real.exp (-φ x)) g.volumeMeasure := by
  have hh : ContMDiff Iᵣ R ∞ (fun x => g.inner x (U x) (V x)) := fun x =>
    (inner_reg g (Eventually.of_forall hu) (Eventually.of_forall hv) (x := x)).self_of_nhds
  apply (hh.continuous.mul hφ.neg.rexp).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact cv.isCompact fun x hx => ?_
  by_contra hn
  exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])

theorem form_cauchy (g : RiemannianMetric m X) {φ θ : X → ℝ}
    (hφ : Continuous φ) (hθ : Continuous θ)
    {U V : TM} (hu : ContMDiff Iᵣ IT ∞ (T% U)) (hv : ContMDiff Iᵣ IT ∞ (T% V))
    (cu : HasCompactSupport U) (cv : HasCompactSupport V) :
    (form g θ U V)^2 ≤ form g φ U U * form g (fun x => 2*θ x - φ x) V V := by
  let ζ := fun x => 2*θ x - φ x
  have hz : Continuous ζ := (continuous_const.mul hθ).sub hφ
  have h (t : ℝ) : 0 ≤ form g φ U U * (t*t) + (2 * form g θ U V)*t + form g ζ V V := by
    have hi := form_integrable g hφ hu hu cu
    have hj := form_integrable g hθ hu hv cv
    have hk := form_integrable g hz hv hv cv
    have ht : Integrable (fun x => g.inner x (U x) (U x) * Real.exp (-φ x) * (t*t) +
        2 * (g.inner x (U x) (V x) * Real.exp (-θ x)) * t) g.volumeMeasure :=
      (hi.mul_const _).add ((hj.const_mul _).mul_const _)
    unfold form
    rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add (hi.mul_const _) ((hj.const_mul _).mul_const _),← integral_add ht hk]
    apply integral_nonneg
    intro x
    let a := Real.exp (φ x-θ x)
    have ha : a * Real.exp (-φ x) = Real.exp (-θ x) := by
      unfold a
      rw [← Real.exp_add]
      congr 1
      ring
    have ha' : a * Real.exp (-θ x) = Real.exp (-ζ x) := by
      unfold a ζ
      rw [← Real.exp_add]
      congr 1
      ring
    have h' := mul_nonneg (inner_nonneg g x (t • U x + a • V x)) (Real.exp_pos (-φ x)).le
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,g.symm x (V x) (U x)] at h'
    dsimp only [Pi.zero_apply]
    rw [← ha',← ha]
    linarith only [h']
  have hd := discrim_le_zero h
  unfold discrim at hd
  change _ ≤ _ * form g ζ V V
  linarith only [hd]

omit [MeasurableSpace X] [BorelSpace X] in
theorem dbar_product {χ a b : X → ℝ} (hχ : ContMDiff Iᵣ R ∞ χ)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b) (x : X) :
    dbar K (fun z => χ z*a z) (fun z => χ z*b z) x = χ x • dbar K a b x +
      (a x • D.gradient χ x + b x • K.J x (D.gradient χ x)) := by
  unfold dbar
  rw [D.gradient_mul ((hχ x).mdifferentiableAt (by simp)) ((ha x).mdifferentiableAt (by simp)),
    D.gradient_mul ((hχ x).mdifferentiableAt (by simp)) ((hb x).mdifferentiableAt (by simp)),
    map_add,map_smul,map_smul,smul_add]
  abel

omit [MeasurableSpace X] [BorelSpace X] in
theorem localization_identity {χ a b : X → ℝ} (hχ : ContMDiff Iᵣ R ∞ χ)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b) (x : X) :
    let U := dbar K a b
    let V := dbar K (fun z => χ z*a z) (fun z => χ z*b z)
    let W := dbar K (fun z => χ z*(χ z*a z)) (fun z => χ z*(χ z*b z))
    g.inner x (V x) (V x) = g.inner x (U x) (W x) +
      (a x^2 + b x^2) * g.inner x (D.gradient χ x) (D.gradient χ x) := by
  dsimp only
  have ha' : ContMDiff Iᵣ R ∞ (fun z => χ z*a z) := hχ.mul ha
  have hb' : ContMDiff Iᵣ R ∞ (fun z => χ z*b z) := hχ.mul hb
  rw [dbar_product K hχ ha' hb',dbar_product K hχ ha hb]
  let v := D.gradient χ x
  have hJ : g.inner x v (K.J x v) = 0 := by
    linarith [K.skew x v v,g.symm x v (K.J x v)]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,K.isometry,
    g.symm x (D.gradient χ x) (dbar K a b x),
    g.symm x (K.J x (D.gradient χ x)) (dbar K a b x),
    g.symm x (K.J x (D.gradient χ x)) (D.gradient χ x),show g.inner x (D.gradient χ x) (K.J x (D.gradient χ x)) = 0 from hJ]
  ring

theorem form_energy_bound {φ : X → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ Ω, Real.exp (-φ x) ≤ C) (a b : EnergyTest D Ω) :
    form g φ (dbar K a b) (dbar K a b) ≤ 2*C*(‖a‖^2 + ‖b‖^2) := by
  let U := dbar K a b
  have hs := dbar_smooth K a.smooth b.smooth
  have hc := dbar_support K a.hasCompactSupport b.hasCompactSupport
  have h (x : X) : g.inner x (U x) (U x) * Real.exp (-φ x) ≤ 2*C *
      (g.inner x (D.gradient a x) (D.gradient a x) +
       g.inner x (D.gradient b x) (D.gradient b x)) := by
    have h₁ := inner_nonneg g x (D.gradient a x)
    have h₂ := inner_nonneg g x (D.gradient b x)
    by_cases hx : x ∈ Ω
    · apply (mul_le_mul_of_nonneg_left (hbound x hx) (inner_nonneg g x (U x))).trans
      have h' := inner_nonneg g x (D.gradient a x - K.J x (D.gradient b x))
      simp only [map_sub,sub_apply,K.isometry] at h'
      simp only [U,dbar,map_add,add_apply,K.isometry]
      linarith only [mul_nonneg hC h']
    · have hu : U x = 0 := by
        unfold U dbar
        rw [D.gradient_eq_zero_of_notMem_tsupport (fun h => hx (a.support_subset h)),
          D.gradient_eq_zero_of_notMem_tsupport (fun h => hx (b.support_subset h)),map_zero,add_zero]
      simp only [hu,map_zero,zero_mul]
      exact mul_nonneg (by positivity) (add_nonneg h₁ h₂)
  let I := fun f : EnergyTest D Ω =>
    ∫ x, g.inner x (D.gradient f x) (D.gradient f x) ∂g.volumeMeasure
  have he (f : EnergyTest D Ω) : I f ≤ ‖f‖^2 := by
    rw [f.norm_sq,energyInner]
    exact le_add_of_nonneg_left (integral_nonneg fun _ => mul_self_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (he a) (he b)) (by positivity))
  unfold I
  rw [← integral_add (a.integrable_gradient a) (b.integrable_gradient b),← integral_const_mul]
  exact integral_mono (form_integrable g hφ hs hs hc)
    (((a.integrable_gradient a).add (b.integrable_gradient b)).const_mul _) h

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
