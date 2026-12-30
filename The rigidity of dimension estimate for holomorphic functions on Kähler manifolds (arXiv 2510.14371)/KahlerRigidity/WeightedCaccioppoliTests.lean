import KahlerRigidity.WeightedCaccioppoliCompletion

/-!
# Locality of weighted tests

A local energy lift can be substituted in a test supported on the
region where it agrees with the weak solution. The norm bound for the
test with two cutoff factors depends on the fixed cutoff and the local
upper bound of the weight.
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


omit [MeasurableSpace X] [BorelSpace X] in
theorem support_dbar_subset {S : Set X} (hS : IsClosed S) {a b : X → ℝ}
    (ha : tsupport a ⊆ S) (hb : tsupport b ⊆ S) :
    tsupport (dbar K a b) ⊆ S := by
  apply closure_minimal _ hS
  intro x hx
  by_contra hn
  exact hx (by rw [dbar,D.gradient_eq_zero_of_notMem_tsupport (fun he => hn (ha he)),
    D.gradient_eq_zero_of_notMem_tsupport (fun he => hn (hb he)),map_zero,add_zero])

omit [MeasurableSpace X] [BorelSpace X] in
theorem adjoint_zero_off (D : LeviCivitaData g) (φ : X → ℝ) {V : TM}
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) {x : X} (hx : x ∉ tsupport V) :
    adjoint D φ V x = 0 := by
  rw [adjoint,divergence_zero D hV hx,image_eq_zero_of_notMem_tsupport hx]
  simp

theorem pairing_local (φ : X → ℝ) {V : TM} (hv : ContMDiff Iᵣ IT ∞ (T% V))
    {a b c d : X → ℝ} (he : ∀ᵐ x ∂g.volumeMeasure, x ∈ tsupport V →
      a x = c x ∧ b x = d x) :
    pairing K φ V a b = pairing K φ V c d := by
  have hr : tsupport (K.rotate V) ⊆ tsupport V := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (by rw [rotate,image_eq_zero_of_notMem_tsupport hn,map_zero])
  apply integral_congr_ae
  filter_upwards [he] with x hx
  by_cases hs : x ∈ tsupport V
  · rw [(hx hs).1,(hx hs).2]
  · rw [adjoint_zero_off D φ hv hs,adjoint_zero_off D φ (rotate_smooth K hv)
      (fun h => hs (hr h))]
    simp

/-- The weighted equation for all smooth compact tests inside Ω. -/
def WeakEquationOn (Ω : Set X) (φ : X → ℝ) (f : X → ℂ) : Prop :=
  ∀ a b : X → ℝ, ContMDiff Iᵣ R ∞ a → ContMDiff Iᵣ R ∞ b →
    HasCompactSupport a → HasCompactSupport b → tsupport a ⊆ Ω → tsupport b ⊆ Ω →
    (∫ x, ⟪f x,weightedLaplacian K φ a b x⟫_ℝ * Real.exp (-φ x) ∂g.volumeMeasure) = 0

theorem WeakEquationOn.pairing_zero {φ : X → ℝ} {f : X → ℂ} (h : WeakEquationOn K Ω φ f)
    {a b : X → ℝ} (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (ca : HasCompactSupport a) (cb : HasCompactSupport b)
    (sa : tsupport a ⊆ Ω) (sb : tsupport b ⊆ Ω) :
    pairing K φ (dbar K a b) (fun x => (f x).re) (fun x => (f x).im) = 0 := by
  apply Eq.trans _ (h a b ha hb ca cb sa sb)
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  unfold rotate
  simp [Complex.inner,weightedLaplacian]
  ring

variable [PreconnectedSpace X]

theorem mixed_estimate {φ χ : X → ℝ} {f : X → ℂ}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hχ : ContMDiff Iᵣ R ∞ χ) (hf : WeakEquationOn K Ω φ f)
    {C A : ℝ} (hC : 0 ≤ C) (hw : ∀ x ∈ Ω, Real.exp (-φ x) ≤ C)
    (hA : 0 ≤ A) (hm : ∀ a : EnergyTest D Ω, ‖a.mulSmooth χ hχ‖ ≤ A * ‖a‖)
    (u v : H1Zero D Ω) (hu : ∀ᵐ z ∂g.volumeMeasure, z ∈ tsupport χ →
      toL2 D Ω u z = (f z).re ∧ toL2 D Ω v z = (f z).im) (a b : EnergyTest D Ω) :
    let U := dbar K a b
    let W := dbar K ((a.mulSmooth χ hχ).mulSmooth χ hχ) ((b.mulSmooth χ hχ).mulSmooth χ hχ)
    form g φ U W ≤ Real.sqrt
      ((2*C*(‖(a : H1Zero D Ω)-u‖^2+‖(b : H1Zero D Ω)-v‖^2)) *
        (2*C*((A*(A*‖a‖))^2+(A*(A*‖b‖))^2))) := by
  intro U W
  let T := fun a : EnergyTest D Ω => (a.mulSmooth χ hχ).mulSmooth χ hχ
  have h₁ := dbar_smooth K (T a).smooth (T b).smooth
  have h₂ := dbar_support K (T a).hasCompactSupport (T b).hasCompactSupport
  have hs : tsupport W ⊆ tsupport χ := support_dbar_subset K (isClosed_tsupport _)
    ((a.mulSmooth χ hχ).mulSmooth_support_subset χ hχ)
    ((b.mulSmooth χ hχ).mulSmooth_support_subset χ hχ)
  have hz : weakPair K φ W u v = 0 := by
    refine Eq.trans (pairing_local K φ h₁ ?_)
      (WeakEquationOn.pairing_zero K hf (T a).smooth (T b).smooth
        (T a).hasCompactSupport (T b).hasCompactSupport (T a).support_subset (T b).support_subset)
    filter_upwards [hu] with z hz h
    exact hz (hs h)
  have h := weakPair_bound K hφ hC hw (T a) (T b)
    ((a : H1Zero D Ω)-u) ((b : H1Zero D Ω)-v)
  rw [weakPair_sub K hφ h₁ h₂,hz,sub_zero,weakPair_coe,pairing_form K hφ a.smooth b.smooth h₁ h₂] at h
  have ht (a : EnergyTest D Ω) : ‖T a‖^2 ≤ (A*(A*‖a‖))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((hm _).trans
      (mul_le_mul_of_nonneg_left (hm a) hA)) _
  exact le_trans (le_abs_self _) (Real.le_sqrt_of_sq_le (by
    rw [sq_abs]
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (ht a) (ht b))
      (by positivity)) (by positivity))))

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
