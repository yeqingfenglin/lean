import KahlerRigidity.WeightedRepresentation
import KahlerRigidity.WeightedWeak
import KahlerRigidity.UniformWeightError

/-!
# Weighted weak solutions with a prescribed error estimate

Conjugating the tests and the unknown by half the exponential weight
places them in the ordinary real Hilbert space of complex-valued
square-integrable functions. The estimate controls the error with
the original weight, with the same constant as the dual estimate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open PoincareMT PoincareMT.LeviCivitaData.Dirichlet
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

section Scalar

variable {Y : Type*}

/-- Multiplication by the square root of the weight. -/
def halfWeight (φ : Y → ℝ) (x : Y) : ℝ := Real.exp (-φ x / 2)

theorem halfWeight_sq (φ : Y → ℝ) (x : Y) :
    halfWeight φ x ^ 2 = Real.exp (-φ x) := by
  rw [halfWeight,pow_two,← Real.exp_add,add_halves]

theorem halfWeight_norm (φ : Y → ℝ) (x : Y) (z : ℂ) :
    ‖halfWeight φ x • z‖^2 = ‖z‖^2 * Real.exp (-φ x) := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,halfWeight_sq,mul_comm]

theorem halfWeight_inner (φ : Y → ℝ) (x : Y) (a b : ℂ) :
    ⟪halfWeight φ x • a,halfWeight φ x • b⟫_ℝ = ⟪a,b⟫_ℝ * Real.exp (-φ x) := by
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two,halfWeight_sq,mul_comm]

theorem halfWeight_continuous [TopologicalSpace Y] {φ : Y → ℝ} (hφ : Continuous φ) : Continuous (halfWeight φ) :=
  (hφ.neg.div_const _).rexp

theorem halfWeight_pos (φ : Y → ℝ) (x : Y) : 0 < halfWeight φ x := Real.exp_pos _

end Scalar

variable (K : ParallelComplexStructure D)

theorem weak_from_L2 {φ : X → ℝ} (hφ : Continuous φ)
    {u : X → ℂ} (hu : MemLp u 2 g.volumeMeasure)
    (he : ∀ a b : EnergyTest D univ,
      (∫ x, ⟪u x,halfWeight φ x • weightedLaplacian K φ a b x⟫_ℝ ∂g.volumeMeasure) = 0) :
    WeakSolution K φ (fun x => (halfWeight φ x)⁻¹ • u x) := by
  have hc := (halfWeight_continuous hφ).inv₀ (fun x => (halfWeight_pos φ x).ne')
  let H := fun x => (halfWeight φ x)⁻¹ • u x
  have hmeas : AEStronglyMeasurable H g.volumeMeasure :=
    hc.aestronglyMeasurable.smul hu.aestronglyMeasurable
  have hh (x : X) : halfWeight φ x • H x = u x :=
    smul_inv_smul₀ (halfWeight_pos φ x).ne' _
  change WeakSolution K φ H
  refine ⟨hmeas,?_,?_,?_⟩
  · simp_rw [← halfWeight_norm,hh]
    exact (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  · intro S hS
    obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
    refine (hu.restrict (s := S)).of_le_mul (c := C) hmeas.restrict ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))
  · intro a b ha hb ca cb
    simp_rw [← halfWeight_inner,hh]
    exact he ⟨a,ha,ca,subset_univ _⟩ ⟨b,hb,cb,subset_univ _⟩

theorem halfWeight_bound {φ : X → ℝ}
    {u ψ : X → ℂ} (hu : MemLp u 2 g.volumeMeasure)
    (hψ : MemLp (fun x => halfWeight φ x • ψ x) 2 g.volumeMeasure)
    {M : ℝ} (hb : (∫ x, ‖u x - halfWeight φ x • ψ x‖^2 ∂g.volumeMeasure) ≤ M) :
    WeightedBound g.volumeMeasure ((fun x => (halfWeight φ x)⁻¹ • u x) - ψ) φ M := by
  unfold WeightedBound
  simp_rw [Pi.sub_apply,← halfWeight_norm,smul_sub,smul_inv_smul₀ (halfWeight_pos φ _).ne']
  exact ⟨(memLp_two_iff_integrable_sq_norm (hu.sub hψ).aestronglyMeasurable).mp (hu.sub hψ),hb⟩

/-- A real dual test bound for a complex datum suffices. -/
theorem weak_weighted_of_pairing
    {φ : X → ℝ} {ψ : X → ℂ} {M : ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    (hψ : Continuous ψ) (cψ : HasCompactSupport ψ) (hM : 0 ≤ M)
    (hpair : ∀ a b : EnergyTest D univ,
      (∫ x, ⟪ψ x,weightedLaplacian K φ a b x⟫_ℝ * Real.exp (-φ x) ∂g.volumeMeasure)^2 ≤
        M * ∫ x, ‖weightedLaplacian K φ a b x‖^2 * Real.exp (-φ x) ∂g.volumeMeasure) :
    ∃ H, WeakSolution K φ H ∧ WeightedBound g.volumeMeasure (H - ψ) φ M := by
  let τ := EnergyTest D univ
  let T := fun (p : τ × τ) x => halfWeight φ x • weightedLaplacian K φ p.1 p.2 x
  let f := fun x => halfWeight φ x • ψ x
  have hw := halfWeight_continuous hφ.continuous
  have hf : MemLp f 2 g.volumeMeasure :=
    (hw.smul hψ).memLp_of_hasCompactSupport cψ.smul_left
  have hT (p) : MemLp (T p) 2 g.volumeMeasure := by
    obtain ⟨a,b⟩ := p
    have hL := weightedLaplacian_smooth K hφ a.smooth b.smooth
    have hc := weightedLaplacian_support K φ a.smooth b.smooth
      a.hasCompactSupport b.hasCompactSupport
    exact (hw.smul hL.continuous).memLp_of_hasCompactSupport hc.smul_left
  have hs (t : ℝ) (p : τ × τ) : ∃ q, T q = t • T p := by
    refine ⟨(t • p.1,t • p.2),?_⟩
    funext x
    change halfWeight φ x • weightedLaplacian K φ (t • (p.1 : X → ℝ))
      (t • (p.2 : X → ℝ)) x = t • T p x
    rw [weightedLaplacian_smul K φ p.1.smooth p.2.smooth,Pi.smul_apply,smul_comm]
  have ha (p q : τ × τ) : ∃ r, T r = T p + T q := by
    refine ⟨(p.1+q.1,p.2+q.2),?_⟩
    funext x
    change halfWeight φ x • weightedLaplacian K φ ((p.1 : X → ℝ) + (q.1 : X → ℝ))
      ((p.2 : X → ℝ) + (q.2 : X → ℝ)) x = T p x + T q x
    rw [weightedLaplacian_add K φ p.1.smooth p.2.smooth q.1.smooth q.2.smooth,
      Pi.add_apply,smul_add]
  have hz : ∃ i, T i = 0 := by simpa using hs 0 (0,0)
  have hb (p : τ × τ) :
      (∫ x, ⟪f x,T p x⟫_ℝ ∂g.volumeMeasure)^2 ≤
        M * ∫ x, ‖T p x‖^2 ∂g.volumeMeasure := by
    simp only [f,T,halfWeight_inner,halfWeight_norm]
    exact hpair p.1 p.2
  obtain ⟨u,hu,hu',ht⟩ := annihilator_approximation T hz ha hs hf
    hM hb hT
  exact ⟨_,weak_from_L2 K hφ.continuous hu (fun a b => ht (a,b)),
    halfWeight_bound hu hf hu'⟩

/-- A uniform Levi bound for the compact datum supplies a weighted
distributional solution. No lower bound for the Levi form is required
in the directions in which the datum has vanishing derivative. -/
theorem weak_weighted_approximation [PreconnectedSpace X]
    {φ ψ : X → ℝ} {M : ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    (hψ : ContMDiff Iᵣ R ∞ ψ) (cψ : HasCompactSupport ψ)
    (hr : ∀ x v, 0 ≤ D.ricci x v v) (hM : 0 ≤ M)
    (he : ∀ x v, planeEnergy K ψ x v * Real.exp (-φ x) ≤ M * K.planeTrace φ x v) :
    ∃ H, WeakSolution K φ H ∧
      WeightedBound g.volumeMeasure (H - (fun x => (ψ x : ℂ))) φ
        (g.volumeMeasure.real (tsupport ψ) * M) := by
  have ht : HasCompactSupport (fun x => (ψ x : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact cψ (fun _ hx =>
      subset_tsupport ψ (fun h => hx (by simp [h])))
  apply weak_weighted_of_pairing K hφ (Complex.continuous_ofReal.comp hψ.continuous)
    ht (mul_nonneg measureReal_nonneg hM)
  intro a b
  exact pairing_estimate_inner K hφ hψ cψ a.smooth b.smooth
    a.hasCompactSupport b.hasCompactSupport hr hM he

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
