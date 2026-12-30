import KahlerRigidity.WeightedDrift
import KahlerRigidity.WeightedLocalEnergy
import PoincareLib.Geometry.Manifold.ContDiff.CompactCutoff

/-!
# From the weighted equation to local first-order Sobolev regularity

The inner cutoff absorbs the exponential density. The outer cutoff
localizes the smooth spectral test. This gives energy representatives
for both components without assuming any initial weak derivatives.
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

variable (K : ParallelComplexStructure D)

theorem local_error_bound {φ χ : X → ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    (hχ : ContMDiff Iᵣ R ∞ χ) (cχ : HasCompactSupport χ) {u : X → ℂ}
    (hu : MemLp u 2 g.volumeMeasure) (he : RealTestEquationOn K Ω φ u) :
    ∃ M ≥ 0, ∀ w : EnergyTest D Ω,
      (∫ x, (χ x * halfWeight φ x * (u x).re) *
        (w x - D.laplacian w x) ∂g.volumeMeasure)^2 ≤ M * ‖w‖^2 := by
  obtain ⟨B,hB,hb⟩ := testError_sq K hφ hχ cχ Ω
  refine ⟨‖hu.toLp u‖^2 * B,by positivity,fun w => ?_⟩
  rw [error_pairing K hφ hχ hu he,mul_assoc]
  exact (real_pair_sq hu (testError_memLp K hφ hχ w)).trans
    (mul_le_mul_of_nonneg_left (hb w) (sq_nonneg _))

variable [PreconnectedSpace X] [SecondCountableTopology X]

theorem real_energy_of_equation_on (hm : 0 < m) {φ : X → ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    {H : X → ℂ} (hu : MemLp (fun x => halfWeight φ x • H x) 2 g.volumeMeasure)
    (he : RealTestEquationOn K Ω φ (fun x => halfWeight φ x • H x))
    (hΩ : IsOpen Ω) (hC : IsCompact (closure Ω)) (ρ : EnergyTest D Ω) :
    ∃ v : H1Zero D Ω, (toL2 D Ω v : X → ℝ) =ᵐ[g.volumeMeasure] fun x => ρ x * (H x).re := by
  let χ := fun x => ρ x * Real.exp (φ x)
  have hχ : ContMDiff Iᵣ R ∞ χ := ρ.smooth.mul
    (fun x => Real.contDiff_exp.contDiffAt.comp_contMDiffAt (hφ x))
  have cχ : HasCompactSupport χ := ρ.hasCompactSupport.mul_right
  obtain ⟨M,hM,hb⟩ := local_error_bound K hφ hχ cχ hu he
  let u := fun x => halfWeight φ x • H x
  let F := fun x => χ x * halfWeight φ x * (u x).re
  have hf : F = fun x => ρ x * (H x).re := by
    funext x
    simp only [F,χ,u,Complex.smul_re,smul_eq_mul]
    have hprod : Real.exp (φ x) * (halfWeight φ x)^2 = 1 := by
      rw [halfWeight_sq,← Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc
      _ = ρ x * (H x).re * (Real.exp (φ x) * (halfWeight φ x)^2) := by ring
      _ = _ := by rw [hprod,mul_one]
  have hF : MemLp F 2 g.volumeMeasure := by
    have hs : HasCompactSupport (fun x => χ x * halfWeight φ x) := cχ.mul_right
    have hc := hχ.continuous.mul (halfWeight_continuous hφ.continuous)
    obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hc
    have hre := Complex.continuous_re.comp_aestronglyMeasurable hu.aestronglyMeasurable
    refine hu.of_le_mul (c := B) (hc.aestronglyMeasurable.mul hre) ?_
    filter_upwards with x
    change ‖χ x * halfWeight φ x * (u x).re‖ ≤ B * ‖u x‖
    rw [norm_mul]
    exact mul_le_mul (hB x) (Complex.abs_re_le_norm _) (norm_nonneg _)
      ((norm_nonneg _).trans (hB x))
  obtain ⟨ζ,hζ,cζ,sζ,_,h1,_⟩ := Poincare.Manifold.exists_compact_smooth_cutoff
    (I := Iᵣ) ρ.hasCompactSupport hΩ ρ.support_subset
  let η : EnergyTest D Ω := ⟨ζ,hζ,cζ,sζ⟩
  have hη (x : X) (hx : F x ≠ 0) : (η : X → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
    have hr : ρ x ≠ 0 := by
      intro hz
      exact hx (by rw [hf]; simp [hz])
    exact h1.filter_mono (nhds_le_nhdsSet (subset_tsupport _ hr))
  rw [← hf]
  exact in_energy_of_test_bound hm hΩ hC hF η hη hM hb

theorem real_energy_of_equation (hm : 0 < m) {φ : X → ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    {H : X → ℂ} (hu : MemLp (fun x => halfWeight φ x • H x) 2 g.volumeMeasure)
    (he : RealTestEquation K φ (fun x => halfWeight φ x • H x)) :
    LocalEnergy D (fun x => (H x).re) :=
  fun _ hΩ hC ρ => real_energy_of_equation_on K hm hφ hu (fun a ha ca _ => he a ha ca) hΩ hC ρ

/-- Both real components of a finite weighted weak solution belong to
the local Dirichlet space. -/
theorem local_energy (hm : 0 < m) {φ : X → ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    {H : X → ℂ} (h : WeakSolution K φ H) :
    LocalEnergy D (fun x => (H x).re) ∧ LocalEnergy D (fun x => (H x).im) := by
  have hu := weighted_memLp K hφ.continuous h
  obtain ⟨hr,hi⟩ := realTest_both K h
  refine ⟨real_energy_of_equation K hm hφ hu hr,?_⟩
  have hu' : MemLp (fun x => halfWeight φ x • (-Complex.I * H x)) 2 g.volumeMeasure := by
    simp_rw [← mul_smul_comm]
    exact hu.const_mul _
  simpa only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    neg_zero,zero_mul,neg_one_mul,neg_neg,zero_sub] using
    real_energy_of_equation K hm hφ (H := fun x => -Complex.I * H x) hu' hi


end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
