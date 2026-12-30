import KahlerRigidity.DomainLocalization

/-!
# Energy lifts on compact subsets of a weighted domain
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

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
variable {φ β θ a b c d : X → ℝ}


theorem WeakEquationOn.real_tests {φ : X → ℝ} {H : X → ℂ} (h : WeakEquationOn K Ω φ H) :
    RealTestEquationOn K Ω φ (fun x => halfWeight φ x • H x) ∧
    RealTestEquationOn K Ω φ (fun x => halfWeight φ x • (-Complex.I * H x)) := by
  have hz : ContMDiff Iᵣ R ∞ (0 : X → ℝ) := contMDiff_const
  have cz : HasCompactSupport (0 : X → ℝ) := by simp [HasCompactSupport]
  constructor
  · intro a ha ca sa
    simp_rw [halfWeight_inner]
    exact h a 0 ha hz ca cz sa (by simp)
  · intro a ha ca sa
    have hi (x y : ℂ) : ⟪-Complex.I * x,y⟫_ℝ = ⟪x,Complex.I * y⟫_ℝ := by
      simp [Complex.inner,Complex.mul_re]
      ring
    simp_rw [halfWeight_inner,hi,← weightedLaplacian_imaginary K φ ha]
    exact h 0 a hz ha cz ca (by simp) sa

variable [SecondCountableTopology X] [PreconnectedSpace X]

theorem WeakEquationOn.energy_lift (hm : 0 < m) {H : X → ℂ}
    (hφ : ContMDiff Iᵣ R ∞ φ)
    (hu : MemLp (fun x => halfWeight φ x • H x) 2 g.volumeMeasure)
    (h : WeakEquationOn K Ω φ H) (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    {S : Set X} (hS : IsCompact S) (hs : S ⊆ Ω) :
    ∃ u v : H1Zero D Ω, ∀ᵐ z ∂g.volumeMeasure, z ∈ S →
      toL2 D Ω u z = (H z).re ∧ toL2 D Ω v z = (H z).im := by
  obtain ⟨ζ,hζ,cζ,sζ,_,h1,_⟩ := Poincare.Manifold.exists_compact_smooth_cutoff
    (I := Iᵣ) hS ho hs
  let ρ : EnergyTest D Ω := ⟨ζ,hζ,cζ,sζ⟩
  obtain ⟨hr,hi⟩ := h.real_tests K
  obtain ⟨u,hu'⟩ := real_energy_of_equation_on K hm hφ hu hr ho hc ρ
  have hm' : MemLp (fun x => halfWeight φ x • (-Complex.I * H x)) 2 g.volumeMeasure := by
    simp_rw [← mul_smul_comm]
    exact hu.const_mul _
  obtain ⟨v,hv'⟩ := real_energy_of_equation_on K hm hφ
    (H := fun x => -Complex.I * H x) hm' hi ho hc ρ
  refine ⟨u,v,?_⟩
  filter_upwards [hu',hv'] with z hz hv hzS
  have he : ρ z = 1 := (h1.filter_mono (nhds_le_nhdsSet hzS)).self_of_nhds
  simp only [hz,hv,he,one_mul,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,
    Complex.I_im,neg_zero,zero_mul,neg_one_mul,neg_neg,zero_sub,and_self]

theorem buffer_open {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    {S O : Set Y} (hS : IsCompact S) (ho : IsOpen O) (hs : S ⊆ O) :
    ∃ U, IsOpen U ∧ S ⊆ U ∧ IsCompact (closure U) ∧ closure U ⊆ O := by
  obtain ⟨W,hW,hint,hsub⟩ := exists_compact_between hS ho hs
  have hcl : closure (interior W) ⊆ W := closure_minimal interior_subset hW.isClosed
  exact ⟨interior W,isOpen_interior,hint,hW.of_isClosed_subset isClosed_closure hcl,
    hcl.trans hsub⟩

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
