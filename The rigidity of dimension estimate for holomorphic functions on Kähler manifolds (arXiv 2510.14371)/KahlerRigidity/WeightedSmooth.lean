import KahlerRigidity.WeightedEnergy
import KahlerRigidity.WeightedRegularity
import KahlerRigidity.WeightedSolution
import KahlerRigidity.WeightedCaccioppoli

/-!
# Smooth complex-linear representatives of weighted solutions

The vanishing of the weighted equation yields scalar weak harmonicity
by the energy estimate on complete manifolds. Interior regularity then
gives a smooth representative, whose real differential intertwines
the parallel complex structure and multiplication by the imaginary unit.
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

theorem WeightedBound.congr {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {u v : Y → ℂ} {φ : Y → ℝ} {M : ℝ} (hu : WeightedBound μ u φ M)
    (h : u =ᵐ[μ] v) : WeightedBound μ v φ M := by
  have he : (fun x => ‖u x‖^2 * Real.exp (-φ x)) =ᵐ[μ] fun x => ‖v x‖^2 * Real.exp (-φ x) :=
    h.mono fun x hx => by simp only [hx]
  exact ⟨hu.1.congr he,(integral_congr_ae he).symm.le.trans hu.2⟩

variable [PreconnectedSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  (K : ParallelComplexStructure D)

theorem smooth_representative (hm : 0 < m) (hc : MetricComplete g)
    {φ : X → ℝ} (hφ : ContMDiff Iᵣ R ∞ φ) {f : X → ℂ} (hf : WeakSolution K φ f) :
    ∃ u : X → ℂ, u =ᵐ[g.volumeMeasure] f ∧ ContMDiff Iᵣ 𝓘(ℝ, ℂ) ∞ u ∧
      ∀ x w, mvfderiv Iᵣ u x (K.J x w) = Complex.I * mvfderiv Iᵣ u x w := by
  obtain ⟨hr,hi⟩ := local_energy K hm hφ hf
  obtain ⟨hr',hi'⟩ := weak_harmonic K hφ hc hf hr hi
  obtain ⟨a,ha,ea⟩ := smooth_harmonic_representative hm hr hr'
  obtain ⟨b,hb,eb⟩ := smooth_harmonic_representative hm hi hi'
  exact joint_representative K hφ hc hf ha hb ea eb

/-- Weighted approximation of compact smooth real data by functions
satisfying the Cauchy–Riemann equations, with the same error constant. -/
theorem smooth_weighted_approximation (hm : 0 < m) (hc : MetricComplete g)
    {φ ψ : X → ℝ} {M : ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    (hψ : ContMDiff Iᵣ R ∞ ψ) (cψ : HasCompactSupport ψ)
    (hr : ∀ x v, 0 ≤ D.ricci x v v) (hM : 0 ≤ M)
    (he : ∀ x v, planeEnergy K ψ x v * Real.exp (-φ x) ≤ M * K.planeTrace φ x v) :
    ∃ H : X → ℂ, ContMDiff Iᵣ 𝓘(ℝ, ℂ) ∞ H ∧
      (∀ x w, mvfderiv Iᵣ H x (K.J x w) = Complex.I * mvfderiv Iᵣ H x w) ∧
      WeightedBound g.volumeMeasure (H - (fun x => (ψ x : ℂ))) φ
        (g.volumeMeasure.real (tsupport ψ) * M) := by
  obtain ⟨f,hf,hb⟩ := weak_weighted_approximation K hφ hψ cψ hr hM he
  obtain ⟨H,ha,hs,hl⟩ := smooth_representative K hm hc hφ hf
  exact ⟨H,hs,hl,hb.congr (ha.symm.sub (EventuallyEq.rfl))⟩

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
