import Applications.ConePotentialNorm
import PoincareLib.Geometry.Riemannian.Tensor.MaximumPrinciple.Transport.Isometry
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A local parallel orthonormal frame and regularity of the defect

The frame is obtained by parallel transport from the chosen center
along radial coordinate lines. The first jets and diagonal second
covariant jets vanish at the center. The fiberwise frame used in the
definition of the Hilbert–Schmidt norm needs no regularity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

variable {u : X → ℝ} {ε : ℝ}

theorem radial_frame (D : LeviCivitaData g) (x : X) :
    letI : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (T x)),
      ∃ V : ι → (y : X) → T y, (∀ i, V i x = b i) ∧
        (∀ i, SmoothField (V i) x) ∧
        (∀ i a, D.connection (V i) x a = 0) ∧
        (∀ i a, D.connection
          (D.covariantDerivativeOnFields (FiberBundle.extend E a) (V i)) x a = 0) ∧
        ∀ᶠ y in 𝓝 x, ∃ c : OrthonormalBasis ι ℝ (T y), ∀ i, V i y = c i := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro ι _ b
  obtain ⟨r,Y,hr,_,hs,h₀,_,h₁,h₂,P,hP⟩ := D.exists_radialParallelIsometries_with_jets x
  refine ⟨fun i => fieldFromCenteredCoordinates x (Y (b i)),fun i => h₀ _,?_,
    fun i => h₁ _,fun i => h₂ _,?_⟩
  · intro i
    filter_upwards [(isOpen_extChartAt_source (I := Iᵣ) x).mem_nhds
      (mem_extChartAt_source x)] with y hy
    exact contMDiffAt_fieldFromCenteredCoordinates x (hs (b i)).contDiffAt hy
  · filter_upwards [(isOpen_radialNeighborhood (n := m+1) x r).mem_nhds
      (mem_radialNeighborhood x hr)] with y hy
    exact ⟨b.map (P ⟨y,hy⟩),fun i => (hP ⟨y,hy⟩ (b i)).symm⟩

theorem planeForm_field_smooth (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    {x : X} {V W : (y : X) → T y} (hv : SmoothField V x) (hw : SmoothField W x) :
    SmoothGerm (m+1) (fun y => K.planeForm u y (V y) (W y)) x := by
  filter_upwards [hv,hw] with y hy hz
  have h : ∀ i, ContMDiffAt Iᵣ ((Iᵣ).prod Iᵣ) ∞ (T% (![V,W] i)) y := by
    intro i
    fin_cases i
    · exact hy
    · exact hz
  exact (K.planeTensor_smooth hu).contMDiffAt_apply (X := ![V,W]) (x:=y) h

theorem complexEnergy_components (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (x : X) :
    letI : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (T x)),
      complexEnergy K u x =
        ∑ i, ∑ j, (K.planeForm u x (b i) (b j) - 2 * g.inner x (b i) (b j))^2 := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro ι _ b
  rw [← complexEnergy_basis K u x b]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [← complexError_inner K hu]
  have hn := b.sum_sq_norm_inner_right (complexError K u x (b i))
  simp only [Real.norm_eq_abs,sq_abs,← real_inner_self_eq_norm_sq] at hn
  simp_rw [g.symm x (complexError K u x (b i))]
  exact hn.symm

theorem complexEnergy_smooth (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) :
    ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (complexEnergy K u) := by
  intro x
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨V,_,hv,_,_,h⟩ := radial_frame D x (g.orthonormalBasis x)
  let A := fun i j y => K.planeForm u y (V i y) (V j y) - 2 * g.inner y (V i y) (V j y)
  have hA (i j) : ContMDiffAt Iᵣ 𝓘(ℝ,ℝ) ∞ (A i j) x :=
    (planeForm_field_smooth K hu (hv i) (hv j)).self_of_nhds.sub
      (contMDiffAt_const.mul (inner_reg g (hv i) (hv j)).self_of_nhds)
  have hs : ContMDiffAt Iᵣ 𝓘(ℝ,ℝ) ∞ (fun y => ∑ i, ∑ j, (A i j y)^2) x := by
    simp only [pow_two]
    exact ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ => (hA i j).mul (hA i j)
  apply hs.congr_of_eventuallyEq
  filter_upwards [h] with y hy
  obtain ⟨c,hc⟩ := hy
  simpa only [A,hc] using complexEnergy_components K hu y c

theorem regularizedError_smooth (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (hε : 0 < ε) :
    ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (regularizedError K ε u) := by
  intro x
  have h : 0 < ε + complexEnergy K u x :=
    add_pos_of_pos_of_nonneg hε (complexEnergy_nonneg K u x)
  have hh : ContMDiffAt Iᵣ 𝓘(ℝ,ℝ) ∞ (fun y => ε + complexEnergy K u y) x :=
    contMDiffAt_const.add (complexEnergy_smooth K hu x)
  exact ContDiffAt.comp_contMDiffAt (f:=fun y => ε + complexEnergy K u y) (x:=x)
    (Real.contDiffAt_sqrt (n := ∞) h.ne') hh

end CheegerColding.ConePotential
