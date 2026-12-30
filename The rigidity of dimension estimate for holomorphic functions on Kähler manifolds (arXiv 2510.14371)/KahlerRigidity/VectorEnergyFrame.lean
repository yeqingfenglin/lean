import KahlerRigidity.VectorMass
import PoincareLib.Geometry.Manifold.PartitionOfUnity.CompactSupport

/-!
# A finite smooth reconstruction on a compact set

Cut each local orthonormal frame off twice. The first cutoff gives
a smooth test for the scalar coefficients, the partition of unity
is used in the second cutoff for the reconstruction.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

variable {f : X → ℝ}


theorem compact_local_frames (g : RiemannianMetric m X) (x : X) :
    ∃ Z : Fin m → TM,
      (∀ i, ContMDiff Iᵣ IT ∞ (T% (Z i)) ∧ HasCompactSupport (Z i)) ∧
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, OrthoAt g Z Finset.univ y := by
  obtain ⟨F,hF⟩ := local_frame g x
  obtain ⟨O,hO,ho,hx⟩ := mem_nhds_iff.mp hF
  obtain ⟨χ,hχ,cχ,sχ,_,hne⟩ := exists_contMDiff_cutoff_of_isCompact (n:=m)
    (isCompact_singleton (x:=x)) ho (singleton_subset_iff.mpr hx)
  let Z := fun i => χ • F i
  refine ⟨Z,fun i => ⟨?_,cχ.smul_right⟩,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport χ
    · exact (hχ y).smul_section ((hO (sχ hy)).2 i)
    have hz : ContMDiffAt Iᵣ IT ∞ (T% (0 : TM)) y := Bundle.contMDiffAt_zeroSection _ _
    apply hz.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z he
    simp [Z,Pi.smul_apply',he]
  · have hn : ∀ᶠ y in 𝓝 x, OrthoAt g Z Finset.univ y := by
      filter_upwards [ho.mem_nhds hx,hne x (mem_singleton _)] with y hy he
      simpa only [OrthoAt,Z,Pi.smul_apply',he,Pi.one_apply,one_smul] using (hO hy).1
    obtain ⟨U,hU,hu,hx'⟩ := mem_nhds_iff.mp hn
    exact ⟨U,hu,hx',fun _ hy => hU hy⟩

theorem dual_frame_on (g : RiemannianMetric m X) (hθ : ContMDiff Iᵣ R ∞ θ)
    {S : Set X} (hS : IsCompact S) :
    ∃ (k : ℕ) (Z U : Fin k → TM),
      (∀ i, ContMDiff Iᵣ IT ∞ (T% (Z i)) ∧ HasCompactSupport (Z i)) ∧
      (∀ i, ContMDiff Iᵣ IT ∞ (T% (U i)) ∧ HasCompactSupport (U i)) ∧
      ∀ x ∈ S, ∀ v : TX x, v = ∑ i,
        (g.inner x v (Z i x) * Real.exp (-θ x)) • U i x := by
  classical
  choose F hF O hO hx ho using compact_local_frames g
  obtain ⟨s,c,Y,_,hY,ρ,cρ,sρ⟩ :=
    exists_finite_bump_partition (n:=m) hS O hO (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  let Z := fun i : s × Fin m => F (c i.1) i.2
  let U := fun i : s × Fin m => (fun x => ρ i.1 x * Real.exp (θ x)) • Z i
  let e := (Fintype.equivFin (s × Fin m)).symm
  refine ⟨_,Z ∘ e,U ∘ e,fun i => hF _ _,fun i => ⟨?_,?_⟩,fun x hxs v => ?_⟩
  · intro y
    have hexp := Real.contDiff_exp.contDiffAt.comp_contMDiffAt (hθ y)
    exact ((((ρ (e i).1).contMDiff y).mul hexp).smul_section ((hF _ _).1 y))
  · exact (hF _ _).2.smul_left
  let T := fun i : s × Fin m => (g.inner x v (Z i x) * Real.exp (-θ x)) • U i x
  change v = ∑ i, T (e i)
  rw [Equiv.sum_comp e T,Fintype.sum_prod_type]
  have heq (a : s) : (∑ j, T (a,j)) = ρ a x • v := by
    by_cases hz : ρ a x = 0
    · simp only [T,U,Pi.smul_apply',hz,zero_mul,zero_smul,smul_zero,Finset.sum_const_zero]
    have hr := ho (c a) x (sρ a (subset_tsupport _ hz))
    have hf : (∑ j, g.inner x (F (c a) j x) v • F (c a) j x) = v := assemble_coords hr v
    calc
      _ = ρ a x • ∑ j, g.inner x (F (c a) j x) v • F (c a) j x := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [T,U,Z,Pi.smul_apply',smul_smul,g.symm x v]
        congr 1
        rw [Real.exp_neg]
        field_simp
      _ = _ := by rw [hf]
  simp_rw [heq]
  rw [← Finset.sum_smul]
  have hsum : (∑ i, ρ i x) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (hY hxs)
  rw [hsum,one_smul]


end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
