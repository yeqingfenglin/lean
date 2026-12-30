import KahlerRigidity.VectorMass
import KahlerRigidity.VectorBochnerLinear
import KahlerRigidity.VectorBochnerGreen

/-!
# Dual existence for the tangent-bundle equation

A measurable orthonormal frame and half of the weight identify the
section norm with an ordinary vector-valued L² norm. Hahn–Banach acts
on the entire linear image of the compactly supported tests.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod (𝓡 m))

variable {V W A : ∀ x : X, TangentSpace (𝓡 m) x} {θ : X → ℝ} {x : X}


def WeakField (θ : X → ℝ) (V : TM) : Prop :=
  ∀ W : TM, ContMDiff Iᵣ IT ∞ (T% W) → HasCompactSupport W →
    (∫ x, g.inner x (V x) (weightedLaplacian K θ W x) *
      Real.exp (-θ x) ∂g.volumeMeasure) = 0

theorem field_from_test_estimate (B : MeasurableFrame g)
    (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (cV : HasCompactSupport V)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ W : TM, ContMDiff Iᵣ IT ∞ (T% W) → HasCompactSupport W →
      (∫ x, g.inner x (V x) (weightedLaplacian K θ W x) *
        Real.exp (-θ x) ∂g.volumeMeasure)^2 ≤
      M * ∫ x, g.inner x (weightedLaplacian K θ W x) (weightedLaplacian K θ W x) *
        Real.exp (-θ x) ∂g.volumeMeasure) :
    ∃ U : TM, MemLp (B.weighted θ U) 2 g.volumeMeasure ∧ WeakField K θ U ∧
      Integrable (fun x => g.inner x (U x - V x) (U x - V x) * Real.exp (-θ x))
        g.volumeMeasure ∧
      (∫ x, g.inner x (U x - V x) (U x - V x) * Real.exp (-θ x) ∂g.volumeMeasure) ≤ M := by
  let τ := {W : TM // ContMDiff Iᵣ IT ∞ (T% W) ∧ HasCompactSupport W}
  let T := fun p : τ => B.weighted θ (weightedLaplacian K θ p.val)
  have hv := B.weighted_mem hθ.continuous hV cV
  have hT (p : τ) : MemLp (T p) 2 g.volumeMeasure :=
    B.weighted_mem hθ.continuous (weightedLaplacian_smooth K hθ p.property.1)
      (weightedLaplacian_support K θ p.property.1 p.property.2)
  have ha (p q : τ) : ∃ r, T r = T p + T q := by
    refine ⟨⟨p.val + q.val,(fun x => (p.property.1 x).add_section (q.property.1 x)),
        p.property.2.add q.property.2⟩,?_⟩
    unfold T
    dsimp only
    rw [weightedLaplacian_add K θ p.property.1 q.property.1,B.weighted_add]
  have hs (t : ℝ) (p : τ) : ∃ q, T q = t • T p := by
    have hh : HasCompactSupport (t • p.val) :=
      HasCompactSupport.of_support_subset_isCompact p.property.2.isCompact fun x hx =>
        subset_tsupport p.val fun he => hx (by simp [he])
    have hconst : ContMDiff Iᵣ R ∞ (fun _ : X => t) := contMDiff_const
    refine ⟨⟨t • p.val,(fun x => (hconst x).smul_section (p.property.1 x)),hh⟩,?_⟩
    unfold T
    dsimp only
    rw [weightedLaplacian_const_smul K θ t p.property.1,B.weighted_smul]
  have hz : ∃ p, T p = 0 := by simpa using hs 0 ⟨V,hV,cV⟩
  have hb (p : τ) :
      (∫ x, ⟪B.weighted θ V x,T p x⟫_ℝ ∂g.volumeMeasure)^2 ≤
        M * ∫ x, ‖T p x‖^2 ∂g.volumeMeasure := by
    simp only [T,B.norm_weighted,B.inner_weighted]
    exact h p.val p.property.1 p.property.2
  obtain ⟨u,hu,hm,ht⟩ := UniformWeight.annihilator_approximation T hz ha hs hv hM hb hT
  let U := B.unweight θ u
  have he : B.weighted θ U = u := B.weighted_unweight θ u
  have hu' : MemLp (B.weighted θ U) 2 g.volumeMeasure := he.symm ▸ hu
  refine ⟨U,hu',?_,?_⟩
  · intro W hW cW
    have ht' := ht ⟨W,hW,cW⟩
    rw [← he] at ht'
    simpa only [T,B.inner_weighted] using ht'
  · have hq : MemLp (B.weighted θ (U-V)) 2 g.volumeMeasure :=
      (B.weighted_sub θ U V).symm ▸ hu'.sub hv
    have hi := (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
    have hc := B.weighted_sub θ U V
    rw [he] at hc
    have hf : (∫ x, ‖B.weighted θ (U-V) x‖^2 ∂g.volumeMeasure) ≤ M := by
      simpa only [hc,Pi.sub_apply] using hm
    simpa only [B.norm_weighted,Pi.sub_apply] using And.intro hi hf

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
