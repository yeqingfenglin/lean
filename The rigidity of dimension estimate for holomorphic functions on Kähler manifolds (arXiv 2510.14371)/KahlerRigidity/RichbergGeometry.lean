import KahlerRigidity.ContactTrace
import KahlerRigidity.RichbergPatches

/-!
# Smoothness and strict plurisubharmonicity of the glued function

The supporting hyperplane inequality gives a local scalar contact.
The second variation at that contact suffices to preserve strictness.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle
open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure
namespace KahlerRigidity.Richberg

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

set_option quotPrecheck false
local notation "TX" => TangentSpace (𝓡 m)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

variable {ι : Type*} {V : X → ℝ}

namespace Patches

variable (A : Patches V ι)
  (hs : ∀ i, ContMDiffOn (𝓡 m) 𝓘(ℝ, ℝ) ∞ (A.branch i) (A.domain i))

omit [IsManifold (𝓡 m) ∞ X] in
include hs in
theorem smooth : ContMDiff Iᵣ R ∞ A.glue := by
  intro x
  have hv : ContMDiffAt Iᵣ 𝓘(ℝ, (A.indices x → ℝ)) ∞ (A.values x) x :=
    contMDiffAt_pi_space.mpr fun i =>
      (hs i).contMDiffAt ((A.isOpen i).mem_nhds (A.mem_domain x i))
  obtain ⟨f,hf,hsol⟩ := level_smooth_branch (A.rates_pos x) (A.level_eq x)
  apply (hf.contMDiffAt.comp x hv).congr_of_eventuallyEq
  filter_upwards [A.level_near x,hv.continuousAt.eventually hsol] with y hy he
  exact level_unique (A.rates_pos x) hy he

end Patches

variable (K : ParallelComplexStructure D)

theorem planeTrace_scale (c : ℝ) (f : X → ℝ) (x : X) (v : TX x) :
    K.planeTrace (fun y => c * f y) x v = c * K.planeTrace f x v := by
  simp only [planeTrace, D.hessian_const_mul, mul_add]

theorem planeTrace_constant (c : ℝ) (x : X) (v : TX x) :
    K.planeTrace (fun _ => c) x v = 0 := by
  have he (w : TX x) : D.hessian (fun _ => c) x w w = 0 :=
    le_antisymm (D.hessian_nonpos_of_isLocalMax contMDiff_const
        (Eventually.of_forall (fun _ => le_rfl)) w)
      (D.hessian_nonneg_of_isLocalMin contMDiff_const
        (Eventually.of_forall (fun _ => le_rfl)) w)
  rw [planeTrace,he,he,add_zero]

theorem planeTrace_linear (s : Finset ι) (w : ι → ℝ) (f : ι → X → ℝ)
    {x : X} (h : ∀ i, SmoothGerm m (f i) x) (v : TX x) :
    SmoothGerm m (fun y => ∑ i ∈ s, w i * f i y) x ∧
    K.planeTrace (fun y => ∑ i ∈ s, w i * f i y) x v =
      ∑ i ∈ s, w i * K.planeTrace (f i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨Eventually.of_forall (fun _ => contMDiffAt_const),planeTrace_constant K _ _ _⟩
  | @insert i t hit ih =>
    simp only [Finset.sum_insert hit]
    have hi : SmoothGerm m (fun y => w i * f i y) x :=
      (h i).mono fun _ hy => contMDiffAt_const.mul hy
    refine ⟨?_,?_⟩
    · filter_upwards [hi,ih.1] with y h₁ h₂
      exact h₁.add h₂
    · rw [K.planeTrace_add hi ih.1, planeTrace_scale, ih.2]

theorem Patches.strict (A : Patches V ι)
    (hs : ∀ i, ContMDiffOn Iᵣ R ∞ (A.branch i) (A.domain i))
    (hp : ∀ i, ∀ y ∈ A.domain i, ∀ v, v ≠ 0 → 0 < K.planeTrace (A.branch i) y v)
    (x : X) (v : TX x) (hv : v ≠ 0) : 0 < K.planeTrace A.glue x v := by
  let w := slopeWeight (A.rates x) (A.values x x) (A.glue x)
  let f : A.indices x → X → ℝ := fun i => A.branch i
  have hf : ∀ i, SmoothGerm m (f i) x := fun i =>
    ((A.isOpen i).eventually_mem (A.mem_domain x i)).mono fun _ hy =>
      (hs i).contMDiffAt ((A.isOpen i).mem_nhds hy)
  obtain ⟨hF,tF⟩ := planeTrace_linear K Finset.univ w f hf v
  have hG : SmoothGerm m (fun y => (∑ i, w i) * A.glue y) x :=
    Eventually.of_forall (fun y => contMDiffAt_const.mul (A.smooth hs y))
  have hmax : IsLocalMax
      (fun y => (∑ i, w i * f i y) - (∑ i, w i) * A.glue y) x := by
    filter_upwards [A.level_near x] with y hy
    have ht := level_support _ _ _ _ _ (A.level_eq x) hy
    change (∑ i, w i * (f i y - f i x)) ≤ (∑ i, w i) * (A.glue y - A.glue x) at ht
    simp only [mul_sub,Finset.sum_sub_distrib] at ht
    linarith only [ht]
  have hc := (smooth_contact D hF hG hmax).2
  have hle : K.planeTrace (fun y => ∑ i, w i * f i y) x v ≤
      K.planeTrace (fun y => (∑ i, w i) * A.glue y) x v :=
    add_le_add (hc v) (hc (K.J x v))
  rw [tF,planeTrace_scale] at hle
  have hw : 0 < ∑ i, w i := slopeWeight_sum_pos (A.rates_pos x) (A.level_eq x)
  apply pos_of_mul_pos_right _ hw.le
  refine lt_of_lt_of_le ?_ hle
  have hn (i : A.indices x) : 0 ≤ w i := slopeWeight_nonneg (A.rates_pos x) _ _ i
  have ht (i : A.indices x) := hp i x (A.mem_domain x i) v hv
  have hex : ∃ i, 0 < w i := by
    by_contra! hz
    exact hw.not_ge (Finset.sum_nonpos fun i _ => hz i)
  obtain ⟨i,hi'⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hn j) (ht j).le)
    ⟨i,Finset.mem_univ i,mul_pos hi' (ht i)⟩

end KahlerRigidity.Richberg
