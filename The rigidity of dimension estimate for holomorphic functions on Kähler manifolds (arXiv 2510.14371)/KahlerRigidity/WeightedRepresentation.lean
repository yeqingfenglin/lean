import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Bounded pairings on a family of tests

We work with a real inner product throughout, including for complex-valued
functions. The relation formulation allows distinct tests to give the same
vector. This matters for both the weighted equation and interior regularity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Hahn–Banach and Riesz representation on a possibly nonclosed image.
The bound on squared norms forces the pairing to descend to that image. -/
theorem represent_tests (R : H → ℝ → Prop) (hz : R 0 0)
    (ha : ∀ x a y b, R x a → R y b → R (x + y) (a + b))
    (hs : ∀ (t : ℝ) x a, R x a → R (t • x) (t * a))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x a, R x a → a^2 ≤ M * ‖x‖^2) :
    ∃ w : H, ‖w‖^2 ≤ M ∧ ∀ x a, R x a → ⟪w,x⟫_ℝ = a := by
  let V : Submodule ℝ H :=
    { carrier := {x | ∃ a, R x a}
      zero_mem' := ⟨0,hz⟩
      add_mem' := by
        rintro x y ⟨a,hx⟩ ⟨b,hy⟩
        exact ⟨_,ha x a y b hx hy⟩
      smul_mem' := by
        rintro t x ⟨a,hx⟩
        exact ⟨_,hs t x a hx⟩ }
  have uniq (x : H) (a b : ℝ) (hx : R x a) (hy : R x b) : a = b := by
    have h := hb _ _ (ha _ _ _ _ hx (hs (-1) _ _ hy))
    simp only [neg_one_smul,add_neg_cancel,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero,neg_one_mul,← sub_eq_add_neg] at h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm h (sq_nonneg _)))
  choose f hf using (fun x : V => (show ∃ a, R x a from x.property))
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := fun x y => uniq _ _ _ (hf (x+y)) (ha _ _ _ _ (hf x) (hf y))
      map_smul' := fun t x => uniq _ _ _ (hf (t • x)) (hs t _ _ (hf x)) }
  have hl (x : V) : ‖L x‖ ≤ Real.sqrt M * ‖x‖ := by
    rw [Real.norm_eq_abs]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt hM]
    exact hb _ _ (hf x)
  let l := L.mkContinuous (Real.sqrt M) hl
  obtain ⟨g,hg,hgn⟩ := exists_extension_norm_eq V l
  let w := (InnerProductSpace.toDual ℝ H).symm g
  refine ⟨w,?_,fun x a hx => ?_⟩
  · have hn : ‖w‖ ≤ Real.sqrt M := by
      rw [show ‖w‖ = ‖g‖ from (InnerProductSpace.toDual ℝ H).symm.norm_map g,hgn]
      exact l.opNorm_le_bound (Real.sqrt_nonneg M) hl
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt hM)
  · let u : V := ⟨x,a,hx⟩
    calc
      ⟪w,x⟫_ℝ = (InnerProductSpace.toDual ℝ H) w x := rfl
      _ = g x := by rw [show (InnerProductSpace.toDual ℝ H) w = g by simp [w]]
      _ = l u := hg u
      _ = a := uniq x _ _ (hf u) hx

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem norm_sq_integral (v : Lp E 2 μ) :
    ‖v‖^2 = ∫ x, ‖v x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- Approximate the datum by a weak solution. Only the estimate on
smooth tests is required. No dense range assertion is needed. -/
theorem annihilator_approximation (T : ι → X → E)
    (hz : ∃ i, T i = 0)
    (ha : ∀ i j, ∃ k, T k = T i + T j)
    (hs : ∀ (t : ℝ) i, ∃ k, T k = t • T i)
    {ψ : X → E} (hψ : MemLp ψ 2 μ)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i, (∫ x, ⟪ψ x,T i x⟫_ℝ ∂μ)^2 ≤ M * ∫ x, ‖T i x‖^2 ∂μ)
    (hT : ∀ i, MemLp (T i) 2 μ) :
    ∃ h : X → E, MemLp h 2 μ ∧ (∫ x, ‖h x-ψ x‖^2 ∂μ) ≤ M ∧
      ∀ i, (∫ x, ⟪h x,T i x⟫_ℝ ∂μ) = 0 := by
  let u := hψ.toLp ψ
  let R (v : Lp E 2 μ) (a : ℝ) := (∃ i, v =ᵐ[μ] T i) ∧ a = ⟪u,v⟫_ℝ
  have hzero : R 0 0 := by
    obtain ⟨i,hi⟩ := hz
    exact ⟨⟨i,by rw [hi]; exact Lp.coeFn_zero _ _ _⟩,by simp⟩
  have hadd : ∀ x a y b, R x a → R y b → R (x+y) (a+b) := by
    rintro x _ y _ ⟨⟨i,hi⟩,rfl⟩ ⟨⟨j,hj⟩,rfl⟩
    obtain ⟨k,hk⟩ := ha i j
    exact ⟨⟨k,by rw [hk]; exact (Lp.coeFn_add x y).trans (hi.add hj)⟩,(inner_add_right ..).symm⟩
  have hsmul : ∀ (t : ℝ) x a, R x a → R (t • x) (t*a) := by
    rintro t x _ ⟨⟨i,hi⟩,rfl⟩
    obtain ⟨k,hk⟩ := hs t i
    refine ⟨⟨k,?_⟩,(real_inner_smul_right ..).symm⟩
    rw [hk]
    exact (Lp.coeFn_smul t x).trans (hi.const_smul t)
  have hbound : ∀ v a, R v a → a^2 ≤ M * ‖v‖^2 := by
    rintro v _ ⟨⟨i,hi⟩,rfl⟩
    rw [L2.inner_def,norm_sq_integral]
    have h := hψ.coeFn_toLp
    rw [integral_congr_ae (show (fun x => ⟪u x,v x⟫_ℝ) =ᵐ[μ]
        (fun x => ⟪ψ x,T i x⟫_ℝ) from by
          filter_upwards [h,hi] with x h₁ h₂ using congrArg₂ _ h₁ h₂),
      integral_congr_ae (show (fun x => ‖v x‖^2) =ᵐ[μ] (fun x => ‖T i x‖^2) from
        hi.mono fun x h => by simp [h])]
    exact hb i
  obtain ⟨w,hw,hrep⟩ := represent_tests R hzero hadd hsmul hM hbound
  refine ⟨fun x => ψ x - w x,hψ.sub (Lp.memLp w),?_,?_⟩
  · simpa only [norm_sq_integral,sub_sub_cancel_left,norm_neg] using hw
  intro i
  let v := (hT i).toLp (T i)
  have he : ⟪u-w,v⟫_ℝ = 0 := by
    rw [inner_sub_left,hrep v _ ⟨⟨i,(hT i).coeFn_toLp⟩,rfl⟩,sub_self]
  rw [L2.inner_def] at he
  refine (integral_congr_ae ?_).trans he
  filter_upwards [Lp.coeFn_sub u w,hψ.coeFn_toLp,(hT i).coeFn_toLp] with x h₁ h₂ h₃
  exact (congrArg₂ (inner ℝ) (h₁.trans (congrArg (fun z => z - w x) h₂)) h₃).symm


end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
