import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Real weights of a locally finite endomorphism

The operator on the ambient space only matters on the sum of the generalized
eigenspaces. On each finite dimensional invariant subspace it is the real
part of the semisimple factor, in the sense of spectral calculus.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Module

namespace KahlerRigidity.UniformDerivation


variable {V : Type*} [AddCommGroup V] [Module ℂ V] (L : Module.End ℂ V)

theorem exists_real_part :
    ∃ T : Module.End ℂ V, ∀ μ : ℂ, ∀ x ∈ L.maxGenEigenspace μ, T x = (μ.re : ℂ) • x := by
  classical
  let A := DFinsupp.lsum ℕ (fun μ => (L.maxGenEigenspace μ).subtype)
  let B := DFinsupp.lsum ℕ (fun μ => (μ.re : ℂ) • (L.maxGenEigenspace μ).subtype)
  have hA : LinearMap.ker A = ⊥ :=
    LinearMap.ker_eq_bot.mpr L.independent_maxGenEigenspace.dfinsupp_lsum_injective
  refine ⟨B.comp A.leftInverse, fun μ x hx => ?_⟩
  have hm : A (DFinsupp.single μ ⟨x,hx⟩) = x := by simp only [A, DFinsupp.lsum_single,
    Submodule.subtype_apply]
  rw [LinearMap.comp_apply, ← hm, LinearMap.leftInverse_apply_of_inj hA, hm]
  simp only [B, DFinsupp.lsum_single, LinearMap.smul_apply, Submodule.subtype_apply]

theorem le_span_of_invariant {P : Submodule ℂ V} [FiniteDimensional ℂ P]
    (hinv : ∀ x ∈ P, L x ∈ P) :
    P ≤ Submodule.span ℂ {x | x ∈ P ∧ ∃ μ, x ∈ L.maxGenEigenspace μ} := by
  suffices (⊤ : Submodule ℂ P) ≤
      Submodule.comap P.subtype
        (Submodule.span ℂ {x | x ∈ P ∧ ∃ μ, x ∈ L.maxGenEigenspace μ}) from
    fun x hx => this (Submodule.mem_top (R:=ℂ) (x:= (⟨x,hx⟩ : P)))
  rw [← Module.End.iSup_maxGenEigenspace_eq_top (L.restrict hinv)]
  refine iSup_le fun μ x hx => Submodule.subset_span ⟨x.property,μ,?_⟩
  rw [Module.End.maxGenEigenspace, Module.End.genEigenspace_restrict] at hx
  exact hx

variable {X : Type*} {A : Subalgebra ℂ (X → ℂ)}
  {L T : Module.End ℂ (X → ℂ)}

/-- The Leibniz rule lowers one nilpotence index in each of its two terms. -/
theorem gen_product (hinv : ∀ x ∈ A, L x ∈ A)
    (hmul : ∀ x ∈ A, ∀ y ∈ A, L (x*y) = L x * y + x * L y)
    {x y : X → ℂ} {μ ν : ℂ} (hx : x ∈ A) (hy : y ∈ A)
    (hxμ : x ∈ L.maxGenEigenspace μ) (hyν : y ∈ L.maxGenEigenspace ν) :
    x*y ∈ L.maxGenEigenspace (μ+ν) := by
  obtain ⟨a,ha⟩ := (L.mem_maxGenEigenspace μ x).mp hxμ
  obtain ⟨b,hb⟩ := (L.mem_maxGenEigenspace ν y).mp hyν
  clear hxμ hyν
  induction a generalizing x y b with
  | zero =>
    simp only [pow_zero, Module.End.one_apply] at ha
    rw [ha, zero_mul]
    exact Submodule.zero_mem _
  | succ a ia =>
    rw [pow_succ, Module.End.mul_apply] at ha
    have hxx : (L - μ • 1) x ∈ A := A.sub_mem (hinv x hx) (A.smul_mem hx μ)
    induction b generalizing y with
    | zero =>
      simp only [pow_zero, Module.End.one_apply] at hb
      rw [hb, mul_zero]
      exact Submodule.zero_mem _
    | succ b ib =>
      rw [pow_succ, Module.End.mul_apply] at hb
      have hyy : (L - ν • 1) y ∈ A := A.sub_mem (hinv y hy) (A.smul_mem hy ν)
      have h₁ := ia hxx hy ha (b:=b+1) (by rw [pow_succ, Module.End.mul_apply]; exact hb)
      have h₂ := ib hyy hb
      have he : (L - (μ+ν) • 1) (x*y) = (L - μ • 1) x * y + x * (L - ν • 1) y := by
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
          hmul x hx y hy, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, add_smul]
        abel
      obtain ⟨k,hk⟩ := (L.mem_maxGenEigenspace _ _).mp
        ((L.maxGenEigenspace _).add_mem h₁ h₂)
      exact (L.mem_maxGenEigenspace _ _).mpr ⟨k+1, by
        rw [pow_succ, Module.End.mul_apply, he, hk]⟩


theorem real_part_maps {V : Type*} [AddCommGroup V] [Module ℂ V]
    {L T : Module.End ℂ V} (hT : ∀ μ : ℂ, ∀ x ∈ L.maxGenEigenspace μ, T x = (μ.re : ℂ) • x)
    {P : Submodule ℂ V} [FiniteDimensional ℂ P]
    (hinv : ∀ x ∈ P, L x ∈ P) : ∀ x ∈ P, T x ∈ P := by
  intro x hx
  apply (show P ≤ P.comap T from ?_) hx
  apply (le_span_of_invariant L hinv).trans
  apply Submodule.span_le.mpr
  rintro y ⟨hy,μ,hyμ⟩
  rw [SetLike.mem_coe, Submodule.mem_comap,hT μ y hyμ]
  exact P.smul_mem _ hy

theorem real_part_mul
    (hT : ∀ μ : ℂ, ∀ x ∈ L.maxGenEigenspace μ, T x = (μ.re : ℂ) • x)
    (hinv : ∀ x ∈ A, L x ∈ A)
    (hmul : ∀ x ∈ A, ∀ y ∈ A, L (x*y) = L x * y + x * L y)
    (hspan : ∀ x ∈ A, x ∈ Submodule.span ℂ {y | y ∈ A ∧ ∃ μ, y ∈ L.maxGenEigenspace μ}) :
    ∀ x ∈ A, ∀ y ∈ A, T (x*y) = T x * y + x * T y := by
  intro x hx y hy
  have hxy := hspan x hx
  clear hx
  induction hxy using Submodule.span_induction with
  | zero => simp
  | add x z _ _ hx hz =>
    rw [add_mul, map_add, hx, hz, map_add, add_mul, add_mul]
    abel
  | smul a x _ hx => rw [smul_mul_assoc,map_smul,hx,smul_add,map_smul,smul_mul_assoc,smul_mul_assoc]
  | mem x hx =>
    obtain ⟨hx, μ, hxμ⟩ := hx
    have hsy := hspan y hy
    clear hy
    induction hsy using Submodule.span_induction with
    | zero => simp
    | add y z _ _ hy hz =>
      rw [mul_add,map_add,hy,hz,map_add,mul_add,mul_add]
      abel
    | smul a y _ hy => rw [mul_smul_comm,map_smul,hy,smul_add,map_smul,mul_smul_comm,mul_smul_comm]
    | mem y hy =>
      obtain ⟨hy,ν,hyν⟩ := hy
      rw [hT _ _ (gen_product hinv hmul hx hy hxμ hyν),hT _ _ hxμ,hT _ _ hyν,
        Complex.add_re,Complex.ofReal_add,add_smul,smul_mul_assoc,mul_smul_comm]

end KahlerRigidity.UniformDerivation
