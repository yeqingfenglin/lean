import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Complex.Schwarz

/-!
# Harmonic approximation on the unit circle

Real parts of holomorphic polynomials form an algebra on the circle.
Stone–Weierstrass gives uniform approximation of real boundary data,
with approximants extending as real parts of entire functions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Metric
open scoped Topology ContDiff ComplexConjugate

namespace KahlerRigidity.RealInverse

private abbrev Circle := sphere (0:ℂ) 1

private def mon (a : ℂ) (n : ℕ) (z : Circle) : ℝ := (a * z.val ^ n).re

private inductive Trig : (Circle → ℝ) → Prop
  | monomial (a : ℂ) (n : ℕ) : Trig (mon a n)
  | add {f g : Circle → ℝ} (hf : Trig f) (hg : Trig g) : Trig (f + g)

private theorem trig_const (a : ℝ) : Trig (fun _ => a) := by
  rw [show (fun _ : Circle => a) = mon a 0 by funext; simp [mon]]
  exact .monomial _ _

private theorem mon_mul {n m : ℕ} (h : m ≤ n) (a b : ℂ) :
    Trig (mon a n * mon b m) := by
  have he : mon a n * mon b m =
      mon ((2:ℂ)⁻¹ * (a*b)) (n+m) + mon ((2:ℂ)⁻¹ * (a*conj b)) (n-m) := by
    funext z
    have hz : z.val * conj z.val = 1 := by
      have hn : ‖z.val‖ = 1 := by simp
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
      norm_num
    have hh : z.val ^ n * (conj z.val) ^ m = z.val ^ (n-m) := by
      rw [← Nat.sub_add_cancel h] at *
      rw [pow_add,mul_assoc,← mul_pow,hz,one_pow,mul_one,Nat.add_sub_cancel]
    let A := a * z.val^n
    let B := b * z.val^m
    have h₁ : (2:ℂ)⁻¹ * (a*b) * z.val^(n+m) = (2:ℂ)⁻¹ * (A*B) := by
      unfold A B
      rw [pow_add]
      ring
    have h₂ : (2:ℂ)⁻¹ * (a*conj b) * z.val^(n-m) = (2:ℂ)⁻¹ * (A*conj B) := by
      unfold A B
      rw [map_mul,map_pow,← hh]
      ring
    change A.re * B.re = ((2:ℂ)⁻¹ * (a*b) * z.val^(n+m)).re +
      ((2:ℂ)⁻¹ * (a*conj b) * z.val^(n-m)).re
    rw [h₁,h₂]
    norm_num [Complex.mul_re, Complex.mul_im,Complex.inv_re, Complex.inv_im]
    ring
  rw [he]
  exact .add (.monomial _ _) (.monomial _ _)

private theorem trig_mul {f g : Circle → ℝ} (hf : Trig f) (hg : Trig g) :
    Trig (f * g) := by
  induction hf with
  | add hf₁ hf₂ ih₁ ih₂ =>
    rw [add_mul]
    exact .add ih₁ ih₂
  | monomial a n =>
    induction hg with
    | add hg₁ hg₂ ih₁ ih₂ =>
      rw [mul_add]
      exact .add ih₁ ih₂
    | monomial b m =>
      rcases le_total m n with h|h
      · exact mon_mul h a b
      rw [mul_comm]
      exact mon_mul h b a

private def reAlgebra : Subalgebra ℝ C(Circle,ℝ) where
  carrier := {f | Trig f}
  mul_mem' := fun hf hg => trig_mul hf hg
  one_mem' := trig_const 1
  add_mem' := fun hf hg => .add hf hg
  zero_mem' := trig_const 0
  algebraMap_mem' a := trig_const a

private theorem trig_entire {f : Circle → ℝ} (hf : Trig f) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ ∀ z : Circle, (P z.val).re = f z := by
  induction hf with
  | monomial a n => exact ⟨fun z => a * z^n,by fun_prop,fun _ => rfl⟩
  | @add f g hf hg ih₁ ih₂ =>
    obtain ⟨P,hP,hp⟩ := ih₁
    obtain ⟨Q,hQ,hq⟩ := ih₂
    exact ⟨P+Q,hP.add hQ,fun z => by simp [hp,hq]⟩

private theorem separates : reAlgebra.SeparatesPoints := by
  intro x y hxy
  have hm (a : ℂ) : mon a 1 ∈ (fun f : C(Circle, ℝ) => (f : Circle → ℝ)) '' (reAlgebra:Set _) :=
    ⟨⟨mon a 1,by unfold mon; fun_prop⟩, Trig.monomial a 1,rfl⟩
  by_cases h : x.val.re = y.val.re
  · refine ⟨mon Complex.I 1,hm _,?_⟩
    simp only [mon,pow_one,Complex.I_mul_re,ne_eq,neg_inj]
    exact fun he => hxy (Subtype.ext (Complex.ext h he))
  exact ⟨mon 1 1,hm _,by simpa [mon] using h⟩

theorem approximate {u : ℂ → ℝ} (hu : ContinuousOn u (sphere 0 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ ∀ z ∈ sphere (0:ℂ) 1, |(P z).re - u z| < δ := by
  obtain ⟨f,hf⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    reAlgebra separates _ (continuousOn_iff_continuous_domRestrict.mp hu) δ hδ
  obtain ⟨P,hP,h⟩ := trig_entire (show Trig f.val from f.property)
  refine ⟨P,hP,fun z hz => ?_⟩
  rw [h ⟨z,hz⟩,← Real.norm_eq_abs]
  exact hf ⟨z,hz⟩

end KahlerRigidity.RealInverse
