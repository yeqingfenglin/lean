import KahlerRigidity.FiniteFibersSimple

/-!
# Reduced fibers at simple coordinate roots

For an element nonzero modulo an ideal, a maximal ideal containing
its annihilator gives a point at which that element stays nonzero
in the local ring. The divided differences of the coordinate equations
show that each such local ring on a simple fiber is a field.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter Set
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.CheegerColding

variable {n k d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ,E)

namespace GrowthFieldGenerators

open MvPolynomial

local notation "A" => MvPolynomial (Fin n) ℂ

section Reduced

variable {ι : Type*}

local notation "U" => MvPolynomial ι ℂ

private def annihilatorIdeal (I : Ideal U) (q : U) : Ideal U where
  carrier := {p | p*q ∈ I}
  zero_mem' := by simp
  add_mem' := by
    intro r s hr hs
    change (r+s)*q ∈ I
    rw [add_mul]
    exact I.add_mem hr hs
  smul_mem' := by
    intro r s hs
    change (r*s)*q ∈ I
    rw [mul_assoc]
    exact I.mul_mem_left _ hs

private theorem reduced_criterion [Finite ι] (I : Ideal U)
    (hs : ∀ y ∈ zeroLocus ℂ I, ∀ i, ∃ D : U, eval y D ≠ 0 ∧
      D * (MvPolynomial.X i - C (y i)) ∈ I)
    (q : U) (hq : ∀ y ∈ zeroLocus ℂ I, eval y q = 0) : q ∈ I := by
  by_contra hn
  let J := annihilatorIdeal I q
  have hj : J ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    intro h
    exact hn (by simpa only [one_mul] using (show 1*q ∈ I from h))
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal _ hj
  obtain ⟨y,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  have hz (p : U) (hp : p*q ∈ I) : eval y p = 0 :=
    (mem_vanishingIdeal_singleton_iff y p).mp (hle hp)
  have hy : y ∈ zeroLocus ℂ I := fun p hp => hz p (I.mul_mem_right q hp)
  have hd (p : U) : ∃ D : U, eval y D ≠ 0 ∧ D * (p-C (eval y p)) ∈ I := by
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨1,by simp,by simp⟩
    | add p r h h' =>
      obtain ⟨D,hD,he⟩ := h
      obtain ⟨H,hH,hf⟩ := h'
      refine ⟨D*H,by rw [map_mul]; exact mul_ne_zero hD hH,?_⟩
      rw [map_add,map_add,add_sub_add_comm,mul_add]
      have h1 := I.mul_mem_left H he
      have h2 := I.mul_mem_left D hf
      rw [← mul_assoc,mul_comm H D] at h1
      rw [← mul_assoc] at h2
      exact I.add_mem h1 h2
    | mul_X p i h =>
      obtain ⟨D,hD,he⟩ := h
      obtain ⟨H,hH,hf⟩ := hs y hy i
      refine ⟨D*H,by rw [map_mul]; exact mul_ne_zero hD hH,?_⟩
      rw [map_mul,map_mul,eval_X]
      have h1 := I.mul_mem_left (H*MvPolynomial.X i) he
      have h2 := I.mul_mem_left (D*C (eval y p)) hf
      convert I.add_mem h1 h2 using 1
      ring
  obtain ⟨D,hD,he⟩ := hd q
  rw [hq _ hy,map_zero,sub_zero] at he
  exact hD (hz D he)

end Reduced

variable (B : GrowthFieldGenerators n d p)

local notation "T" => (Fin n ⊕ Fin B.k)
local notation "A₂" => MvPolynomial T ℂ

omit [IsManifold Iₙ 1 X] in
theorem fiberIdeal_of_base {z : E} (hz : eval z B.divisor ≠ 0)
    (q : A₂) (P : A) (hP : eval z P = 0) (he : ∀ x, eval (B.values x) q = eval (B.f x) P) :
    q ∈ B.fiberIdeal hz := by
  have h1 : (1 : X → ℂ) ∈ O n p 0 :=
    mem_growthSpace.mpr ⟨(holomorphicAlgebra n).one_mem,1,one_pos.le,by simp⟩
  obtain ⟨Q,hQ⟩ := B.represents 0 1 h1
  have hD : eval z (B.denominator 0) ≠ 0 := by
    rw [divisor,map_mul] at hz
    exact left_ne_zero_of_mul hz
  refine ⟨_,hD,fun i => P*Q i,fun _ => by simp [hP],fun x => ?_⟩
  have h := hQ x
  rw [Pi.one_apply,mul_one] at h
  rw [he,h,mul_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,mul_assoc]

def diffLift (P : Fin (k+1) → A) (q : A₂) (s : ℂ) : A₂ :=
  ∑ i, B.baseLift (P i) * ∑ j ∈ Finset.range i.val, q^j * C s^(i.val - 1 - j)

omit [IsManifold Iₙ 1 X] in
theorem eval_diffLift (P : Fin (k+1) → A) (q : A₂) (s : ℂ) (z : E) (u : Fin B.k → ℂ) :
    eval (Sum.elim z u) (B.diffLift P q s) = diffQuot P z (eval (Sum.elim z u) q) s := by
  simp only [diffLift,map_sum,map_mul,map_pow,B.eval_baseLift,eval_C,diffQuot]

namespace Equations

variable {B} (M : Equations B)

omit [IsManifold Iₙ 1 X] in
theorem extra_mem_fiberIdeal {z : E} (hz : eval z B.divisor ≠ 0)
    (i : Fin B.k) (s : ℂ) (hs : relation (M.coeff i) z s = 0) :
    B.diffLift (M.coeff i) (MvPolynomial.X (Sum.inr i)) s *
      (MvPolynomial.X (Sum.inr i) - C s) ∈ B.fiberIdeal hz := by
  let P : A := -(∑ j, M.coeff i j * C s ^ j.val)
  have hP (y) : eval y P = -relation (M.coeff i) y s := by
    simp only [P,map_neg,map_sum,map_mul,map_pow,eval_C,relation]
  refine B.fiberIdeal_of_base hz _ P (by rw [hP,hs,neg_zero]) (fun x => ?_)
  rw [hP,map_mul,map_sub,eval_X,eval_C]
  simp only [values,B.eval_diffLift,eval_X,Sum.elim_inr,diffQuot_mul,M.roots,zero_sub]

omit [IsManifold Iₙ 1 X] in
theorem reduced_fiber {z : E} (hz : eval z B.divisor ≠ 0) (hs : M.SimpleFiber z)
    (q : A₂) (hq : ∀ a : B.affine, B.affineProjection a = z →
      eval (Sum.elim a.val.1 a.val.2) q = 0) : q ∈ B.fiberIdeal hz := by
  apply reduced_criterion
  · intro y hy i
    obtain ⟨a,ha,rfl⟩ := B.point_of_fiberIdeal hz hy
    subst z
    cases i with
    | inl j =>
      exact ⟨1,by simp,by rw [one_mul]; exact B.base_mem_fiberIdeal hz j⟩
    | inr j =>
      refine ⟨B.diffLift (M.coeff j) (MvPolynomial.X (Sum.inr j)) (a.val.2 j),?_,
        M.extra_mem_fiberIdeal hz j _ (M.affine_subset a.2 j)⟩
      rw [B.eval_diffLift,eval_X,Sum.elim_inr]
      exact hs a rfl j
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := B.point_of_fiberIdeal hz hy
    exact hq a ha

omit [IsManifold Iₙ 1 X] in
theorem independent_fiber {z : E} (hz : eval z B.divisor ≠ 0) (hs : M.SimpleFiber z) :
    LinearIndependent ℂ (fun i : Fin B.k =>
      fun a : B.affineProjection ⁻¹' {z} => a.val.val.2 i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have he : c = 0 := by
    apply B.fiber_independent hz
    apply M.reduced_fiber hz hs
    intro a ha
    have h := congrFun hc ⟨a,ha⟩
    simpa only [map_sum,map_mul,eval_C,eval_X,Sum.elim_inr,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h
  exact fun i => congrFun he i

omit [IsManifold Iₙ 1 X] in
theorem card_fiber {z : E} (hz : eval z B.divisor ≠ 0) (hs : M.SimpleFiber z) :
    (B.affineProjection ⁻¹' {z}).ncard = B.k := by
  obtain ⟨hf,hb⟩ := B.affine_finite_fiber hz
  let := hf.fintype
  apply le_antisymm hb
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Set.fintypeCard_eq_ncard] using
    (M.independent_fiber hz hs).fintype_card_le_finrank

end Equations

theorem generic_fiber_card [ConnectedSpace X] :
    ∃ H : A, H ≠ 0 ∧ ∀ z, eval z H ≠ 0 →
      (B.affineProjection ⁻¹' {z}).Finite ∧ (B.affineProjection ⁻¹' {z}).ncard = B.k := by
  obtain ⟨M⟩ := B.equations_nonempty
  obtain ⟨H,hH,h⟩ := M.simple_fiber_divisor
  exact ⟨H,hH,fun z hz =>
    ⟨(B.affine_finite_fiber (h z hz).1).1,M.card_fiber (h z hz).1 (h z hz).2.2⟩⟩

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
