import KahlerRigidity.FiniteFibersProjection

/-!
# Nonempty fibers of the affine projection

Away from the constant and multiplication denominators, specialize the
span of the generators to the prescribed value of the base coordinates.
Independence makes the resulting ideal proper. Hilbert's Nullstellensatz
then gives a point of the affine model above that value.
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

variable (B : GrowthFieldGenerators n d p)

local notation "T" => (Fin n ⊕ Fin B.k)
local notation "A₂" => MvPolynomial T ℂ

/-- The coefficients in the rational basis vanish at the given point.
Only representations with denominators invertible at that point are used. -/
def VanishesInFiber (z : E) (q : A₂) : Prop :=
  ∃ D : A, eval z D ≠ 0 ∧ ∃ P : Fin B.k → A, (∀ i, eval z (P i) = 0) ∧
    ∀ x, eval (B.f x) D * eval (B.values x) q =
      ∑ i, eval (B.f x) (P i) * B.u i x

omit [IsManifold Iₙ 1 X] in
theorem vanishes_add {z : E} {q r : A₂}
    (hq : B.VanishesInFiber z q) (hr : B.VanishesInFiber z r) :
    B.VanishesInFiber z (q+r) := by
  obtain ⟨D,hD,P,hP,he⟩ := hq
  obtain ⟨H,hH,Q,hQ,hf⟩ := hr
  refine ⟨D*H,by rw [map_mul]; exact mul_ne_zero hD hH,
    fun i => H*P i + D*Q i,fun i => by simp [hP,hQ],fun x => ?_⟩
  rw [map_mul,map_add,mul_add,mul_comm (eval (B.f x) D),mul_assoc,he,
    mul_comm (eval (B.f x) H) (eval (B.f x) D),mul_assoc,hf,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [map_add,map_mul,add_mul,mul_assoc]

omit [IsManifold Iₙ 1 X] in
theorem vanishes_mul_base {z : E} {q r : A₂} (S : A)
    (hr : ∀ x, eval (B.values x) r = eval (B.f x) S)
    (hq : B.VanishesInFiber z q) : B.VanishesInFiber z (r*q) := by
  obtain ⟨D,hD,P,hP,he⟩ := hq
  refine ⟨D,hD,fun i => S*P i,fun i => by simp [hP],fun x => ?_⟩
  rw [map_mul,hr,mul_left_comm,he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,mul_assoc]

omit [IsManifold Iₙ 1 X] in
theorem vanishes_mul_extra {z : E} (hz : eval z B.divisor ≠ 0)
    {q : A₂} (t : Fin B.k) (hq : B.VanishesInFiber z q) :
    B.VanishesInFiber z (MvPolynomial.X (Sum.inr t)*q) := by
  rw [divisor,map_mul] at hz
  obtain ⟨D,hD,P,hP,he⟩ := hq
  let H := B.denominator (B.b+B.b)
  choose Q hQ using fun i => B.represents _ _ (growth_product (B.growth i) (B.growth t))
  refine ⟨D*H,by rw [map_mul]; exact mul_ne_zero hD (right_ne_zero_of_mul hz),
    fun j => ∑ i, P i * Q i j,fun j => by simp [hP],fun x => ?_⟩
  have hf (i) : eval (B.f x) H * (B.u i x * B.u t x) =
      ∑ j, eval (B.f x) (Q i j) * B.u j x := hQ i x
  rw [map_mul,map_mul,eval_X]
  change eval (B.f x) D * eval (B.f x) H * (B.u t x * eval (B.values x) q) = _
  rw [mul_comm (B.u t x),mul_mul_mul_comm,he,Finset.sum_mul]
  simp only [map_sum,map_mul,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, mul_left_comm (B.u i x),hf,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

omit [IsManifold Iₙ 1 X] in
theorem vanishes_mul {z : E} (hz : eval z B.divisor ≠ 0)
    {q : A₂} (r : A₂) (hq : B.VanishesInFiber z q) :
    B.VanishesInFiber z (r*q) := by
  induction r using MvPolynomial.induction_on with
  | C c => exact B.vanishes_mul_base (C c) (fun _ => by simp) hq
  | add r s hr hs =>
    rw [add_mul]
    exact B.vanishes_add hr hs
  | mul_X r j hr =>
    rw [mul_comm r,mul_assoc]
    cases j with
    | inl j =>
      exact B.vanishes_mul_base (MvPolynomial.X j) (fun x => by rw [eval_X,eval_X]; rfl) hr
    | inr j => exact B.vanishes_mul_extra hz j hr

/-- The specialized ideal, before passage to its radical. -/
def fiberIdeal {z : E} (hz : eval z B.divisor ≠ 0) : Ideal A₂ where
  carrier := {q | B.VanishesInFiber z q}
  zero_mem' := ⟨1,by simp,0,by simp,fun _ => by simp⟩
  add_mem' := B.vanishes_add
  smul_mem' r _ h := B.vanishes_mul hz r h

omit [IsManifold Iₙ 1 X] in
theorem equations_le_fiberIdeal {z : E} (hz : eval z B.divisor ≠ 0) :
    B.equationsIdeal ≤ B.fiberIdeal hz := by
  intro r hr
  refine ⟨1,by simp,0,by simp,fun x => ?_⟩
  simp [(B.mem_equationsIdeal _).mp hr x]

omit [IsManifold Iₙ 1 X] in
theorem base_mem_fiberIdeal {z : E} (hz : eval z B.divisor ≠ 0) (j : Fin n) :
    MvPolynomial.X (Sum.inl j) - C (z j) ∈ B.fiberIdeal hz := by
  have h1 : (1 : X → ℂ) ∈ O n p 0 :=
    mem_growthSpace.mpr ⟨(holomorphicAlgebra n).one_mem,1,one_pos.le,by simp⟩
  obtain ⟨P,hP⟩ := B.represents 0 1 h1
  have hD : eval z (B.denominator 0) ≠ 0 := by
    rw [divisor,map_mul] at hz
    exact left_ne_zero_of_mul hz
  refine ⟨_,hD,fun i => (MvPolynomial.X j-C (z j))*P i,fun _ => by simp,fun x => ?_⟩
  have he := hP x
  rw [Pi.one_apply,mul_one] at he
  rw [map_sub,eval_X,eval_C,he,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul,map_sub,eval_X,eval_C,values,Sum.elim_inl]
  ring

omit [IsManifold Iₙ 1 X] in
theorem fiber_independent {z : E} (hz : eval z B.divisor ≠ 0)
    {c : Fin B.k → ℂ}
    (hc : (∑ i, C (c i) * MvPolynomial.X (Sum.inr i)) ∈ B.fiberIdeal hz) : c = 0 := by
  obtain ⟨D,hD,P,hP,he⟩ := hc
  have hi : (fun i => D*C (c i)-P i) = 0 := by
    apply B.independent
    intro x
    simp only [map_sub,map_mul,eval_C,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
    have h := he x
    simp only [map_sum,map_mul,eval_C,eval_X,Finset.mul_sum,values,Sum.elim_inr,extra] at h
    simpa only [mul_assoc] using h
  funext i
  have h := congrArg (eval z) (congrFun hi i)
  simp only [Pi.zero_apply,map_sub,map_zero,map_mul,eval_C,hP,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hD

theorem generator_nonempty : Nonempty (Fin B.k) := by
  rcases isEmpty_or_nonempty (Fin B.k) with h|h
  · have h1 : (1 : X → ℂ) ∈ O n p 0 :=
      mem_growthSpace.mpr ⟨(holomorphicAlgebra n).one_mem,1,one_pos.le,by simp⟩
    obtain ⟨P,hP⟩ := B.represents 0 1 h1
    obtain ⟨x,hx,_⟩ := (B.denominator_dense 0).2.inter_nhds_nonempty
      (univ_mem : (univ : Set X) ∈ 𝓝 p)
    exact False.elim (hx (by simpa using hP x))
  · exact h

theorem fiberIdeal_proper {z : E} (hz : eval z B.divisor ≠ 0) :
    B.fiberIdeal hz ≠ ⊤ := by
  intro h
  obtain ⟨i⟩ := B.generator_nonempty
  have he : (1 : Fin B.k → ℂ) = 0 := B.fiber_independent hz (by rw [h]; exact Submodule.mem_top)
  exact one_ne_zero (congrFun he i : (1 : ℂ) = 0)

omit [IsManifold Iₙ 1 X] in
theorem point_of_fiberIdeal {z : E} (hz : eval z B.divisor ≠ 0)
    {y : T → ℂ} (hy : y ∈ zeroLocus ℂ (B.fiberIdeal hz)) :
    ∃ a : B.affine, B.affineProjection a = z ∧ Sum.elim a.val.1 a.val.2 = y := by
  let a := (fun i => y (Sum.inl i),fun j => y (Sum.inr j))
  have ha : Sum.elim a.1 a.2 = y := by funext i; cases i <;> rfl
  have hm : a ∈ B.affine := by
    change Sum.elim a.1 a.2 ∈ zeroLocus ℂ B.equationsIdeal
    rw [ha]
    exact zeroLocus_anti_mono (B.equations_le_fiberIdeal hz) hy
  refine ⟨⟨a,hm⟩,?_,ha⟩
  funext i
  have he : eval y (MvPolynomial.X (Sum.inl i) - C (z i)) = 0 :=
    hy _ (B.base_mem_fiberIdeal hz i)
  rw [map_sub,eval_X,eval_C,sub_eq_zero] at he
  exact he

/-- Every base point off the divisor lifts to the affine model. -/
theorem affine_exists {z : E} (hz : eval z B.divisor ≠ 0) :
    ∃ a : B.affine, B.affineProjection a = z := by
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal _ (B.fiberIdeal_proper hz)
  obtain ⟨y,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  have hy : y ∈ zeroLocus ℂ (B.fiberIdeal hz) :=
    fun _ h => (mem_vanishingIdeal_singleton_iff _ _).mp (hle h)
  obtain ⟨a,ha,_⟩ := B.point_of_fiberIdeal hz hy
  exact ⟨a,ha⟩

theorem affine_surjective :
    Function.Surjective ({z | eval z B.divisor ≠ 0}.restrictPreimage B.affineProjection) := by
  rintro ⟨z,hz⟩
  obtain ⟨a,ha⟩ := B.affine_exists hz
  exact ⟨⟨a,by change eval (B.affineProjection a) B.divisor ≠ 0; rw [ha]; exact hz⟩,Subtype.ext ha⟩

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
