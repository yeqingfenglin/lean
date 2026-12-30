import KahlerRigidity.FiniteFibersSurjective

/-!
# Simple roots throughout the affine model off a divisor

The minimal relation of a nonzero regular function on the model has
nonzero constant term. Thus the projection of the zero set of that
function lies in a proper polynomial divisor. Apply this to the
derivative of each coordinate equation.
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

def baseLift := rename (R := ℂ) (Sum.inl : Fin n → T)

def relationLift (P : Fin (k+1) → A) (q : A₂) : A₂ :=
  ∑ i, B.baseLift (P i) * q ^ i.val

omit [IsManifold Iₙ 1 X] in
theorem eval_baseLift (P : A) (z : E) (u : Fin B.k → ℂ) :
    eval (Sum.elim z u) (B.baseLift P) = eval z P := eval_rename _ _ _

omit [IsManifold Iₙ 1 X] in
theorem eval_relationLift (P : Fin (k+1) → A) (q : A₂) (z : E) (u : Fin B.k → ℂ) :
    eval (Sum.elim z u) (B.relationLift P q) = relation P z (eval (Sum.elim z u) q) := by
  simp only [relationLift,map_sum,map_mul,map_pow,B.eval_baseLift,relation]

omit [IsManifold Iₙ 1 X] in
theorem growth_of_joint (q : A₂) :
    ∃ l, (fun x => eval (B.values x) q) ∈ O n p l := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    have h1 : (1 : X → ℂ) ∈ O n p 0 :=
      mem_growthSpace.mpr ⟨(holomorphicAlgebra n).one_mem,1,one_pos.le,by simp⟩
    refine ⟨0,?_⟩
    have he : (fun x => eval (B.values x) (C c)) = c • (1 : X → ℂ) := by ext; simp
    rw [he]
    exact (O n p 0).smul_mem c h1
  | add q r hq hr =>
    obtain ⟨l,h⟩ := hq
    obtain ⟨m,h'⟩ := hr
    refine ⟨max l m,?_⟩
    simp only [map_add]
    exact (O n p _).add_mem (growth_mono (le_max_left _ _) h)
      (growth_mono (le_max_right _ _) h')
  | mul_X q j hq =>
    obtain ⟨l,h⟩ := hq
    refine ⟨l + max d B.b,?_⟩
    simp only [map_mul,eval_X]
    exact growth_product h (B.values_growth j)

theorem affine_zero_divisor [ConnectedSpace X] (q : A₂)
    (hne : ∃ x, eval (B.values x) q ≠ 0) :
    ∃ R : A, R ≠ 0 ∧ ∀ a : B.affine, eval (B.affineProjection a) R ≠ 0 →
      eval (Sum.elim a.val.1 a.val.2) q ≠ 0 := by
  obtain ⟨l,hl⟩ := B.growth_of_joint q
  obtain ⟨r,P,hP,heq,hmin⟩ := B.minimal_relation B.algebraicOverBase hl
  let Q : Fin (r+1) → A := fun i => P i.succ
  let S := B.relationLift Q q
  have h : B.baseLift (P 0) + S * q ∈ B.equationsIdeal := by
    rw [B.mem_equationsIdeal]
    intro x
    have he := heq x
    rw [relation,Fin.sum_univ_succ] at he
    simp only [values,map_add,map_mul,B.eval_baseLift,S,B.eval_relationLift,relation,
      Finset.sum_mul,mul_assoc,Q]
    simpa only [values,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,mul_assoc] using he
  refine ⟨P 0,?_,fun a ha hz => ha ?_⟩
  · intro h0
    have hq : q ∉ B.equationsIdeal := fun h' => by
      obtain ⟨x,hx⟩ := hne
      exact hx ((B.mem_equationsIdeal _).mp h' x)
    rw [h0,map_zero,zero_add] at h
    have hs := (B.equationsIdeal_prime.mem_or_mem h).resolve_right hq
    have he (x) := (B.mem_equationsIdeal _).mp hs x
    obtain ⟨i,hi⟩ := B.nonconstant_relation hP heq
    apply hi
    apply congrFun (a := i)
    apply hmin
    intro x
    simpa only [values,S,B.eval_relationLift] using he x
  · have he := (B.mem_affine _).mp a.2 _ ((B.mem_equationsIdeal _).mp h)
    simpa only [affineProjection,map_add,map_mul,hz,mul_zero,add_zero,B.eval_baseLift] using he

namespace Equations

variable {B} (M : Equations B)

/-- The simple root condition on every point of a model fiber. -/
def SimpleFiber (z : E) : Prop :=
  ∀ a : B.affine, B.affineProjection a = z → ∀ i,
    diffQuot (M.coeff i) z (a.val.2 i) (a.val.2 i) ≠ 0

theorem simple_fiber_divisor [ConnectedSpace X] :
    ∃ H : A, H ≠ 0 ∧ ∀ z, eval z H ≠ 0 →
      eval z B.divisor ≠ 0 ∧ eval z M.Q ≠ 0 ∧ M.SimpleFiber z := by
  let q (i : Fin B.k) := B.relationLift (derivCoeffs (M.coeff i)) (MvPolynomial.X (Sum.inr i))
  have hq (i) : ∃ x, eval (B.values x) (q i) ≠ 0 := by
    obtain ⟨x,hx,_⟩ := M.good_dense.inter_nhds_nonempty (univ_mem : (univ : Set X) ∈ 𝓝 p)
    use x
    have he := M.simple x hx.2 i
    rw [diffQuot_diag] at he
    simpa only [values,q,B.eval_relationLift,eval_X,Sum.elim_inr] using he
  choose R hR hr using fun i => B.affine_zero_divisor (q i) (hq i)
  refine ⟨B.divisor * (M.Q * ∏ i, R i),mul_ne_zero B.divisor_ne
    (mul_ne_zero M.nonzero (Finset.prod_ne_zero_iff.mpr fun i _ => hR i)),?_⟩
  intro z hz
  rw [map_mul,map_mul,map_prod] at hz
  refine ⟨left_ne_zero_of_mul hz,left_ne_zero_of_mul (right_ne_zero_of_mul hz),?_⟩
  intro a ha i
  subst z
  have h := hr i a ((Finset.prod_ne_zero_iff.mp
    (right_ne_zero_of_mul (right_ne_zero_of_mul hz))) i (Finset.mem_univ _))
  rw [diffQuot_diag]
  simpa only [affineProjection,q,B.eval_relationLift,eval_X,Sum.elim_inr] using h

end Equations

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
