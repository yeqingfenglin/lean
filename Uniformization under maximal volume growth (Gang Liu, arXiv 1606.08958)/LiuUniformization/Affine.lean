import LiuUniformization.Diagonal
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Changing polynomial generators of a closed affine image

The geometric inputs may be checked in any one generating family.
We transfer them to the coordinates given by the infinitesimal action.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology Module MvPolynomial
open scoped Manifold Topology
open KahlerRigidity

namespace LiuUniformization

variable {m n N : ℕ}

def polynomialMap (q : Fin m → MvPolynomial (Fin N) ℂ) (z : Space N) : Space m :=
  fun i => eval z (q i)

theorem differentiable_polynomialMap (q : Fin m → MvPolynomial (Fin N) ℂ) :
    Differentiable ℂ (polynomialMap q) := by
  apply differentiable_pi.mpr
  intro i
  change Differentiable ℂ (fun z : Space N => eval z (q i))
  induction q i using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiable_const _
  | add p r hp hr => simp only [map_add]; exact hp.add hr
  | mul_X p j hp => simp only [map_mul, eval_X]; exact hp.mul (differentiable_apply j)

theorem AlgebraicSet.closed {S : Set (Space N)} (h : AlgebraicSet S) : IsClosed S := by
  apply isClosed_of_closure_subset
  intro x hx
  apply h
  intro q hq
  have hcont : Continuous (fun z : Space N => eval z q) :=
    q.continuous_eval
  exact closure_minimal (s := S) (t := {z | eval z q = 0}) (fun z hz => hq z hz)
    (isClosed_eq hcont continuous_const) hx

variable {X : Type*}

/-- Polynomial maps inverse to each other on the parametrized images
transport the property of being cut out by polynomials. -/
theorem AlgebraicSet.transfer {F : X → Space m} {G : X → Space N}
    (h : AlgebraicSet (range F))
    (q : Fin m → MvPolynomial (Fin N) ℂ) (r : Fin N → MvPolynomial (Fin m) ℂ)
    (hq : ∀ x, polynomialMap q (G x) = F x) (hr : ∀ x, polynomialMap r (F x) = G x) :
    AlgebraicSet (range G) := by
  intro z hz
  have aux (P : MvPolynomial (Fin m) ℂ) (w : Space N) :
      eval w (aeval q P) = eval (polynomialMap q w) P :=
    comp_aeval_apply q (aeval w) P
  have hm : polynomialMap q z ∈ range F := by
    apply h
    intro P hp
    rw [← aux]
    apply hz
    rintro _ ⟨x,rfl⟩
    rw [aux,hq]
    exact hp _ (mem_range_self x)
  obtain ⟨x,hx⟩ := hm
  refine ⟨x,?_⟩
  rw [← hr,hx]
  funext i
  have hh := hz (aeval q (r i) - MvPolynomial.X i) (by
    rintro _ ⟨y,rfl⟩
    rw [map_sub,aux,hq,eval_X,sub_eq_zero]
    exact congrFun (hr y) i)
  rw [map_sub,aux,eval_X,sub_eq_zero] at hh
  exact hh

variable {A : Subalgebra ℂ (X → ℂ)}

def values (f : Fin N → A) (x : X) : Space N := fun i => (f i).val x

/-- The constant coordinate is allowed but need not be listed. -/
def withConstants (f : Fin N → A) : Submodule ℂ A :=
  Submodule.span ℂ (range f) ⊔ ℂ ∙ (1 : A)

theorem polynomial_of_mem {f : Fin N → A} {g : A} (hg : g ∈ withConstants f) :
    ∃ q : MvPolynomial (Fin N) ℂ, ∀ x, eval (values f x) q = g.val x := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hg
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  suffices ∃ q : MvPolynomial (Fin N) ℂ, ∀ x, eval (values f x) q = u.val x by
    obtain ⟨q,hq⟩ := this
    refine ⟨q + C c,fun x => ?_⟩
    rw [map_add,hq,eval_C]
    change u.val x + c = u.val x + c * 1
    rw [mul_one]
  refine Submodule.span_induction (p := fun u _ =>
    ∃ q : MvPolynomial (Fin N) ℂ, ∀ x, eval (values f x) q = u.val x) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i,rfl⟩
    exact ⟨MvPolynomial.X i,fun x => eval_X _⟩
  · exact ⟨0,fun x => map_zero _⟩
  · rintro u v _ _ ⟨q,hq⟩ ⟨r,hr⟩
    exact ⟨q + r,fun x => by rw [map_add,hq,hr]; rfl⟩
  · rintro a u _ ⟨q,hq⟩
    exact ⟨C a * q,fun x => by rw [map_mul,eval_C,hq]; rfl⟩

theorem polynomial_change {f : Fin N → A} {g : Fin m → A}
    (ht : withConstants g ≤ withConstants f) :
    ∃ q : Fin m → MvPolynomial (Fin N) ℂ, ∀ x, polynomialMap q (values f x) = values g x := by
  choose q hq using fun i => polynomial_of_mem (f := f) (g := g i)
    (ht (Submodule.mem_sup_left (Submodule.subset_span (mem_range_self i))))
  exact ⟨q,fun x => funext fun i => hq i x⟩

theorem basis_span {V : Submodule ℂ A} (b : Basis (Fin N) ℂ V) :
    Submodule.span ℂ (range (fun i => (b i).val)) = V := by
  have h := congrArg (Submodule.map V.subtype) b.span_eq
  rw [Submodule.map_span,← range_comp,Submodule.map_subtype_top] at h
  exact h

variable [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "Iₙ" => 𝓘(ℂ, Space n)

/-- A topological embedding with injective differential and algebraic image. -/
structure AffineEmbedding (n : ℕ) {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
    {A : Subalgebra ℂ (X → ℂ)} (f : Fin N → A) : Prop where
  embedding : IsEmbedding (values f)
  immersion : ∀ x, Function.Injective (mfderiv 𝓘(ℂ, Space n) 𝓘(ℂ, Space N) (values f) x)
  algebraic : AlgebraicSet (range (values f))

theorem AffineEmbedding.change {f : Fin m → A} {g : Fin N → A} (hf : AffineEmbedding n f)
    (hg : MDifferentiable Iₙ 𝓘(ℂ, Space N) (values g))
    (he : withConstants f = withConstants g) : AffineEmbedding n g := by
  obtain ⟨q,hq⟩ := polynomial_change he.le
  obtain ⟨r,hr⟩ := polynomial_change he.ge
  have heq : polynomialMap q ∘ values g = values f := funext hq
  have hd := differentiable_polynomialMap q
  refine ⟨IsEmbedding.of_comp hg.continuous hd.continuous (by rw [heq]; exact hf.embedding),
    fun x => ?_, hf.algebraic.transfer q r hq hr⟩
  have hx := hf.immersion x
  rw [← heq, mfderiv_comp _ (hd.mdifferentiable _) (hg _)] at hx
  exact fun u v h => hx (congrArg (mfderiv 𝓘(ℂ, Space N) 𝓘(ℂ, Space m)
    (polynomialMap q) (values g x)) h)

end LiuUniformization

