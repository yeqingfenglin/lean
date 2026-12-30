import KahlerRigidity.UniformDerivationFiltration
import KahlerRigidity.FiniteFibersPolynomial

/-!
# Derivations along an algebraic extension

A point derivation annihilating a regular tuple annihilates any fixed
extra function wherever a simple algebraic equation is available.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Module

namespace KahlerRigidity.UniformDerivation

open scoped Manifold Topology
open CheegerColding

variable {X : Type*} [MetricSpace X] {n : ℕ} [ChartedSpace (Fin n → ℂ) X]
  {p : X} {L T : Module.End ℂ (X → ℂ)}


open GrowthFieldGenerators MvPolynomial

local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)
local notation "A" => MvPolynomial (Fin n) ℂ

section

variable [IsManifold 𝓘(ℂ,Fin n → ℂ) 1 X] [ConnectedSpace X]

theorem simple_relation_of_regular {e : ℕ} {F : X → E} {h : X → ℂ}
    (hF : ∀ j, (fun x => F x j) ∈ O n p e)
    (hr : (HolomorphicImage.regular F).Nonempty)
    (hfin : ∀ l : ℕ, FiniteDimensional ℂ (O n p l))
    (hbound : ∀ l : ℕ, Module.finrank ℂ (O n p l) ≤ N₁ n l)
    (hh : h ∈ polys n p) :
    ∃ (r : ℕ) (P : Fin (r+2) → A), (∀ x, relation P (F x) (h x) = 0) ∧
      Dense {x | diffQuot P (F x) (h x) (h x) ≠ 0} := by
  obtain ⟨k,hk,b,u,hu,hu',hrep⟩ := exists_rational_generators hF hfin hbound
  let _ := hfin
  choose Q hQ hrepr using fun l => common_denominator (hrep l)
  have hd := differentiable_of_coordinates hF
  have hreg := HolomorphicImage.regular_dense hd hr
  obtain ⟨x,hx⟩ := hr
  have hs (r : ℕ) (a : Fin r → X) (z : E) (hz : ∀ i, F (a i) = z)
      (ha : ∀ i, a i ∈ HolomorphicImage.regular F)
      (hsep : ∀ i j, i ≠ j → ∃ l : ℕ, ∃ v ∈ O n p l, v (a i) ≠ v (a j)) : r ≤ e^n := by
    obtain ⟨l,v,hv,hi⟩ := separating_polynomial hsep
    obtain ⟨P,hP,he⟩ := algebraic_over_tuple hF hv hfin hbound
    exact regular_fiber_bound hd (hol (n := n) (p := p) ⟨l,hv⟩).continuous hP he hz ha hi
  let B : GrowthFieldGenerators n e p :=
    ⟨F,k,hk,b,u,hF,hu,hreg,hs,independent_of_regular hF hx,hu',Q,hQ,hrepr⟩
  obtain ⟨l,hl⟩ := hh
  obtain ⟨r,P,R,hR,he,hne⟩ := B.simple_relation B.algebraicOverBase hl
  exact ⟨r,P,he,(dense_nonzero_polynomial hd hreg hR).2.mono (fun y hy => hne y hy)⟩

end

/-- An additive point derivation, defined on all functions but tested
only on the polynomial-growth algebra. -/
structure PointRule (n : ℕ) [ChartedSpace (Fin n → ℂ) X] (p q : X)
    (δ : (X → ℂ) → ℂ) : Prop where
  constant : ∀ c : ℂ, δ (fun _ => c) = 0
  add : ∀ f ∈ polys n p, ∀ g ∈ polys n p, δ (f+g) = δ f + δ g
  mul : ∀ f ∈ polys n p, ∀ g ∈ polys n p, δ (f*g) = δ f * g q + f q * δ g

namespace PointRule

variable {q : X} {δ : (X → ℂ) → ℂ} (d : PointRule n p q δ)
include d

theorem sum {ι : Type*} (s : Finset ι) (f : ι → X → ℂ)
    (hf : ∀ i, f i ∈ polys n p) : δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (show δ 0 = 0 from d.constant 0)
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,d.add _ (hf a) _
      ((polys n p).sum_mem fun i _ => hf i),ih]

theorem power {h : X → ℂ} (hh : h ∈ polys n p) (k : ℕ) :
    δ (h ^ k) = (∑ j ∈ Finset.range k, h q ^ j * h q ^ (k-1-j)) * δ h := by
  induction k with
  | zero =>
    rw [pow_zero,Finset.range_zero,Finset.sum_empty,zero_mul]
    exact d.constant 1
  | succ k ih =>
    rw [pow_succ', d.mul h hh _ ((polys n p).pow_mem hh k), ih, Pi.pow_apply,
      Finset.sum_range_succ']
    have he : (∑ j ∈ Finset.range k, h q ^ (j+1) * h q ^ (k+1-1-(j+1))) =
        ∑ j ∈ Finset.range k, h q * (h q ^ j * h q ^ (k-1-j)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', show k+1-1-(i+1) = k-1-i from by omega, mul_assoc]
    rw [he,pow_zero,one_mul,Nat.add_sub_cancel,Nat.sub_zero, ← Finset.mul_sum]
    ring

theorem polynomial {F : X → E} (hF : ∀ i, (fun x => F x i) ∈ polys n p)
    (hz : ∀ i, δ (fun x => F x i) = 0) (P : A) :
    (fun x => eval (F x) P) ∈ polys n p ∧ δ (fun x => eval (F x) P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact ⟨(polys n p).algebraMap_mem c,d.constant c⟩
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨(polys n p).add_mem hP.1 hQ.1,?_⟩
    exact (d.add _ hP.1 _ hQ.1).trans (by rw [hP.2,hQ.2,add_zero])
  | mul_X P i hP =>
    simp only [map_mul,eval_X]
    refine ⟨(polys n p).mul_mem hP.1 (hF i),?_⟩
    exact (d.mul _ hP.1 _ (hF i)).trans (by rw [hP.2,hz i,zero_mul,mul_zero,add_zero])


theorem annihilate {F : X → E} {h : X → ℂ} {k : ℕ} {P : Fin (k+1) → A}
    (hF : ∀ i, (fun x => F x i) ∈ polys n p) (hh : h ∈ polys n p)
    (hz : ∀ i, δ (fun x => F x i) = 0)
    (he : ∀ x, relation P (F x) (h x) = 0)
    (hne : diffQuot P (F q) (h q) (h q) ≠ 0) : δ h = 0 := by
  let c := fun i x => eval (F x) (P i)
  have hc (i) : c i ∈ polys n p ∧ δ (c i) = 0 := d.polynomial hF hz (P i)
  have hr : (∑ i, c i * h ^ i.val) = 0 := by
    funext x
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
    exact he x
  apply (mul_eq_zero.mp (show diffQuot P (F q) (h q) (h q) * δ h = 0 from ?_)).resolve_left hne
  have he' := d.sum Finset.univ (fun i => c i * h ^ i.val)
    (fun i => (polys n p).mul_mem (hc i).1 ((polys n p).pow_mem hh _))
  rw [hr,show δ 0 = 0 from d.constant 0] at he'
  rw [diffQuot, Finset.sum_mul,he']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d.mul _ (hc i).1 _ ((polys n p).pow_mem hh _),(hc i).2,zero_mul,
    zero_add,d.power hh,mul_assoc]

end PointRule


end KahlerRigidity.UniformDerivation
