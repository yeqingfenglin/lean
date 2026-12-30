import KahlerRigidity.FiniteCoordinatesGraph

/-!
# The multiplication table of the growth generators

Away from a single polynomial divisor, the restrictions of the extra
generators to a projection fiber span a unital algebra. This persists on
the closure of the joint value set, and bounds the size of every fiber
there by the number of extra generators.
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

variable (B : GrowthFieldGenerators n d p)

open MvPolynomial

/-- A uniform bound on the lengths of injective lists also proves
finiteness, so the natural cardinality is genuine. -/
theorem finite_ncard_of_lists {Y : Type*} {S : Set Y} {N : ℕ}
    (bound : ∀ {r : ℕ} (a : Fin r → S), Function.Injective a → r ≤ N) :
    S.Finite ∧ S.ncard ≤ N := by
  have hf : S.Finite := by
    by_contra hn
    have : Infinite S := Set.infinite_coe_iff.mpr hn
    exact Nat.not_succ_le_self N (bound (fun i : Fin (N+1) => Infinite.natEmbedding S i)
      ((Infinite.natEmbedding S).injective.comp Fin.val_injective))
  have := hf.fintype
  refine ⟨hf,?_⟩
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact bound (Fintype.equivFin S).symm (Fintype.equivFin S).symm.injective

private theorem interpolation_bound {r : ℕ} (v : Fin k → Fin r → ℂ)
    (hi : Function.Injective (fun i => fun t => v t i))
    (h1 : (1 : Fin r → ℂ) ∈ Submodule.span ℂ (range v))
    (hm : ∀ t u, v t * v u ∈ Submodule.span ℂ (range v)) : r ≤ k := by
  let S := Submodule.span ℂ (range v)
  have hm' (t) (g : Fin r → ℂ) (hg : g ∈ S) : v t * g ∈ S := by
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u,rfl⟩ := hx
      exact hm t u
    | zero => rw [mul_zero]; exact S.zero_mem
    | add f g _ _ hf hg => rw [mul_add]; exact S.add_mem hf hg
    | smul a f _ hf => rw [mul_smul_comm]; exact S.smul_mem a hf
  have delta (i : Fin r) (T : Finset (Fin r)) :
      ∃ g ∈ S, g i = 1 ∧ ∀ j ∈ T, i ≠ j → g j = 0 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,h1,rfl,by simp⟩
    | @insert j T _ ih =>
      obtain ⟨g,hg,hgi,hgj⟩ := ih
      by_cases hij : i = j
      · subst j
        exact ⟨g,hg,hgi,by simpa [Finset.mem_insert] using hgj⟩
      have hne : ∃ t, v t i ≠ v t j := by
        by_contra! h
        exact hij (hi (funext h))
      obtain ⟨t,ht⟩ := hne
      refine ⟨(v t i - v t j)⁻¹ • (v t * g - v t j • g),
        S.smul_mem _ (S.sub_mem (hm' t g hg) (S.smul_mem _ hg)),?_,?_⟩
      · simp [hgi,sub_ne_zero.mpr ht]
      · intro l hl hil
        rcases Finset.mem_insert.mp hl with rfl | h
        · simp
        · simp [hgj l h hil]
  choose g hg hgi hgj using fun i => delta i Finset.univ
  have htop : S = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro f
    have h : f = ∑ i, f i • g i := by
      ext i
      rw [Finset.sum_apply,Finset.sum_eq_single i]
      · simp [hgi]
      · exact fun j _ hji => by simp [hgj j i (Finset.mem_univ _) hji]
      · simp
    rw [h]
    exact S.sum_mem (fun i _ => S.smul_mem _ (hg i))
  have hle : Module.finrank ℂ S ≤ Fintype.card (Fin k) := finrank_range_le_card (R := ℂ) v
  rwa [htop,finrank_top,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at hle

/-- One polynomial controls the constant and multiplication identities. -/
def divisor : MvPolynomial (Fin n) ℂ := B.denominator 0 * B.denominator (B.b+B.b)

omit [IsManifold Iₙ 1 X] in
theorem divisor_ne : B.divisor ≠ 0 := mul_ne_zero (B.nonzero _) (B.nonzero _)

local notation "A" => MvPolynomial (Fin n) ℂ

omit [IsManifold Iₙ 1 X] in
private theorem extend_identity {l : ℕ} {v : X → ℂ} (hv : v ∈ O n p l)
    (G : (Fin B.k → ℂ) → ℂ) (hc : Continuous G) (he : ∀ x, G (B.extra x) = v x) :
    ∃ P : Fin B.k → A, ∀ a : B.hull,
      eval (B.projection a) (B.denominator l) * G a.val.2 =
        ∑ i, eval (B.projection a) (P i) * a.val.2 i := by
  obtain ⟨P,hP⟩ := B.represents l v hv
  let S : Set (E × (Fin B.k → ℂ)) := {a | eval a.1 (B.denominator l) * G a.2 =
    ∑ i, eval a.1 (P i) * a.2 i}
  have hs : IsClosed S := by
    refine isClosed_eq (((MvPolynomial.continuous_eval _).comp continuous_fst).mul
      (hc.comp continuous_snd)) ?_
    exact continuous_finsetSum _ fun i _ =>
      ((MvPolynomial.continuous_eval _).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  have hsub : range B.graphMap ⊆ S := by
    rintro _ ⟨x,rfl⟩
    change eval (B.f x) (B.denominator l) * G (B.extra x) =
      ∑ i, eval (B.f x) (P i) * B.u i x
    rw [he,hP]
  exact ⟨P,fun a => closure_minimal hsub hs a.2⟩

omit [IsManifold Iₙ 1 X] in
theorem hull_product (t u : Fin B.k) :
    ∃ P : Fin B.k → A, ∀ a : B.hull,
      eval (B.projection a) (B.denominator (B.b+B.b)) * (a.val.2 t * a.val.2 u) =
        ∑ i, eval (B.projection a) (P i) * a.val.2 i :=
  B.extend_identity (growth_product (B.growth t) (B.growth u)) (fun v => v t * v u)
    ((continuous_apply _).mul (continuous_apply _)) (fun _ => rfl)

omit [IsManifold Iₙ 1 X] in
theorem algebraic_bound {z : E} (hz : eval z B.divisor ≠ 0) {r : ℕ}
    (a : Fin r → B.hull) (ha : ∀ i, B.projection (a i) = z) (hi : Function.Injective a) :
    r ≤ B.k := by
  rw [divisor,map_mul] at hz
  let v : Fin B.k → Fin r → ℂ := fun t i => (a i).val.2 t
  have hlin (l : ℕ) (hl : eval z (B.denominator l) ≠ 0) (w : Fin r → ℂ)
      (P : Fin B.k → A) (hw : ∀ i, eval z (B.denominator l) * w i =
        ∑ t, eval z (P t) * v t i) : w ∈ Submodule.span ℂ (range v) := by
    let S := Submodule.span ℂ (range v)
    have h : w = (eval z (B.denominator l))⁻¹ • ∑ t, eval z (P t) • v t := by
      ext i
      simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,← hw,inv_mul_cancel_left₀ hl]
    rw [h]
    exact S.smul_mem _ (S.sum_mem fun t _ =>
      S.smul_mem _ (Submodule.subset_span (mem_range_self t)))
  refine interpolation_bound v ?_ ?_ ?_
  · intro i j hij
    exact hi (Subtype.ext (Prod.ext ((ha i).trans (ha j).symm) hij))
  · have h1 : (1 : X → ℂ) ∈ O n p 0 :=
      mem_growthSpace.mpr ⟨(holomorphicAlgebra n).one_mem,1,one_pos.le,by simp⟩
    obtain ⟨P,hP⟩ := B.extend_identity h1 (fun _ => 1) continuous_const (fun _ => rfl)
    apply hlin 0 (left_ne_zero_of_mul hz) 1 P
    intro i
    have h := hP (a i)
    rw [ha] at h
    exact h
  · intro t u
    obtain ⟨P,hP⟩ := B.hull_product t u
    apply hlin (B.b+B.b) (right_ne_zero_of_mul hz) (v t * v u) P
    intro i
    have h := hP (a i)
    rw [ha] at h
    exact h

omit [IsManifold Iₙ 1 X] in
theorem finite_fiber {z : E} (hz : eval z B.divisor ≠ 0) :
    (B.projection ⁻¹' {z}).Finite ∧ (B.projection ⁻¹' {z}).ncard ≤ B.k := by
  let S := B.projection ⁻¹' {z}
  have bound {r : ℕ} (a : Fin r → S) (ha : Function.Injective a) : r ≤ B.k :=
    B.algebraic_bound hz (fun i => (a i).val) (fun i => (a i).2)
      (Subtype.val_injective.comp ha)
  exact finite_ncard_of_lists bound

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
