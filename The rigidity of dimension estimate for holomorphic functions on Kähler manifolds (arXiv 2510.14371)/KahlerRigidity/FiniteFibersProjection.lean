import KahlerRigidity.FiniteFibersAffine

/-!
# Finite proper projection of the entire affine model

The constant and multiplication identities hold on the full affine
zero set, including any points outside the ordinary closure. Thus the
same single exceptional polynomial works for the affine projection.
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

open private interpolation_bound from KahlerRigidity.FiniteCoordinatesAlgebra
open private norm_of_squares from KahlerRigidity.FiniteCoordinatesProper
open private proper_restrict from KahlerRigidity.FiniteCoordinates

variable (B : GrowthFieldGenerators n d p)

local notation "T" => (Fin n ⊕ Fin B.k)
local notation "A₂" => MvPolynomial T ℂ

def affineProjection (a : B.affine) : E := a.val.1

omit [IsManifold Iₙ 1 X] in
theorem affineProjection_continuous : Continuous B.affineProjection :=
  continuous_fst.comp continuous_subtype_val

omit [IsManifold Iₙ 1 X] in
private theorem affine_identity {l : ℕ} (P : A₂)
    (hp : (fun x => eval (B.values x) P) ∈ O n p l) :
    ∃ C : Fin B.k → A, ∀ a : B.affine,
      eval (B.affineProjection a) (B.denominator l) * eval (Sum.elim a.val.1 a.val.2) P =
        ∑ i, eval (B.affineProjection a) (C i) * a.val.2 i := by
  let lift := rename (R := ℂ) (Sum.inl : Fin n → T)
  obtain ⟨C,hC⟩ := B.represents l _ hp
  let Q : A₂ := lift (B.denominator l) * P - ∑ i, lift (C i) * MvPolynomial.X (Sum.inr i)
  have he (y : E) (v : Fin B.k → ℂ) (p : A) :
      eval (Sum.elim y v) (lift p) = eval y p := eval_rename _ _ _
  have hz (x) : eval (B.values x) Q = 0 := by
    have h := hC x
    simp only [Q,values,map_sub,map_mul,map_sum,eval_X,he,Sum.elim_inr,sub_eq_zero]
    exact h
  refine ⟨C,fun a => ?_⟩
  have h := (B.mem_affine a.val).mp a.2 Q hz
  simp only [Q,map_sub,map_mul,map_sum,eval_X,he,Sum.elim_inr,sub_eq_zero] at h
  exact h

omit [IsManifold Iₙ 1 X] in
theorem affine_product (t u : Fin B.k) :
    ∃ P : Fin B.k → A, ∀ a : B.affine,
      eval (B.affineProjection a) (B.denominator (B.b+B.b)) * (a.val.2 t * a.val.2 u) =
        ∑ i, eval (B.affineProjection a) (P i) * a.val.2 i := by
  let Q : A₂ := MvPolynomial.X (Sum.inr t) * MvPolynomial.X (Sum.inr u)
  have h : (fun x => eval (B.values x) Q) ∈ O n p (B.b+B.b) := by
    simp only [Q,map_mul,eval_X]
    exact growth_product (B.growth t) (B.growth u)
  simpa only [Q,map_mul,eval_X,Sum.elim_inr] using B.affine_identity Q h

omit [IsManifold Iₙ 1 X] in
theorem affine_bound {z : E} (hz : eval z B.divisor ≠ 0) {r : ℕ}
    (a : Fin r → B.affine) (ha : ∀ i, B.affineProjection (a i) = z) (hi : Function.Injective a) :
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
    obtain ⟨P,hP⟩ := B.affine_identity (l := 0) 1 (by simp only [map_one]; exact h1)
    simp only [map_one] at hP
    apply hlin 0 (left_ne_zero_of_mul hz) 1 P
    intro i
    have h := hP (a i)
    rw [ha] at h
    exact h
  · intro t u
    obtain ⟨P,hP⟩ := B.affine_product t u
    apply hlin (B.b+B.b) (right_ne_zero_of_mul hz) (v t * v u) P
    intro i
    have h := hP (a i)
    rw [ha] at h
    exact h

omit [IsManifold Iₙ 1 X] in
theorem affine_finite_fiber {z : E} (hz : eval z B.divisor ≠ 0) :
    (B.affineProjection ⁻¹' {z}).Finite ∧ (B.affineProjection ⁻¹' {z}).ncard ≤ B.k := by
  let S := B.affineProjection ⁻¹' {z}
  have bound {r : ℕ} (a : Fin r → S) (ha : Function.Injective a) : r ≤ B.k :=
    B.affine_bound hz (fun i => (a i).val) (fun i => (a i).2)
      (Subtype.val_injective.comp ha)
  exact finite_ncard_of_lists bound

omit [IsManifold Iₙ 1 X] in
theorem affine_compact {K : Set E} (hk : IsCompact K)
    (hs : ∀ z ∈ K, eval z B.divisor ≠ 0) :
    IsCompact (B.affineProjection ⁻¹' K) := by
  let Q := B.denominator (B.b+B.b)
  have hQ (z) (hz : z ∈ K) : eval z Q ≠ 0 := by
    have h := hs z hz
    rw [divisor,map_mul] at h
    exact right_ne_zero_of_mul h
  choose P hP using fun t => B.affine_product t t
  let a (z : E) (t i : Fin B.k) := eval z (P t i) / eval z Q
  let L (z : E) := ∑ t, ∑ i, ‖a z t i‖
  have hc : ContinuousOn L K := by
    refine continuousOn_finsetSum _ fun t _ => continuousOn_finsetSum _ fun i _ => ?_
    exact ((MvPolynomial.continuous_eval _).continuousOn.div (MvPolynomial.continuous_eval Q).continuousOn hQ).norm
  obtain ⟨M,hM⟩ := hk.bddAbove_image hc
  have hbound (x : B.affine) (hx : B.affineProjection x ∈ K) : ‖x.val.2‖ ≤ M := by
    have hv (t) : x.val.2 t * x.val.2 t =
        ∑ i, a (B.affineProjection x) t i * x.val.2 i := by
      apply mul_left_cancel₀ (hQ _ hx)
      rw [Finset.mul_sum,hP t x]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold a
      rw [← mul_assoc,mul_div_cancel₀ _ (hQ _ hx)]
    exact (norm_of_squares x.val.2 (a (B.affineProjection x)) hv).trans
      (hM (mem_image_of_mem L hx))
  have he : Topology.IsClosedEmbedding (Subtype.val : B.affine → _) :=
    B.affine_closed.isClosedEmbedding_subtypeVal
  apply (he.isCompact_preimage (hk.prod (isCompact_closedBall (0 : Fin B.k → ℂ) M))).of_isClosed_subset
    (hk.isClosed.preimage B.affineProjection_continuous)
  intro x hx
  exact ⟨hx,by simpa only [Metric.mem_closedBall,dist_zero_right] using hbound x hx⟩

omit [IsManifold Iₙ 1 X] in
theorem affine_proper :
    IsProperMap ({z | eval z B.divisor ≠ 0}.restrictPreimage B.affineProjection) :=
  proper_restrict B.affineProjection_continuous
    (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
    (fun _ hk hs => B.affine_compact hk fun _ h => hs h)

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
