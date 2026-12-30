import KahlerRigidity.FiniteFibersHolomorphic

/-!
# Bounds for growth functions above compact subsets of the base

Each nonzero growth function extends to a rational function on the
affine model, invertible off a polynomial divisor on the base. Thus
its weighted square is bounded away from zero on inverse images of
compact subsets avoiding that divisor.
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

omit [IsManifold Iₙ 1 X] in
/-- Clearing denominators gives a polynomial in the joint coordinates. -/
theorem numerator {l : ℕ} {u : X → ℂ} (hu : u ∈ O n p l) :
    ∃ q : A₂, ∀ x, eval (B.values x) q = eval (B.f x) (B.denominator l) * u x := by
  obtain ⟨P,hP⟩ := B.represents _ _ hu
  refine ⟨∑ i, B.baseLift (P i) * MvPolynomial.X (Sum.inr i),fun x => ?_⟩
  rw [hP]
  simp only [map_sum,map_mul,values,B.eval_baseLift,eval_X,Sum.elim_inr,extra]

theorem affine_unit [ConnectedSpace X] {l : ℕ} {u : X → ℂ}
    (hu : u ∈ O n p l) (hne : ∃ x, u x ≠ 0) :
    ∃ (H : A) (v : B.affine → ℂ), H ≠ 0 ∧
      (∀ z, eval z H ≠ 0 → eval z B.divisor ≠ 0) ∧
      ContinuousOn v {a | eval (B.affineProjection a) H ≠ 0} ∧
      (∀ a, eval (B.affineProjection a) H ≠ 0 → v a ≠ 0) ∧
      ∀ x, eval (B.f x) H ≠ 0 → v ⟨B.graphMap x,B.graphMap_mem_affine x⟩ = u x := by
  obtain ⟨q,hq⟩ := B.numerator hu
  obtain ⟨x,hx⟩ := hne
  have hq' : ∃ x, eval (B.values x) q ≠ 0 := by
    have hc : Continuous u := (show MDifferentiable Iₙ 𝓘(ℂ,ℂ) u from hu.1).continuous
    obtain ⟨y,hy,hne⟩ := (B.denominator_dense l).2.inter_nhds_nonempty
      (hc.continuousAt.eventually_ne hx)
    exact ⟨y,by rw [hq]; exact mul_ne_zero hy hne⟩
  obtain ⟨R,hR,hr⟩ := B.affine_zero_divisor q hq'
  let H := B.divisor * (B.denominator l * R)
  have h (z : E) (hz : eval z H ≠ 0) :
      eval z B.divisor ≠ 0 ∧ eval z (B.denominator l) ≠ 0 ∧ eval z R ≠ 0 := by
    rw [show H = B.divisor * (B.denominator l * R) from rfl,map_mul,map_mul] at hz
    exact ⟨left_ne_zero_of_mul hz,left_ne_zero_of_mul (right_ne_zero_of_mul hz),
      right_ne_zero_of_mul (right_ne_zero_of_mul hz)⟩
  let P (a : B.affine) := Sum.elim a.val.1 a.val.2
  let v (a : B.affine) := eval (P a) q / eval (B.affineProjection a) (B.denominator l)
  have hP : Continuous P := by
    apply continuous_pi
    rintro (i|j)
    · exact (continuous_apply i).comp B.affineProjection_continuous
    · exact (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)
  refine ⟨H,v,mul_ne_zero B.divisor_ne (mul_ne_zero (B.nonzero _) hR),
    fun z hz => (h z hz).1,?_,?_,?_⟩
  · exact ((MvPolynomial.continuous_eval _).comp hP).continuousOn.div
      ((MvPolynomial.continuous_eval _).comp B.affineProjection_continuous).continuousOn
      fun a ha => (h _ ha).2.1
  · exact fun a ha => div_ne_zero (hr a (h _ ha).2.2) (h _ ha).2.1
  · intro y hy
    change eval (B.values y) q / eval (B.f y) (B.denominator l) = u y
    rw [hq,mul_div_cancel_left₀ _ (h _ hy).2.1]

theorem weighted_lower [ConnectedSpace X] {l : ℕ} {u : X → ℂ}
    (hu : u ∈ O n p l) (hne : ∃ x, u x ≠ 0) :
    ∃ H : A, H ≠ 0 ∧ ∀ (K : Set E), IsCompact K → (∀ z ∈ K, eval z H ≠ 0) →
      ∀ w : E → ℝ, Continuous w → (∀ z, 0 < w z) →
        ∃ c : ℝ, 0 < c ∧ ∀ x, B.f x ∈ K → c ≤ ‖u x‖^2 * w (B.f x) := by
  obtain ⟨H,v,hH,h,hc,hv,he⟩ := B.affine_unit hu hne
  refine ⟨H,hH,fun K hk hK w hw hp => ?_⟩
  have hcompact := B.affine_compact hk (fun z hz => h z (hK z hz))
  let r (a : B.affine) := ‖v a‖^2 * w (B.affineProjection a)
  have hr : ContinuousOn r (B.affineProjection ⁻¹' K) :=
    ((hc.mono (fun _ ha => hK _ ha)).norm.pow 2).mul
      (hw.comp B.affineProjection_continuous).continuousOn
  rcases K.eq_empty_or_nonempty with h0|⟨z,hz⟩
  · exact ⟨1,one_pos,fun x hx => (Set.notMem_empty (B.f x) (h0 ▸ hx)).elim⟩
  obtain ⟨a,ha⟩ := B.affine_exists (h _ (hK z hz))
  have hn : (B.affineProjection ⁻¹' K).Nonempty := ⟨a,by rw [mem_preimage,ha]; exact hz⟩
  obtain ⟨b,hb,hmin⟩ := hcompact.exists_isMinOn hn hr
  refine ⟨r b,mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (hv _ (hK _ hb)))) (hp _),fun x hx => ?_⟩
  rw [← he x (hK _ hx)]
  exact hmin (show (⟨B.graphMap x,B.graphMap_mem_affine x⟩ : B.affine) ∈
    B.affineProjection ⁻¹' K from hx)

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
