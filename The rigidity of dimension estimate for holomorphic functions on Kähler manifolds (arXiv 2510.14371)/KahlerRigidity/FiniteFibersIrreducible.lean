import KahlerRigidity.FiniteFibersTraceAnalytic
import KahlerRigidity.FiniteFibersTraceRemoval
import KahlerRigidity.FiniteFibersAdherence

/-!
# Connectedness of the finite affine cover away from a divisor

For any locally constant selection of sheets, take the product of
the differences of a linear form from its values on the selected
sheets. Clearing denominators gives a polynomial vanishing on those
sheets and separating any specified unselected point. A partition into
two nonempty locally constant selections contradicts primality.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open TopologicalSpace MvPolynomial
open Set Filter MeasureTheory Metric PoincareMT
open scoped ContDiff Topology Manifold Bundle

namespace KahlerRigidity

namespace CheegerColding.GrowthFieldGenerators

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  {p : X} (B : GrowthFieldGenerators n d p)
local notation "E" => (Fin n → ℂ)


open Equations
open scoped Classical
local notation "Y" => (Fin B.k → ℂ)
local notation "Z" => ((Fin n ⊕ Fin B.k) → ℂ)
local notation "Pₙ" => MvPolynomial (Fin n) ℂ


structure SimpleCover (P : MvPolynomial (Fin n) ℂ) : Prop where
  away : ∀ z, eval z P ≠ 0 → eval z B.divisor ≠ 0
  card : ∀ z, eval z P ≠ 0 → (B.affineProjection ⁻¹' {z}).Finite ∧
    (B.affineProjection ⁻¹' {z}).ncard = B.k
  branches : ∀ a : B.affine, eval (B.affineProjection a) P ≠ 0 →
    ∃ e : OpenPartialHomeomorph B.affine (Fin n → ℂ), a ∈ e.source ∧
      B.affineProjection = e ∧ DifferentiableOn ℂ (fun w => (e.symm w).val.2) e.target

namespace SimpleCover

variable {B} {P : MvPolynomial (Fin n) ℂ} (H : B.SimpleCover P)
include H

theorem product_reg (T : Set B.affine) (L : Y →L[ℂ] ℂ)
    (ht : ∀ a : B.affine, eval (B.affineProjection a) P ≠ 0 →
      ∀ᶠ b in 𝓝 a, b ∈ T ↔ a ∈ T)
    (u : Z) (hu : eval (B.basePart u) P ≠ 0) :
    DifferentiableAt ℂ (B.traceProduct T L) u := by
  have hn := (principal_open P).mem_nhds (show B.basePart u ∈ principal P from hu)
  apply B.local_traceProduct T L u
  · filter_upwards [hn] with z hz
    exact H.card z hz
  · intro a ha
    have hp : eval (B.affineProjection a) P ≠ 0 := by rw [ha]; exact hu
    obtain ⟨e,hx,he,hd⟩ := H.branches a hp
    have h₁ : e a = B.basePart u := he ▸ ha
    have h₂ : e.symm (B.basePart u) = a := by rw [← h₁,e.left_inv hx]
    have h₃ : B.basePart u ∈ e.target := h₁ ▸ e.map_source hx
    have hc := e.symm.continuousAt h₃
    refine ⟨e.symm,h₂,hc,hd.differentiableAt (e.open_target.mem_nhds h₃),?_⟩
    have h : Tendsto e.symm (𝓝 (B.basePart u)) (𝓝 a) := h₂ ▸ hc
    filter_upwards [e.open_target.mem_nhds h₃,h.eventually (ht a hp)] with y hy hy'
    exact ⟨by rw [he,e.right_inv hy],hy'⟩

theorem separate (T : Set B.affine)
    (ht : ∀ a : B.affine, eval (B.affineProjection a) P ≠ 0 →
      ∀ᶠ b in 𝓝 a, b ∈ T ↔ a ∈ T)
    {a : B.affine} (ha : a ∉ T) (hp : eval (B.affineProjection a) P ≠ 0) :
    ∃ Q : MvPolynomial (Fin n ⊕ Fin B.k) ℂ, eval (Sum.elim a.val.1 a.val.2) Q ≠ 0 ∧
      ∀ b : B.affine, (b ∈ T ∨ eval (B.affineProjection b) P = 0) →
        eval (Sum.elim b.val.1 b.val.2) Q = 0 := by
  have hz := H.away _ hp
  rw [divisor,map_mul] at hz
  obtain ⟨L,hL⟩ := B.select_linear_form T ha (H.card _ hp).1 (right_ne_zero_of_mul hz)
  obtain ⟨D,C,hC,hb⟩ := B.traceProduct_bound T L
  have hg : HasGrowth 0 P.totalDegree (fun u : Z => eval (B.basePart u) P) := by
    obtain ⟨M,hM,h⟩ := growth_of_polynomial (le_refl P.totalDegree)
    refine ⟨M,hM,fun u => (h (B.basePart u)).trans ?_⟩
    rw [dist_zero_left,dist_zero_left]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (B.basePart_norm u) _) _) hM
  obtain ⟨Q,hQ⟩ := clear_divisor hC (B.basePoly_differentiable P) hg
    (H.product_reg T L ht) (fun u hu => hb u (H.away _ hu))
  refine ⟨Q,?_,?_⟩
  · rw [hQ]
    exact mul_ne_zero (mul_ne_zero hp hL) hp
  · intro b hm
    rw [hQ]
    change eval (B.affineProjection b) P * _ * eval (B.affineProjection b) P = 0
    by_cases h : eval (B.affineProjection b) P = 0
    · rw [h,mul_zero]
    rw [B.traceProduct_zero T L (hm.resolve_right h) (H.card _ h).1,mul_zero,zero_mul]

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] [ConnectedSpace X]

theorem dichotomy (T : Set B.affine)
    (ht : ∀ a : B.affine, eval (B.affineProjection a) P ≠ 0 →
      ∀ᶠ b in 𝓝 a, b ∈ T ↔ a ∈ T)
    (a b : B.affine) (ha : eval (B.affineProjection a) P ≠ 0)
    (hb : eval (B.affineProjection b) P ≠ 0) : a ∈ T ↔ b ∈ T := by
  suffices h : ∀ a b : B.affine, eval (B.affineProjection a) P ≠ 0 →
      eval (B.affineProjection b) P ≠ 0 → a ∈ T → b ∈ T from ⟨h a b ha hb,h b a hb ha⟩
  intro x y hx hy hxT
  by_contra hyT
  obtain ⟨Q,hQ,hz⟩ := H.separate T ht hyT hy
  obtain ⟨R,hR,hw⟩ := H.separate Tᶜ (fun u hu => (ht u hu).mono fun _ h => not_congr h)
    (show x ∉ Tᶜ from fun hn => hn hxT) hx
  have hQR : Q*R ∈ B.equationsIdeal := by
    rw [B.mem_equationsIdeal]
    intro t
    let v := B.graphLift t
    change eval (Sum.elim v.val.1 v.val.2) (Q*R) = 0
    rw [map_mul]
    by_cases hv : v ∈ T
    · rw [hz v (Or.inl hv),zero_mul]
    · rw [hw v (Or.inl hv),mul_zero]
  rcases B.equationsIdeal_prime.mem_or_mem hQR with h|h
  · exact hQ ((B.mem_affine y.val).mp y.property Q ((B.mem_equationsIdeal Q).mp h))
  · exact hR ((B.mem_affine x.val).mp x.property R ((B.mem_equationsIdeal R).mp h))

end SimpleCover

end CheegerColding.GrowthFieldGenerators

end KahlerRigidity
