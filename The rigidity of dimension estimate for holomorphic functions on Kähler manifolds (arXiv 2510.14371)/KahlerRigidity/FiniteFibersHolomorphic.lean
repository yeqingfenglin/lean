import KahlerRigidity.FiniteFibersBranched

/-!
# Holomorphic sheets on the affine model

A continuous choice of a simple root of a polynomial is holomorphic.
This follows directly from the divided difference formula, since the
numerator vanishes at the point of differentiation. Thus the affine
model admits holomorphic local sections on a principal open set.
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

open Asymptotics

private theorem differentiable_mul_zero {z : E} {f g : E → ℂ}
    (hf : ContinuousAt f z) (hg : DifferentiableAt ℂ g z) (h0 : g z = 0) :
    DifferentiableAt ℂ (fun w => f w * g w) z := by
  have hl : (fun w => f w - f z) =o[𝓝 z] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (by simpa using hf.tendsto.sub_const (f z))
  let u (w : E) := (f w - f z)*(g w - g z)
  have hu : HasFDerivAt u (0 : E →L[ℂ] ℂ) z := by
    rw [hasFDerivAt_iff_isLittleO]
    simpa only [u,sub_self,zero_mul,zero_apply,sub_zero,
      one_mul,isLittleO_norm_right] using hl.mul_isBigO hg.isBigO_sub.norm_right
  have hd := ((differentiableAt_const (c := f z)).mul hg).add hu.differentiableAt
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp only [u,Pi.add_apply,Pi.mul_apply,h0]
  ring

private theorem continuous_diffQuot_at {z : E} {f : E → ℂ}
    (P : Fin (k+1) → A) (hc : ContinuousAt f z) :
    ContinuousAt (fun w => diffQuot P w (f w) (f z)) z := by
  unfold ContinuousAt diffQuot
  refine tendsto_finsetSum _ fun i _ => ?_
  refine ((MvPolynomial.continuous_eval (P i)).continuousAt (x := z)).tendsto.mul ?_
  refine tendsto_finsetSum _ fun j _ => ?_
  exact (hc.tendsto.pow _).mul tendsto_const_nhds

private theorem differentiable_relation_at {z : E} (P : Fin (k+1) → A) (s : ℂ) :
    DifferentiableAt ℂ (fun w => -relation P w s) z := by
  unfold relation
  refine DifferentiableAt.neg (DifferentiableAt.fun_sum fun i _ => ?_)
  exact ((AnalyticOnNhd.eval_mvPolynomial (P i)) z (mem_univ z)).differentiableAt.mul_const _

theorem differentiable_simple_root {z : E} {f : E → ℂ}
    (P : Fin (k+1) → A) (hc : ContinuousAt f z)
    (he : ∀ᶠ w in 𝓝 z, relation P w (f w) = 0)
    (hs : diffQuot P z (f z) (f z) ≠ 0) :
    DifferentiableAt ℂ f z := by
  let D (w : E) := diffQuot P w (f w) (f z)
  let g (w : E) := -relation P w (f z)
  have hd : ContinuousAt D z := continuous_diffQuot_at P hc
  have hg : DifferentiableAt ℂ g z := differentiable_relation_at P (f z)
  have hzero : g z = 0 := by unfold g; rw [he.self_of_nhds,neg_zero]
  have hs' : D z ≠ 0 := hs
  have hmul := differentiable_mul_zero (hd.inv₀ hs') hg hzero
  apply (hmul.add_const (f z)).congr_of_eventuallyEq
  filter_upwards [he,hd.eventually_ne hs'] with w hw hn
  have h : D w * (f w - f z) = g w := by
    unfold D g
    rw [diffQuot_mul,hw,zero_sub]
  change f w = (D w)⁻¹ * g w + f z
  rw [← h,inv_mul_cancel_left₀ hn,sub_add_cancel]

variable (B : GrowthFieldGenerators n d p)

local notation "T" => (Fin n ⊕ Fin B.k)
local notation "A₂" => MvPolynomial T ℂ

namespace Equations

variable {B} (M : Equations B)

omit [IsManifold Iₙ 1 X] in
theorem differentiable_section {z : E} (hs : M.SimpleFiber z)
    {s : E → B.affine} (hc : ContinuousAt s z)
    (he : ∀ᶠ w in 𝓝 z, B.affineProjection (s w) = w) :
    DifferentiableAt ℂ (fun w => (s w).val.2) z := by
  rw [differentiableAt_pi]
  intro i
  refine differentiable_simple_root (M.coeff i) ?_ ?_ (hs (s z) he.self_of_nhds i)
  · exact ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).continuousAt.comp hc
  · filter_upwards [he] with w hw
    have h : relation (M.coeff i) (B.affineProjection (s w)) ((s w).val.2 i) = 0 :=
      M.affine_subset (s w).2 i
    rwa [hw] at h

open private proper_restrict from KahlerRigidity.FiniteCoordinates

omit [IsManifold Iₙ 1 X] in
theorem local_holomorphic_branch {H : A}
    (hc : IsCoveringMapOn B.affineProjection {z | eval z H ≠ 0})
    (hs : ∀ z, eval z H ≠ 0 → M.SimpleFiber z)
    (a : B.affine) (ha : eval (B.affineProjection a) H ≠ 0) :
    ∃ e : OpenPartialHomeomorph B.affine E, a ∈ e.source ∧
      B.affineProjection = e ∧ e.target ⊆ {z | eval z H ≠ 0} ∧
      DifferentiableOn ℂ (fun w => (e.symm w).val.2) e.target := by
  let V := {z | eval z H ≠ 0}
  have ho : IsOpen V := isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨e,he,hp⟩ := hc.isLocalHomeomorphOn a ha
  let r := (e.symm.restrOpen V ho).symm
  have hp' : B.affineProjection = r := hp
  have ht : r.target ⊆ V := inter_subset_right
  refine ⟨r,⟨he,by change e a ∈ V; rw [← hp]; exact ha⟩,hp',ht,?_⟩
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  apply M.differentiable_section (hs _ (ht hw)) (r.symm.continuousAt hw)
  filter_upwards [r.open_target.mem_nhds hw] with z hz
  rw [hp',r.right_inv hz]

/-- A single choice of auxiliary equations and one open set give
proper finite projection, exact degree, and holomorphic local branches. -/
theorem holomorphic_covering [ConnectedSpace X] :
    ∃ H : A, H ≠ 0 ∧
      IsProperMap ({z | eval z H ≠ 0}.restrictPreimage B.affineProjection) ∧
      IsCoveringMapOn B.affineProjection {z | eval z H ≠ 0} ∧
      (∀ z, eval z H ≠ 0 → eval z M.Q ≠ 0 ∧ (B.affineProjection ⁻¹' {z}).Finite ∧
        (B.affineProjection ⁻¹' {z}).ncard = B.k) ∧
      ∀ a : B.affine, eval (B.affineProjection a) H ≠ 0 →
        ∃ e : OpenPartialHomeomorph B.affine E, a ∈ e.source ∧
          B.affineProjection = e ∧ e.target ⊆ {z | eval z H ≠ 0} ∧
          DifferentiableOn ℂ (fun w => (e.symm w).val.2) e.target := by
  obtain ⟨H,hH,h⟩ := M.simple_fiber_divisor
  have ho : IsOpen {z | eval z H ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hp : IsProperMap ({z | eval z H ≠ 0}.restrictPreimage B.affineProjection) :=
    proper_restrict B.affineProjection_continuous ho
      (fun _ hk hs => B.affine_compact hk fun _ hz => (h _ (hs hz)).1)
  have hc (z) (hz : eval z H ≠ 0) : (B.affineProjection ⁻¹' {z}).Finite ∧
      (B.affineProjection ⁻¹' {z}).ncard = B.k :=
    ⟨(B.affine_finite_fiber (h z hz).1).1,M.card_fiber (h z hz).1 (h z hz).2.2⟩
  have hb := covering_on_of_constant_card B.affineProjection_continuous ho hp
    (fun a ha => M.locally_injective a (h _ ha).2.2) hc
  exact ⟨H,hH,hp,hb,fun z hz => ⟨(h z hz).2.1,hc z hz⟩,
    M.local_holomorphic_branch hb (fun z hz => (h z hz).2.2)⟩

end Equations

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
