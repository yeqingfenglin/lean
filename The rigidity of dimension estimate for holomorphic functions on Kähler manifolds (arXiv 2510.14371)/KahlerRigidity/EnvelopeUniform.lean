import KahlerRigidity.EnvelopeBasic
import KahlerRigidity.ContactUnitVectors
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform positive lower bounds for the complex Hessian

The fiber directions may vary along a convergent sequence of basepoints.
Apply compactness of the unit vectors directly to the bilinear pairing
of the covariant derivative of the gradient with the metric and its
rotation by the parallel complex structure.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Filter PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)


local notation "TX" => TangentSpace Iᵣ

def tracePair (f : X → ℝ) (x : X) : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
  let A := D.connection (D.gradient f) x
  LinearMap.mk₂ ℝ (fun a b => g.inner x (A a) b + g.inner x (A (K.J x a)) (K.J x b))
    (fun a b c => by simp only [map_add,add_apply]; ring)
    (fun t a b => by simp only [map_smul,smul_apply,smul_eq_mul]; ring)
    (fun a b c => by simp only [map_add]; ring)
    (fun t a b => by simp only [map_smul,smul_eq_mul]; ring)

theorem tracePair_self {f : X → ℝ} {x : X} (hf : ContMDiffAt Iᵣ R ∞ f x) (v : TX x) :
    K.tracePair f x v v = K.planeTrace f x v := by
  rw [planeTrace,D.hessian_eq_inner_connection_gradient hf,
    D.hessian_eq_inner_connection_gradient hf]
  rfl

theorem tracePair_reg {f : X → ℝ} {x : X} (hf : ContMDiffAt Iᵣ R ∞ f x) :
    PairRegular (K.tracePair f) x := by
  intro V W hV hW
  exact ((D.contMDiffAt_inner_covariantDerivativeOnFields (X := V) (Y := D.gradient f)
    (Z := W) hV.self_of_nhds (D.contMDiffAt_gradient hf) hW.self_of_nhds).continuousAt).add
    ((D.contMDiffAt_inner_covariantDerivativeOnFields (X := K.rotate V) (Y := D.gradient f)
      (Z := K.rotate W) (K.rotate_reg hV).self_of_nhds (D.contMDiffAt_gradient hf)
      (K.rotate_reg hW).self_of_nhds).continuousAt)

theorem compact_trace_lower {S : Set X} (hS : IsCompact S) {f : X → ℝ}
    (hs : ∀ x ∈ S, ContMDiffAt Iᵣ R ∞ f x)
    (ht : ∀ x ∈ S, ∀ v, v ≠ 0 → 0 < K.planeTrace f x v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, ∀ v, ε * g.inner x v v ≤ K.planeTrace f x v := by
  have hunit : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, ∀ v, g.inner x v v = 1 → ε ≤ K.planeTrace f x v := by
    by_contra! hn
    choose y hy w hw he using fun j : ℕ => hn (1 / ((j:ℝ)+1)) (by positivity)
    obtain ⟨x,hx,φ,hφ,hx₀⟩ := hS.tendsto_subseq hy
    obtain ⟨v,ψ,hv,hψ,hlim⟩ := unit_vector_subseq g hx₀ (fun i => w (φ i)) (fun i => hw (φ i))
    have h₁ := hlim _ (K.tracePair_reg (hs x hx))
    have h₂ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (hφ.comp hψ).tendsto_atTop
    have hle := le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun i => by
      change K.tracePair f (y (φ (ψ i))) (w (φ (ψ i))) (w (φ (ψ i))) ≤ _
      rw [K.tracePair_self (hs _ (hy _))]
      exact (he _).le)
    rw [K.tracePair_self (hs x hx)] at hle
    exact (ht x hx v (by rintro rfl; simp at hv)).not_ge hle
  obtain ⟨ε,hε,h⟩ := hunit
  refine ⟨ε,hε,fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv,planeTrace,D.hessian_eq_inner_connection_gradient (hs x hx)]
  have hp := g.pos x v hv
  let c := (Real.sqrt (g.inner x v v))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hn : c ^ 2 * g.inner x v v = 1 := by
    unfold c
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have hw : g.inner x (c • v) (c • v) = 1 := by
    simp only [map_smul,smul_apply,smul_eq_mul]
    linarith only [hn]
  have hh := h _ hx _ hw
  rw [K.planeTrace_smul (hs _ hx)] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  rw [mul_left_comm,hn,mul_one]
  exact hh

end KahlerRigidity.Liu.ParallelComplexStructure
