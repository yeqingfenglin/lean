import LiuUniformization.Projection
import LiuUniformization.Retraction
import LiuUniformization.Semisimple

/-!
# Polynomial-growth uniformization of an invariant embedded manifold

Only invariance of the image under a diagonal contraction and its inverse
is used. An immersion minor chosen at the vertex is a global chart.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Set Topology
open scoped Manifold Topology
open KahlerRigidity KahlerRigidity.CheegerColding

namespace LiuUniformization

variable {n N d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "Iₙ" => 𝓘(ℂ, Space n)
local notation "Iᴺ" => 𝓘(ℂ, Space N)

/-- A single degree bound on all the coordinates in the forward direction. -/
def PolynomialChart (n : ℕ) {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
    (p : X) (d : ℕ) : Prop :=
  ∃ e : X ≃ Space n, MDifferentiable 𝓘(ℂ, Space n) 𝓘(ℂ, Space n) e ∧
    MDifferentiable 𝓘(ℂ, Space n) 𝓘(ℂ, Space n) e.symm ∧
    ∀ i, (fun x => e x i) ∈ O n p d

variable {p : X} {F : X → Space N}

theorem PolynomialChart.biholomorphic (h : PolynomialChart n p d) :
    BiholomorphicToSpace n X := by
  obtain ⟨e,he,hi,_⟩ := h
  exact ⟨e,he,hi⟩

theorem holomorphic_family (hf : ∀ j, (fun y => F y j) ∈ O n p d) :
    MDifferentiable Iₙ Iᴺ F := by
  have hc (j) : MDifferentiable Iₙ 𝓘(ℂ, ℂ) (fun y => F y j) := (hf j).1
  intro x
  rw [mdifferentiableAt_iff]
  exact ⟨continuousAt_pi.mpr fun j => (hc j x).continuousAt,
    differentiableWithinAt_pi.mpr fun j => (hc j x).differentiableWithinAt_writtenInExtChartAt⟩

theorem holomorphic_select (σ : Fin n → Fin N) :
    MDifferentiable Iᴺ Iₙ (fun (z : Space N) (i : Fin n) => z (σ i)) :=
  (differentiable_pi.mpr (fun i => differentiable_apply (σ i))).mdifferentiable

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

/-- Holomorphicity can be checked after a holomorphic embedding. -/
theorem holomorphic_lift (hf : MDifferentiable Iₙ Iᴺ F)
    (he : IsEmbedding F) (hi : ∀ x, Function.Injective (mfderiv Iₙ Iᴺ F x))
    {G : X → X} (hg : MDifferentiable Iₙ Iᴺ (F ∘ G)) : MDifferentiable Iₙ Iₙ G := by
  intro x
  obtain ⟨σ,hσ⟩ := exists_regular_projection hf (hi (G x))
  have hP := (holomorphic_select σ).comp hf
  obtain ⟨U,hu,hU,hD⟩ := inverse_branch_of_regular hP hσ
  have hcont : ContinuousAt G x := he.tendsto_nhds_iff.mpr (hg x).continuousAt
  apply (hD.comp x (((holomorphic_select σ).comp hg) x)).congr_of_eventuallyEq
  filter_upwards [hcont.preimage_mem_nhds (U.open_source.mem_nhds hu)] with y hy
  exact (U.left_inv hy).symm.trans (congrArg U.symm (hU hy).symm)

/-- Select a global chart directly among the ambient coordinate functions. -/
theorem chart_of_diagonal_invariance (hf : ∀ j, (fun y => F y j) ∈ O n p d)
    (he : IsClosedEmbedding F) (hi : ∀ x, Function.Injective (mfderiv Iₙ Iᴺ F x))
    {a : Space N} (ha : ∀ i, a i ≠ 0) (hlt : ∀ i, ‖a i‖ < 1)
    (hs : ∀ x, (fun i => a i * F x i) ∈ range F ∧
      (fun i => (a i)⁻¹ * F x i) ∈ range F) :
    PolynomialChart n p d := by
  have hm := holomorphic_family hf
  have aux {b : Space N} (h : ∀ x, (fun i => b i * F x i) ∈ range F)
      (k : ℕ) (x : X) : ∃ y : X, F y = scale b k (F x) := by
    refine scale_mem (S := range F) (a := b) ?_ k (mem_range_self x)
    rintro _ ⟨z,rfl⟩
    exact h z
  choose G hG using aux (b := a) (fun x => (hs x).1)
  choose H hH using aux (b := fun i => (a i)⁻¹) (fun x => (hs x).2)
  have hzero : (0 : Space N) ∈ range F :=
    he.isClosed_range.mem_of_tendsto (scale_limit hlt (F p))
      (Eventually.of_forall fun k => ⟨G k p, hG k p⟩)
  obtain ⟨o,ho⟩ := hzero
  obtain ⟨σ,hσ⟩ := exists_regular_subfamily hm (hi o)
  let P := fun x i => F x (σ i)
  have hp : MDifferentiable Iₙ Iₙ P := (holomorphic_select σ).comp hm
  have hp0 : P o = 0 := by funext i; exact congrFun ho (σ i)
  have hinj (k) : Function.Injective (G k) := by
    intro x y hxy
    apply he.injective
    have h := (hG k x).symm.trans ((congrArg F hxy).trans (hG k y))
    simpa only [scale_cancel ha] using congrArg (scale (fun i => (a i)⁻¹) k) h
  have hhol (k) : MDifferentiable Iₙ Iₙ (H k) := by
    apply holomorphic_lift hm he.isEmbedding hi
    rw [show F ∘ H k = scale (fun i => (a i)⁻¹) k ∘ F from funext (hH k)]
    exact (scale_holomorphic _ k).comp hm
  have hlim (x) : Tendsto (fun k => G k x) atTop (𝓝 o) := by
    rw [he.tendsto_nhds_iff,ho]
    simpa only [Function.comp_def, hG] using scale_limit hlt (F x)
  obtain ⟨e,heP,he'⟩ := global_chart_of_contraction hp hσ hp0
    (b := fun i => a (σ i)) (fun i => ha _) (fun i => hlt _) G H hinj hhol hlim
    (fun k x => funext fun i => congrFun (hG k x) (σ i))
    (fun k x => funext fun i => congrFun (hH k x) (σ i))
  exact ⟨e, by rw [heP]; exact hp, he', fun i => by rw [heP]; exact hf (σ i)⟩

/-- A discrete exponential-polynomial orbit suffices, including Jordan blocks. -/
theorem chart_of_polynomial_orbits (hf : ∀ j, (fun y => F y j) ∈ O n p d)
    (he : IsClosedEmbedding F) (hi : ∀ x, Function.Injective (mfderiv Iₙ Iᴺ F x))
    (halg : AlgebraicSet (range F)) {a : Space N}
    (ha : ∀ i, a i ≠ 0) (hlt : ∀ i, ‖a i‖ < 1)
    (horbit : ∀ z ∈ range F, ∃ q : Fin N → Polynomial ℂ, (∀ i, (q i).eval 0 = z i) ∧
      ∀ k : ℕ, (fun i => a i ^ k * (q i).eval (k:ℂ)) ∈ range F) :
    PolynomialChart n p d :=
  chart_of_diagonal_invariance hf he hi ha hlt
    (fun x => semisimple_invariance halg horbit _ (mem_range_self x))

end LiuUniformization

