import CheegerColding.AffineRegular
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Persistence of regularity in smooth families
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace CheegerColding.Parity

open Module
open scoped ContDiff Manifold

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

def TransverseAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] (G : X → V) (x : X) : Prop :=
  G x ≠ 0 ∨ ∃ a : X, x ∈ (chartAt E a).source ∧ Function.Surjective
    (fderiv ℝ (G ∘ (chartAt E a).symm) (chartAt E a x))

theorem stable_surjective [FiniteDimensional ℝ V] {D : E →L[ℝ] V}
    (hd : Function.Surjective D) :
    ∀ᶠ A : E →L[ℝ] V in 𝓝 D, Function.Surjective A := by
  obtain ⟨R,hR⟩ := D.exists_rightInverse_of_surjective (D.range_eq_top_of_surjective hd)
  have h : Continuous (fun A : E →L[ℝ] V => A.comp R) := by fun_prop
  have hu : IsUnit (D.comp R) := by rw [hR]; exact isUnit_one
  filter_upwards [(h.tendsto D).eventually (Units.isOpen.eventually_mem hu)] with A hA
  change IsUnit (A.comp R) at hA
  intro y
  exact ⟨R ((↑hA.unit⁻¹ : V →L[ℝ] V) y), congrArg (fun B : V →L[ℝ] V => B y) hA.mul_val_inv⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem continuous_partial {F : P → E → V} {q : P} {x : E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry F) (q,x)) :
    ContinuousAt (fun z : P × E => fderiv ℝ (F z.1) z.2) (q,x) := by
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 1)
  apply ContDiffAt.fderiv (f := fun z : P × E => F z.1) (g := Prod.snd) _ contDiffAt_snd
    (show (1 : WithTop ℕ∞) + 1 ≤ ∞ by decide)
  exact h.comp ((q,x),x) (show ContDiffAt ℝ ∞
    (fun p : (P × E) × E => (p.1.1,p.2)) _ by fun_prop)

theorem TransverseAt.stable [FiniteDimensional ℝ V] {G : P → X → V} {q : P} {x : X}
    (h : TransverseAt E (G q) x)
    (hc : ContinuousAt (Function.uncurry G) (q,x))
    (hd : ∀ a : X, x ∈ (chartAt E a).source → ContDiffAt ℝ ∞
      (fun z : P × E => G z.1 ((chartAt E a).symm z.2)) (q,chartAt E a x)) :
    ∀ᶠ z : P × X in 𝓝 (q,x), TransverseAt E (G z.1) z.2 := by
  rcases h with h | ⟨a,hx,hr⟩
  · filter_upwards [hc.eventually_ne h] with z hz using Or.inl hz
  let e := chartAt E a
  have ht : ContinuousAt (fun z : P × X => (z.1,e z.2)) (q,x) :=
    continuousAt_fst.prodMk ((e.continuousAt hx).comp continuousAt_snd)
  have ht' := continuous_partial (F := fun u => G u ∘ e.symm) (hd a hx)
  filter_upwards [((ht'.tendsto.comp ht.tendsto).eventually (stable_surjective hr)),
    (continuousAt_snd (p := (q,x))).eventually (e.open_source.eventually_mem hx)]
    with z hz hz' using Or.inr ⟨a,hz',hz⟩

variable [IsManifold 𝓘(ℝ,E) ∞ X]

theorem smooth_in_chart {G : X → V} (hG : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ G)
    {a : X} {z : E} (hz : z ∈ (chartAt E a).target) :
    ContDiffAt ℝ ∞ (G ∘ (chartAt E a).symm) z :=
  ((hG _).comp z (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) hz)).contDiffAt

theorem TransverseAt.near [FiniteDimensional ℝ V] {G : X → V} {x : X}
    (h : TransverseAt E G x) (hG : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ G) :
    ∀ᶠ y in 𝓝 x, TransverseAt E G y := by
  rcases h with h | ⟨a,hx,hr⟩
  · filter_upwards [(hG.continuous.continuousAt).eventually_ne h] with y hy using Or.inl hy
  let e := chartAt E a
  have ht := ((smooth_in_chart hG (e.map_source hx)).fderiv_right
    (m := 1) (by decide)).continuousAt
  filter_upwards [(ht.comp (e.continuousAt hx)).eventually (stable_surjective hr),
    e.open_source.eventually_mem hx] with y hy hy' using Or.inr ⟨a,hy',hy⟩

end CheegerColding.Parity