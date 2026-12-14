import KahlerRigidity.LiuApplications
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Analytic.Constructions

/-!
# Coordinates chosen from a finite growth space

Use as many prescribed holomorphic functions as possible among the
coordinates in a given open set. In a missing coordinate direction
every function in the space then has zero derivative on a neighborhood.
The argument only uses a single-coordinate inverse function theorem.
-/

noncomputable section
set_option autoImplicit false
namespace KahlerRigidity.CheegerColding

open Filter Set Metric
open scoped Manifold Topology ContDiff

variable {n : ℕ}
local notation "E" => (Fin n → ℂ)

private theorem replace_local {h : E → ℂ} {z : E} (j : Fin n) (hh : AnalyticAt ℂ h z)
    (hne : fderiv ℂ h z (Pi.single j 1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
      z ∈ e.source ∧ AnalyticAt ℂ e z ∧ AnalyticAt ℂ e.symm (e z) ∧
      (∀ w, e w j = h w) ∧ ∀ i, i ≠ j → ∀ w, e w i = w i := by
  let G := fun w : Fin n → ℂ => fun i => if i = j then h w else w i
  let L := ContinuousLinearMap.pi (fun i : Fin n =>
    if i = j then fderiv ℂ h z else (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ))
  have hG : AnalyticAt ℂ G z := by
    apply AnalyticAt.pi (f := fun i w => if i = j then h w else w i)
    intro i
    by_cases hi : i = j
    · simpa only [if_pos hi] using hh
    · simp only [if_neg hi]
      exact (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt _
  have hL : HasFDerivAt G L z := by
    refine hasFDerivAt_pi (φ := fun i w => if i = j then h w else w i) |>.mpr ?_
    intro i
    by_cases hi : i = j
    · simp only [if_pos hi]; exact hh.differentiableAt.hasFDerivAt
    · simp only [if_neg hi]; exact hasFDerivAt_apply i z
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw' : w = w j • (Pi.single j (1:ℂ) : Fin n → ℂ) := by
      funext i
      by_cases hi : i = j
      · subst i; simp
      have ht := congrFun hw i
      simpa [L,hi,Pi.single_eq_of_ne] using ht
    have hj : fderiv ℂ h z w = 0 := by simpa [L] using congrFun hw j
    rw [hw',map_smul,smul_eq_mul] at hj
    rw [hw', (mul_eq_zero.mp hj).resolve_right hne,zero_smul]
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  have hu : HasStrictFDerivAt G e.toContinuousLinearMap z := by
    have hx := hG.hasStrictFDerivAt
    rw [hL.fderiv] at hx
    exact hx
  let T := hu.toOpenPartialHomeomorph G
  have ht : z ∈ T.source := hu.mem_toOpenPartialHomeomorph_source
  refine ⟨T,ht,hG,T.analyticAt_symm (i := e) (T.map_source ht) ?_ ?_,?_,?_⟩
  · rw [T.left_inv ht]; exact hG
  · rw [T.left_inv ht]; exact hL.fderiv
  · intro w; change G w j = _; simp [G]
  · intro i hi w; change G w i = _; simp [G,hi]

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {V : Submodule ℂ (X → ℂ)} {U : Set X}

/-- A holomorphic coordinate system as a germ at an interior point. -/
structure GrowthChart (V : Submodule ℂ (X → ℂ)) (U : Set X) (s : Finset (Fin n)) where
  p : X
  inside : p ∈ U
  e : OpenPartialHomeomorph X (Fin n → ℂ)
  source : p ∈ e.source
  direct : ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e y
  inv : ∀ᶠ z in 𝓝 (e p), MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e.symm z
  functions : ∀ i ∈ s, ∃ f ∈ V, ∀ᶠ y in 𝓝 p, e y i = f y

namespace GrowthChart
variable {s : Finset (Fin n)}

def initial (p : X) (hp : p ∈ U) : GrowthChart V U (∅ : Finset (Fin n)) where
  p := p
  inside := hp
  e := chartAt (Fin n → ℂ) p
  source := mem_chart_source _ _
  direct := by
    filter_upwards [(chartAt (Fin n → ℂ) p).open_source.mem_nhds (mem_chart_source _ _)] with y hy
    exact mdifferentiableAt_atlas (chart_mem_atlas _ _) hy
  inv := by
    let c := chartAt (Fin n → ℂ) p
    filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source _ _))] with z hz
    exact mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hz
  functions := by simp

variable (C : GrowthChart V U s)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem analytic {f : X → ℂ} (hf : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f) :
    AnalyticAt ℂ (f ∘ C.e.symm) (C.e C.p) := by
  obtain ⟨W,hW,hopen,hz⟩ := _root_.mem_nhds_iff.mp C.inv
  exact Liu.analytic_of_differentiableOn hopen
    (fun y hy => ((hf _).comp y (hW hy)).differentiableAt.differentiableWithinAt) _ hz

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem missing (hU : IsOpen U) {j : Fin n} (hj : j ∉ s)
    (hmax : ¬Nonempty (GrowthChart V U (insert j s)))
    {f : X → ℂ} (hf : f ∈ V) (hhol : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f) :
    ∀ᶠ z in 𝓝 (C.e C.p), DifferentiableAt ℂ (f ∘ C.e.symm) z ∧
      fderiv ℂ (f ∘ C.e.symm) z (Pi.single j 1) = 0 := by
  choose g hg hval using fun i : s => C.functions i i.property
  have hi := C.e.tendsto_symm C.source
  filter_upwards [(C.analytic hhol).eventually_analyticAt,
    C.e.open_target.mem_nhds (C.e.map_source C.source),
    hi.eventually (hU.eventually_mem C.inside),
    hi.eventually (eventually_eventually_nhds.mpr C.direct),
    eventually_eventually_nhds.mpr C.inv,
    hi.eventually (eventually_all.mpr (fun i => eventually_eventually_nhds.mpr (hval i)))]
    with z hz htz hin hdir hinv hgs
  refine ⟨hz.differentiableAt,?_⟩
  by_contra hn
  obtain ⟨T,hT,h₁,h₂,hj',hother⟩ := replace_local j hz hn
  let y := C.e.symm z
  have hy : y ∈ C.e.source := C.e.map_target htz
  have he : C.e y = z := C.e.right_inv htz
  apply hmax
  refine ⟨⟨y,hin,C.e.trans T,⟨hy,by change C.e y ∈ T.source; rwa [he]⟩,?_,?_,?_⟩⟩
  · have ht : Tendsto C.e (𝓝 y) (𝓝 z) := by rw [← he]; exact C.e.continuousAt hy
    filter_upwards [hdir,ht.eventually h₁.eventually_analyticAt] with w hw hv
    exact (mdifferentiableAt_iff_differentiableAt.mpr hv.differentiableAt).comp _ hw
  · change ∀ᶠ w in 𝓝 (T (C.e y)), MDifferentiableAt
      𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (C.e.symm ∘ T.symm) w
    rw [he]
    filter_upwards [h₂.eventually_analyticAt,(T.tendsto_symm hT).eventually hinv] with w hw hww
    exact hww.comp _ (mdifferentiableAt_iff_differentiableAt.mpr hw.differentiableAt)
  · intro i hi'
    rcases Finset.mem_insert.mp hi' with rfl|his
    · refine ⟨f,hf,?_⟩
      filter_upwards [C.e.open_source.mem_nhds hy] with w hw
      change T (C.e w) i = f w
      rw [hj',Function.comp_apply,C.e.left_inv hw]
    · refine ⟨g ⟨i,his⟩,hg _,?_⟩
      filter_upwards [hgs ⟨i,his⟩] with w hw
      exact (hother i (by rintro rfl; contradiction) (C.e w)).trans hw

end GrowthChart
end KahlerRigidity.CheegerColding
