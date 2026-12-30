import KahlerRigidity.CheegerColding.ProperCoordinates

/-!
# Choosing local charts from a family of holomorphic functions

When the duals of the coordinate evaluations detect every tangent
vector, a maximal independent subfamily of the differentials selects
a regular tuple at each prescribed point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter
open scoped Topology ContDiff Manifold

namespace KahlerRigidity.UniformDynamics

open CheegerColding CheegerColding.HolomorphicImage

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {E : Set (X → ℂ)} {w : (X → ℂ) → ℝ}

local notation "A" => (Fin n → ℂ)
local notation "J" => 𝓘(ℂ, Fin n → ℂ)
local notation "C" => 𝓘(ℂ,ℂ)

theorem dual_selection {ι : Type*} (L : ι → A →ₗ[ℂ] ℂ)
    (h : ∀ v : A, (∀ i, L i v = 0) → v = 0) :
    ∃ i : Fin n → ι, ∀ v : A, (∀ j, L (i j) v = 0) → v = 0 := by
  classical
  obtain ⟨κ,i,_,hs,hi⟩ := exists_linearIndependent' ℂ L
  let _ := hi.finite
  let _ := Fintype.ofFinite κ
  have hu : Fintype.card κ ≤ n := by
    simpa only [Module.finrank_linearMap_self,Module.finrank_pi,Fintype.card_fin]
      using hi.fintype_card_le_finrank
  have hz (v : A) (hv : ∀ j, L (i j) v = 0) : v = 0 := by
    apply h
    intro j
    have hmem : L j ∈ Submodule.span ℂ (range (L ∘ i)) := by
      rw [hs]
      exact Submodule.subset_span (mem_range_self j)
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v:=L ∘ i)).mp hmem
    rw [←hc]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,Function.comp_apply,hv,smul_zero,
      Finset.sum_const_zero]
  let G : A →ₗ[ℂ] (κ → ℂ) := LinearMap.pi (L ∘ i)
  have hG : Function.Injective G := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr (fun v h' => hz v (fun j => congrFun h' j)))
  have hl : n ≤ Fintype.card κ := by
    simpa only [Module.finrank_pi,Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective hG
  let e : Fin n ≃ κ := Fintype.equivOfCardEq (by rw [Fintype.card_fin,le_antisymm hu hl])
  refine ⟨i ∘ e,fun v hv => hz v (fun j => ?_)⟩
  obtain ⟨k,rfl⟩ := e.surjective j
  exact hv k

def tuple (F : Fin n → E) (x : X) : A := fun i => (F i).val x

theorem tuple_hol (h : ∀ f ∈ E, MDifferentiable J C f) (F : Fin n → E) :
    MDifferentiable J J (tuple F) := by
  intro q
  let e := chartAt A q
  have he : q ∈ e.source := mem_chart_source _ _
  have hm := mdifferentiableAt_atlas_symm (I:=J) (e:=e) (chart_mem_atlas _ _) (e.map_source he)
  apply (mdifferentiableAt_iff_source_of_mem_source he).mpr
  apply MDifferentiableAt.mdifferentiableWithinAt
  suffices DifferentiableAt ℂ (tuple F ∘ e.symm) (e q) from this.mdifferentiableAt
  exact differentiableAt_pi.mpr fun i => ((h _ (F i).property _).comp _ hm).differentiableAt

omit [IsManifold J 1 X] in
theorem component {F : X → A} (hf : MDifferentiable J J F) (q : X)
    (v : TangentSpace J q) (i : Fin n) :
    mvfderiv J (fun x => F x i) q v = mfderiv J J F q v i := by
  let P : A →L[ℂ] ℂ := ContinuousLinearMap.proj i
  change mvfderiv J (P ∘ F) q v = _
  have hP : MDifferentiableAt J C P (F q) := P.differentiableAt.mdifferentiableAt
  rw [mvfderiv_comp _ hP (hf q)]
  simp only [ContinuousLinearMap.comp_apply,mvfderiv,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  rfl

structure Coordinates (n : ℕ) {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] (E : Set (X → ℂ)) : Prop where
  hol : ∀ f ∈ E, MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f
  separates : ∀ x y, (∀ f ∈ E, f x = f y) → x = y
  regular : ∀ x, ∃ F : Fin n → E, x ∈ HolomorphicImage.regular (tuple F)

theorem choose_regular (h : ∀ f ∈ E, MDifferentiable J C f) (q : X)
    (hs : ∀ v : TangentSpace J q, (∀ f ∈ E, mvfderiv J f q v = 0) → v = 0) :
    ∃ F : Fin n → E, q ∈ regular (tuple F) := by
  let L : E → A →ₗ[ℂ] ℂ := fun f => (mvfderiv J f.val q).toLinearMap
  obtain ⟨i,hi⟩ := dual_selection L (fun v hv => hs v fun f hf => hv ⟨f,hf⟩)
  let G := tuple i
  have hG := tuple_hol h i
  let B : A →L[ℂ] A := mfderiv J J G q
  have hB : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply hi
    intro j
    exact (component hG q v j).trans (congrFun hv j)
  have hB' : Function.Surjective B := LinearMap.injective_iff_surjective.mp hB
  exact ⟨i,ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hB)
    (LinearMap.range_eq_top.mpr hB'),rfl⟩

end KahlerRigidity.UniformDynamics
