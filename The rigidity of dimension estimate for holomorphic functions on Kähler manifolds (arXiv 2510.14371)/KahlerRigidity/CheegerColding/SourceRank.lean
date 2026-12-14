import KahlerRigidity.CheegerColding.GrowthChart
import KahlerRigidity.CheegerColding.ReducedJet
import KahlerRigidity.CheegerColding.ReducedCoordinate
import KahlerRigidity.CheegerColding.MovingCenter

/-!
# The growth space has maximal differential rank on a dense open set

If a local coordinate were missing from a maximal choice of growth
functions, the whole space could be detected by the jets in a transverse
slice. The dimension threshold rules this out on each nonempty open set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KahlerRigidity.CheegerColding

open Filter Set Metric
open scoped Manifold Topology ContDiff

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {U : Set X} {p : X}

/-- First-order control extends from the preferred chart to a chart
built using local holomorphic changes of coordinates. -/
private theorem chart_control {V : Submodule ℂ (X → ℂ)} {s : Finset (Fin n)}
    (C : GrowthChart V U s)
    (hc : ∀ z : X, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 z,
      dist (chartAt (Fin n → ℂ) z y) (chartAt (Fin n → ℂ) z z) ≤ M * dist z y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 C.p, ‖C.e y - C.e C.p‖ ≤ M * dist C.p y := by
  let c := chartAt (Fin n → ℂ) C.p
  have hp : C.p ∈ c.source := mem_chart_source _ _
  have hd : MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) C.e (c.symm (c C.p)) := by
    rw [c.left_inv hp]
    exact C.direct.self_of_nhds
  have hi : MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) c.symm (c C.p) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) (c.map_source hp)
  have h := (hd.comp (c C.p) hi).differentiableAt.isBigO_sub
  obtain ⟨B,hB,hf⟩ := h.exists_nonneg
  obtain ⟨M,hM,hl⟩ := hc C.p
  refine ⟨B*M,mul_nonneg hB hM,?_⟩
  filter_upwards [hl,c.open_source.mem_nhds hp,
    (c.continuousAt hp).tendsto.eventually hf.bound] with y hy hy' hb
  simp only [Function.comp_apply,c.left_inv hp,c.left_inv hy'] at hb
  rw [mul_assoc]
  rw [dist_eq_norm] at hy
  exact hb.trans (mul_le_mul_of_nonneg_left hy hB)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
private theorem GrowthChart.invertible {V : Submodule ℂ (X → ℂ)} {s : Finset (Fin n)}
    (C : GrowthChart V U s) : (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) C.e C.p).IsInvertible := by
  have h : (C.e.symm ∘ C.e) =ᶠ[𝓝 C.p] id :=
    (C.e.open_source.eventually_mem C.source).mono (fun _ hy => C.e.left_inv hy)
  have h₁ := h.mfderiv_eq (I := 𝓘(ℂ, Fin n → ℂ)) (I' := 𝓘(ℂ, Fin n → ℂ))
  rw [mfderiv_comp _ C.inv.self_of_nhds C.direct.self_of_nhds,mfderiv_id] at h₁
  have h' : (C.e ∘ C.e.symm) =ᶠ[𝓝 (C.e C.p)] id :=
    (C.e.open_target.eventually_mem (C.e.map_source C.source)).mono
      (fun _ hy => C.e.right_inv hy)
  have h₂ := h'.mfderiv_eq (I := 𝓘(ℂ, Fin n → ℂ)) (I' := 𝓘(ℂ, Fin n → ℂ))
  have hdir : MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) C.e (C.e.symm (C.e C.p)) := by
    rw [C.e.left_inv C.source]
    exact C.direct.self_of_nhds
  rw [mfderiv_comp _ hdir C.inv.self_of_nhds,mfderiv_id,C.e.left_inv C.source] at h₂
  refine ⟨{ mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) C.e C.p with
    invFun := mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) C.e.symm (C.e C.p)
    continuous_toFun := (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) C.e C.p).cont
    continuous_invFun := (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) C.e.symm (C.e C.p)).cont
    left_inv := fun v => DFunLike.congr_fun h₁ v
    right_inv := fun v => DFunLike.congr_fun h₂ v }, rfl⟩

/-- Every nonempty open set contains a point with n independent
differentials from the prescribed polynomial-growth space. -/
theorem full_source_rank (h : ∀ y : X, ThreeCircle y (holomorphicAlgebra n))
    (hc : ∀ z : X, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 z,
      dist (chartAt (Fin n → ℂ) z y) (chartAt (Fin n → ℂ) z z) ≤ M * dist z y)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d))
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (x : X) (f : X → Fin n → ℂ), x ∈ U ∧ (∀ j, (fun y => f y j) ∈ O n p d) ∧
      (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) f x).IsInvertible := by
  classical
  let V := O n p d
  let S := Finset.univ.filter (fun s : Finset (Fin n) => Nonempty (GrowthChart V U s))
  have hS : S.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨GrowthChart.initial x hx⟩⟩⟩
  obtain ⟨s,hs,hmax⟩ := S.exists_max_image Finset.card hS
  obtain ⟨C⟩ := (Finset.mem_filter.mp hs).2
  have hall (j : Fin n) : j ∈ s := by
    by_contra hj
    have hn : ¬Nonempty (GrowthChart V U (insert j s)) := by
      intro hh
      have := hmax (insert j s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
    let a := C.e C.p
    obtain ⟨P,I,hPI⟩ := drop_coordinate j a
    let param := fun z => C.e.symm (a + I z)
    let coord := fun y => P (C.e y - a)
    have heq : growthSpace (holomorphicAlgebra n) C.p d = V :=
      growthSpace_center_eq _ _ _ _
    have hle : Module.finrank ℂ (growthSpace (holomorphicAlgebra n) C.p d) ≤ N₃ n d := by
      refine reduced_dimension (n := n) (h C.p) param coord ?_ ?_ ?_
      · obtain ⟨M,hM,hb⟩ := chart_control C hc
        refine ⟨‖P‖ * M, by positivity, ?_⟩
        filter_upwards [hb] with y hy
        rw [mul_assoc]
        exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      · intro f
        have hi : AnalyticAt ℂ (fun z => a + I z) 0 := analyticAt_const.add (I.analyticAt _)
        exact (C.analytic (f := f.val) f.property.1).comp_of_eq hi (by simp [a])
      · intro f
        have hmem : f.val ∈ V := heq.le f.property
        have hv := hPI (f.val ∘ C.e.symm) (C.missing hU hj hn hmem f.property.1)
        filter_upwards [(C.e.continuousAt C.source).tendsto.eventually hv,
          C.e.open_source.mem_nhds C.source] with y hy hy'
        rw [Function.comp_apply,Function.comp_apply,C.e.left_inv hy'] at hy
        exact hy
    rw [heq] at hle
    exact (Nat.not_succ_le_self _) (hsize.trans hle)
  choose f hf hf' using fun i => C.functions i (hall i)
  let F := fun y i => f i y
  have he : C.e =ᶠ[𝓝 C.p] F := (eventually_all.mpr hf').mono fun y hy => funext hy
  refine ⟨C.p,F,C.inside,hf,?_⟩
  rw [← he.mfderiv_eq (I := 𝓘(ℂ, Fin n → ℂ)) (I' := 𝓘(ℂ, Fin n → ℂ))]
  exact C.invertible

end KahlerRigidity.CheegerColding
