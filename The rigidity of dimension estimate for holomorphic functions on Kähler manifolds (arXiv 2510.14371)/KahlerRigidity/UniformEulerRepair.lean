import KahlerRigidity.UniformEulerProps

/-!
# Exact repair of the Leibniz equations

The product defect belongs to a finite-dimensional subspace of the
product of all scalar evaluations. A linear section on this range is
automatically continuous in every output evaluation. Thus any pointwise
rate for the defects is preserved by the simultaneous correction.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open PoincareMT Set Metric Filter Real
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.UniformEuler

open CheegerColding Liu Liu.GrowthApproximation UniformDerivation

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}
  {L : Module.End ℂ (X → ℂ)}

/-- A pair of functions whose product remains in the truncation. -/
structure Test (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) where
  f : growthSpace A p d
  g : growthSpace A p d
  mem : f.val * g.val ∈ growthSpace A p d

def equations (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) :
    Module.End ℂ (growthSpace A p d) →ₗ[ℂ] (Test A p d → X → ℂ) where
  toFun T z := (T ⟨_,z.mem⟩).val - (T z.f).val * z.g.val - z.f.val * (T z.g).val
  map_add' T U := by
    funext z
    simp only [LinearMap.add_apply,Submodule.coe_add,Pi.add_apply,add_mul,mul_add]
    abel
  map_smul' c T := by
    funext z
    simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
      RingHom.id_apply,smul_sub,smul_mul_assoc,mul_smul_comm]

def defect (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) :
    filtered A p d →ₗ[ℂ] (Test A p d → X → ℂ) :=
  (equations A p d).comp (act A p d)

theorem defect_apply (T : filtered A p d) (z : Test A p d) (x : X) :
    defect A p d T z x =
      T.val (z.f.val * z.g.val) x - T.val z.f.val x * z.g.val x -
        z.f.val x * T.val z.g.val x := rfl

theorem rule_of_defect {T : filtered A p d} (h : defect A p d T = 0) :
    Rule A p d T.val := by
  intro f hf g hg hfg
  let z : Test A p d := ⟨⟨f,hf⟩,⟨g,hg⟩,hfg⟩
  funext x
  have he := congrFun (congrFun h z) x
  change T.val (f*g) x - T.val f x * g x - f x * T.val g x = 0 at he
  simp only [Pi.add_apply,Pi.mul_apply]
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he)

/-- The defects are small because the original operators satisfy the
product rule exactly and the projected ones agree asymptotically. -/
theorem defect_tendsto {T : ℝ → filtered A p d} {U : ℝ → Module.End ℂ (X → ℂ)}
    {w : ℝ → ℂ} (hu : ∀ᶠ R in atTop, Rule A p d (U R))
    (h : ∀ f ∈ growthSpace A p d, ∀ x, Tendsto
      (fun R => w R * ((T R).val f x - U R f x)) atTop (𝓝 0)) :
    Tendsto (fun R => w R • defect A p d (T R)) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun z => tendsto_pi_nhds.mpr fun x => ?_
  have hh := ((h _ z.mem x).sub ((h _ z.f.property x).mul_const (z.g.val x))).sub
    ((h _ z.g.property x).const_mul (z.f.val x))
  simp only [zero_mul,mul_zero,sub_self] at hh
  apply hh.congr'
  filter_upwards [hu] with R hr
  simp only [Pi.smul_apply,smul_eq_mul,defect_apply,hr _ z.f.property _ z.g.property z.mem,
    Pi.add_apply,Pi.mul_apply]
  ring

/-- Repair a family of operators without degrading the error rate on
any fixed function and point. -/
theorem repair [FiniteDimensional ℂ (growthSpace A p d)]
    {T : ℝ → filtered A p d} {w : ℝ → ℂ}
    (h : Tendsto (fun R => w R • defect A p d (T R)) atTop (𝓝 0)) :
    ∃ B : ℝ → filtered A p d,
      (∀ R, Good A p d ((T R).val - (B R).val)) ∧
      ∀ f : X → ℂ, ∀ x, Tendsto (fun R => w R * (B R).val f x) atTop (𝓝 0) := by
  let F := defect A p d
  let _ : FiniteDimensional ℂ F.range :=
    Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range
      (act A p d) (equations A p d))
  obtain ⟨G,hG⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let B := fun R => G (F.rangeRestrict (T R))
  refine ⟨B,fun R => ⟨(filtered A p d).sub_mem (T R).property (B R).property,?_⟩,?_⟩
  · apply rule_of_defect (T := T R - B R)
    exact (map_sub F (T R) (B R)).trans (sub_eq_zero.mpr (congrArg Subtype.val (DFunLike.congr_fun hG (F.rangeRestrict (T R)))).symm)
  · intro f x
    let H : F.range →ₗ[ℂ] ℂ :=
      { toFun := fun y => (G y).val f x
        map_add' := by intro a b; rw [map_add]; rfl
        map_smul' := by intro a b; rw [map_smul]; rfl }
    have ht : Tendsto (fun R => w R • F.rangeRestrict (T R)) atTop (𝓝 0) :=
      tendsto_subtype_rng.mpr h
    have hh := (H.continuous_of_finiteDimensional.tendsto 0).comp ht
    simp only [Function.comp_def,map_zero,map_smul,smul_eq_mul] at hh
    exact hh

end KahlerRigidity.UniformEuler
