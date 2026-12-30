import KahlerRigidity.UniformDynamicsCoordinates

/-!
# Passing separation and rank through an affine span

Subtracting values at the base point avoids a requirement on the
weight assigned to constants.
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

def centered (E : Set (X → ℂ)) (p : X) : Set (X → ℂ) :=
  {fun x => g x - g p | g ∈ E}

variable {p x y : X} {f : X → ℂ}

omit [IsManifold J 1 X] [ChartedSpace (Fin n → ℂ) X] [MetricSpace X] in
theorem value_of_span (h : ∀ g ∈ E, g x = g y)
    (hs : (fun z => f z - f p) ∈ Submodule.span ℂ (centered E p)) :
    f x = f y := by
  suffices ∀ g ∈ Submodule.span ℂ (centered E p), g x = g y from by simpa using this _ hs
  intro g hg
  induction hg using Submodule.span_induction with
  | mem h' he =>
    obtain ⟨g,hg,rfl⟩ := he
    exact congrArg (fun t => t - g p) (h g hg)
  | zero => rfl
  | add _ _ _ _ ha hb => simp only [Pi.add_apply,ha,hb]
  | smul _ _ _ ha => simp only [Pi.smul_apply,ha]

omit [IsManifold J 1 X] in
theorem derivative_of_span {v : TangentSpace J x}
    (hh : ∀ g ∈ E, MDifferentiable J C g)
    (h : ∀ g ∈ E, mvfderiv J g x v = 0)
    (hf : MDifferentiable J C f)
    (hs : (fun z => f z - f p) ∈ Submodule.span ℂ (centered E p)) :
    mvfderiv J f x v = 0 := by
  have aux (g : X → ℂ) (hg : g ∈ Submodule.span ℂ (centered E p)) :
      MDifferentiableAt J C g x ∧ mvfderiv J g x v = 0 := by
    induction hg using Submodule.span_induction with
    | mem h' he =>
      obtain ⟨g,hg,rfl⟩ := he
      refine ⟨(hh g hg x).sub mdifferentiableAt_const,?_⟩
      rw [mvfderiv_fun_sub (hh g hg x) mdifferentiableAt_const,mvfderiv_const,sub_zero,h g hg]
    | zero =>
      refine ⟨mdifferentiableAt_const,?_⟩
      change mvfderiv J (fun _ : X => (0:ℂ)) x v = _
      rw [mvfderiv_const,zero_apply]
    | add a b _ _ ha hb =>
      refine ⟨ha.1.add hb.1,?_⟩
      change mvfderiv J (fun z => a z + b z) x v = _
      rw [mvfderiv_fun_add ha.1 hb.1,add_apply,ha.2,hb.2,add_zero]
    | smul c a _ ha =>
      refine ⟨mdifferentiableAt_const.smul ha.1,?_⟩
      change mvfderiv J (fun z => c • a z) x v = _
      rw [mvfderiv_fun_smul mdifferentiableAt_const ha.1,mvfderiv_const]
      simp only [add_apply,smul_apply,ha.2,smul_zero,ContinuousLinearMap.smulRight_apply,
        zero_apply,zero_smul,add_zero]
  have he := (aux _ hs).2
  rwa [mvfderiv_fun_sub (hf x) mdifferentiableAt_const,mvfderiv_const,sub_zero] at he

end KahlerRigidity.UniformDynamics
