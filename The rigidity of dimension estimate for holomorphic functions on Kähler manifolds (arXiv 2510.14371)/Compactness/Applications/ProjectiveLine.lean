import Applications.ProjectiveCompact
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The compact factor of the sharpness example is the projective line

The biholomorphism sends a finite point z to [1 : z] and infinity
to [0 : 1]. We check holomorphicity of both maps using the two charts
used for the metric in Section 1.2.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Projectivization Filter
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.ProjectiveCharts

open CompactFactor.ProjectiveLine

local notation "E" => (Fin 1 → ℂ)
local notation "I₁" => 𝓘(ℂ, Fin 1 → ℂ)
local notation "I₀" => 𝓘(ℂ, ℂ)

def line : OnePoint ℂ → Space 1 :=
  OnePoint.rec (point 1 0) (fun z => point 0 (fun _ => z))

@[simp] theorem line_finite (z : ℂ) : line ↑z = point 0 (fun _ => z) := rfl

@[simp] theorem line_infinity : line OnePoint.infty = point 1 0 := rfl

theorem line_ne_infty (z : ℂ) : line ↑z ≠ line OnePoint.infty := by
  intro h
  have h₀ : (line ↑z).rep 0 ≠ 0 := (point_mem_iff 0 0 _).mpr (by simp)
  rw [h,line_infinity,point_mem_iff] at h₀
  exact h₀ (by change insert (1 : Fin 2) 0 (Fin.succAbove 1 0) = 0; rw [insert_other]; rfl)

theorem line_polar (z : ℂ) : line (polar.symm z) = point 1 (fun _ => z) := by
  rw [polar_symm]
  by_cases hz : z = 0
  · subst z
    rw [reciprocal_zero]
    rfl
  rw [reciprocal_coe hz,line_finite]
  apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨z⁻¹,?_⟩
  funext i
  fin_cases i
  · change z⁻¹ * insert (1 : Fin 2) (fun _ => z) (Fin.succAbove 1 0) =
      insert (0 : Fin 2) (fun _ => z⁻¹) 0
    rw [insert_other,insert_self,inv_mul_cancel₀ hz]
  change z⁻¹ * insert (1 : Fin 2) (fun _ => z) 1 =
    insert (0 : Fin 2) (fun _ => z⁻¹) (Fin.succAbove 0 0)
  rw [insert_self,insert_other,mul_one]

def parameter (i : Fin 2) : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  if i = 0 then affine else polar

theorem parameter_mem (i : Fin 2) : parameter i ∈ atlas ℂ (OnePoint ℂ) := by
  change parameter i = affine ∨ parameter i = polar
  unfold parameter
  split <;> simp

theorem parameter_target (i : Fin 2) (z : ℂ) : z ∈ (parameter i).target := by
  fin_cases i
  · exact mem_univ _
  exact ⟨mem_univ _,mem_univ _⟩

theorem line_parameter (i : Fin 2) (z : ℂ) :
    line ((parameter i).symm z) = point i (fun _ => z) := by
  fin_cases i
  · rfl
  exact line_polar z

theorem line_bijective : Function.Bijective line := by
  constructor
  · intro x y h
    induction x with
    | infty =>
      induction y with
      | infty => rfl
      | coe z => exact (line_ne_infty z h.symm).elim
    | coe z =>
      induction y with
      | infty => exact (line_ne_infty z h).elim
      | coe w =>
        have he := congrArg (coords 0) h
        rw [line_finite,line_finite,coords_point,coords_point] at he
        exact congrArg ((↑) : ℂ → OnePoint ℂ) (congrFun he 0)
  intro p
  obtain ⟨i,hi⟩ := exists_nonzero p
  refine ⟨(parameter i).symm (coords i p 0),?_⟩
  rw [line_parameter,show (fun _ : Fin 1 => coords i p 0) = coords i p by
    funext j; rw [Subsingleton.elim j 0],point_coords i hi]

def lineEquiv : OnePoint ℂ ≃ Space 1 := Equiv.ofBijective line line_bijective

private theorem point_diff (i : Fin 2) : MDifferentiable I₁ I₁ (point i) :=
  fun z => mdifferentiableAt_atlas_symm (I:=I₁) (chart_mem i)
    (show z ∈ (chart i).target from mem_univ _)

private theorem parameter_diff (i : Fin 2) :
    MDifferentiable I₀ I₀ (parameter i).symm :=
  fun z => mdifferentiableAt_atlas_symm (I:=I₀) (parameter_mem i) (parameter_target i z)

theorem line_forward : MDifferentiable I₀ I₁ lineEquiv := by
  intro x
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, x ∈ (parameter i).source := by
    induction x with
    | infty => exact ⟨1,infty_mem_polar⟩
    | coe z => exact ⟨0,mem_affine z⟩
  have hc := mdifferentiableAt_atlas (I:=I₀) (parameter_mem i) hi
  have hd : Differentiable ℂ (fun z : ℂ => fun _ : Fin 1 => z) :=
    differentiable_pi.mpr (fun _ => differentiable_id)
  have h := ((point_diff i).comp hd.mdifferentiable).mdifferentiableAt.comp x hc
  apply h.congr_of_eventuallyEq
  filter_upwards [(parameter i).open_source.mem_nhds hi] with y hy
  change line y = point i (fun _ => (parameter i) y)
  rw [← line_parameter,(parameter i).left_inv hy]

theorem line_backward : MDifferentiable I₁ I₀ lineEquiv.symm := by
  intro x
  obtain ⟨i,hi⟩ := exists_nonzero x
  have hs : x ∈ (chart i).source := hi
  have hc := mdifferentiableAt_atlas (I:=I₁) (chart_mem i) hs
  have hd : Differentiable ℂ (fun z : E => z 0) := differentiable_apply _
  have h := ((parameter_diff i).comp hd.mdifferentiable).mdifferentiableAt.comp x hc
  apply h.congr_of_eventuallyEq
  filter_upwards [(chart i).open_source.mem_nhds hs] with y hy
  apply lineEquiv.injective
  rw [Equiv.apply_symm_apply]
  change y = line ((parameter i).symm (coords i y 0))
  rw [line_parameter,show (fun _ : Fin 1 => coords i y 0) = coords i y by
    funext j; rw [Subsingleton.elim j 0],point_coords i hy]

/-- The model used for the compact factor and the projectivization
of the two-dimensional complex vector space are biholomorphic. -/
theorem projective_line_equivalence :
    ∃ e : OnePoint ℂ ≃ Space 1, MDifferentiable I₀ I₁ e ∧ MDifferentiable I₁ I₀ e.symm :=
  ⟨lineEquiv,line_forward,line_backward⟩

end KahlerRigidity.ProjectiveCharts
