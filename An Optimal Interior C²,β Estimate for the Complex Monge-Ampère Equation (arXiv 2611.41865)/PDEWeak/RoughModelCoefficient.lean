import PDEWeak.RoughModelData
import PDEWeak.RoughModelRadial
import KEBall.BedfordTaylorDensityLimit

/-!
# Computing determinants before the decreasing limit

In the first complex direction the correction to the identity is
q + q² + r/(r+ε) (q² + 2q³), with q evaluated at r+ε. The fraction
is bounded by one. On the coordinate hyperplane the last term vanishes
identically, so convergence there does not involve division by zero.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
open Filter Metric Set MeasureTheory TopologicalSpace Laplacian
open scoped Topology ContDiff ENNReal ComplexOrder
open PshLines PshLines.FirstPass.MongeAmpere InteriorCMA InteriorCMA.Density
noncomputable section
namespace PDEWeak.RoughModel
variable {r t ε : ℝ} {z : Space}

open KEBall.BedfordTaylor

def coefficient (z : Space) (j : ℕ) : ℝ :=
  let t := q (radial z + step j)
  t + t^2 + radial z / (radial z + step j) * (t^2 + 2*t^3)

theorem coefficient_range (hz : z ∈ ball 0 2) (j : ℕ) :
    coefficient z j ∈ Icc (0:ℝ) 5 := by
  have h := inside hz j
  have hr := radial_nonneg z
  have ht := q_range h.1.le h.2
  have h₂ : radial z / (radial z + step j) ≤ 1 :=
    (div_le_one h.1).mpr (le_add_of_nonneg_right (step_bounds j).1.le)
  have hp := ht.1
  have hpos := h.1
  have hs : 0 ≤ q (radial z + step j)^2 + 2*q (radial z + step j)^3 := by positivity
  unfold coefficient
  dsimp only
  have he := value_le ht
  unfold value at he
  exact ⟨by positivity, by linarith only [mul_le_of_le_one_left hs h₂,he]⟩

theorem coefficient_limit (hz : z ∈ ball 0 2) :
    Tendsto (fun j => 1 + coefficient z j) atTop (𝓝 (density z)) := by
  have ht := q_add_limit hz
  have hu := ht.add (ht.pow 2)
  by_cases h : radial z = 0
  · simpa only [coefficient,density,value,h,q_zero,zero_div,zero_mul,zero_pow,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero] using hu.const_add 1
  have hs : Tendsto (fun j => radial z + step j) atTop (𝓝 (radial z)) := by
    simpa only [add_zero] using step_zero.const_add (radial z)
  have hh := ((tendsto_const_nhds (x := radial z)).div hs h).mul
    ((ht.pow 2).add ((ht.pow 3).const_mul 2))
  unfold density value
  convert (hu.add hh).const_add 1 using 2
  · rfl
  rw [div_self h]
  ring

theorem smooth_potential (hz : z ∈ ball 0 2) (j : ℕ) :
    ContDiffAt ℝ ∞ (smoothPotential (step j)) z := by
  have h := inside hz j
  have hr : ContDiff ℝ ∞ (fun y : Space => radial y + step j) :=
    radial_smooth.add contDiff_const
  exact (contDiff_norm_sq ℝ).contDiffAt.add
    ((profile_smooth h.1 h.2).fun_comp (g := profile) (f := fun y : Space => radial y + step j) z hr.contDiffAt)

theorem potential_hessian (hz : z ∈ ball 0 2) (j : ℕ) :
    complexHessian (smoothPotential (step j)) z =
      1 + Matrix.diagonal (fun i : Fin 2 => if i = 0 then (coefficient z j : ℂ) else 0) := by
  have h := inside hz j
  have hd : ContDiffAt ℝ 2 profile (radial z + step j) :=
    (profile_smooth h.1 h.2).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hr : ContDiff ℝ ∞ (fun y : Space => radial y + step j) :=
    radial_smooth.add contDiff_const
  have hp : ContDiffAt ℝ 2 (fun y : Space => profile (radial y + step j)) z :=
    hd.fun_comp (g := profile) (f := fun y : Space => radial y + step j) z (contDiff_infty.mp hr 2).contDiffAt
  change complexHessian ((fun y : Space => ‖y‖^2) +
    (fun y => profile (radial y + step j))) z = _
  rw [complexHessian_add (contDiff_norm_sq ℝ).contDiffAt hp, complexHessian_norm_sq,
    radial_hessian hd, profile_deriv h.1 h.2, profile_second h.1 h.2]
  have he : ∀ a : ℝ, radial z * (a / (radial z + step j)) =
      radial z / (radial z + step j) * a := fun a => by ring
  simp only [he,coefficient]

theorem potential_det (hz : z ∈ ball 0 2) (j : ℕ) :
    (complexHessian (smoothPotential (step j)) z).det.re = 1 + coefficient z j := by
  rw [potential_hessian hz]
  simp [Matrix.det_fin_two]

theorem potential_psd (hz : z ∈ ball 0 2) (j : ℕ) :
    (complexHessian (smoothPotential (step j)) z).PosSemidef := by
  rw [potential_hessian hz]
  refine Matrix.PosSemidef.one.add (Matrix.PosSemidef.diagonal ?_)
  intro i
  change (0:ℂ) ≤ if i = 0 then (coefficient z j : ℂ) else 0
  split
  · exact Complex.nonneg_iff.mpr ⟨(coefficient_range hz j).1,rfl⟩
  · exact le_rfl

end PDEWeak.RoughModel
