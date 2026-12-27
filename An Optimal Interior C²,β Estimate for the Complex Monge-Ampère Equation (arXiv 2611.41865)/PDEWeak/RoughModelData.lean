import PDEWeak.RoughModelScalarBase
import InteriorCMA.OriginalData

/-!
# Density data and the decreasing potential approximation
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

def step (j : ℕ) : ℝ := (1/2 : ℝ)^j / 2

theorem step_bounds (j : ℕ) : 0 < step j ∧ step j ≤ 1/2 :=
  ⟨by unfold step; positivity, div_le_div_of_nonneg_right
    (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)⟩

theorem step_anti : Antitone step := by
  intro i j hij
  exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij)
    (by norm_num)

theorem step_zero : Tendsto step atTop (𝓝 0) := by
  unfold step
  simpa only [zero_div] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
      (by norm_num)).div_const 2

theorem inside (hz : z ∈ ball 0 2) (j : ℕ) :
    0 < radial z + step j ∧ radial z + step j ≤ 5 :=
  ⟨add_pos_of_nonneg_of_pos (radial_nonneg z) (step_bounds j).1,
    by linarith [radial_lt hz,(step_bounds j).2]⟩

theorem q_add_limit (hz : z ∈ ball 0 2) :
    Tendsto (fun j => q (radial z + step j)) atTop (𝓝 (q (radial z))) := by
  have hlim : Tendsto (fun j => radial z + step j) atTop (𝓝 (radial z)) := by
    simpa only [add_zero] using step_zero.const_add (radial z)
  exact (q_cont (radial_nonneg z) (by linarith [radial_lt hz])).tendsto.comp hlim

theorem potential_limit (hz : z ∈ ball 0 2) :
    Tendsto (fun j => smoothPotential (step j) z) atTop (𝓝 (solution z)) := by
  simpa only [smoothPotential, solution, profile, add_zero] using
    (((step_zero.const_add (radial z)).mul (q_add_limit hz)).const_add (‖z‖^2))

theorem potential_anti (hz : z ∈ ball 0 2) :
    Antitone (fun j => smoothPotential (step j) z) := by
  intro i j hij
  have hi := inside hz i
  have hj := inside hz j
  have he := add_le_add_right (step_anti hij) (radial z)
  have hq : q (radial z + step j) ≤ q (radial z + step i) := by
    rw [q,q,if_neg hj.1.ne',if_neg hi.1.ne']
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by linarith [Real.log_le_sub_one_of_pos hi.1])
      (sub_le_sub_left (Real.log_le_log hj.1 he) 8)
  exact add_le_add_right (mul_le_mul he hq (q_pos hj.1 hj.2).le hi.1.le) _

theorem value_le {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : value t ≤ 6 := by
  unfold value
  linarith [ht.2,show t^2 ≤ 1 from pow_le_one₀ ht.1 ht.2,
    show t^3 ≤ 1 from pow_le_one₀ ht.1 ht.2]

theorem density_range (hz : z ∈ ball 0 2) : density z ∈ Icc (1:ℝ) 6 := by
  have h := q_range (radial_nonneg z) (by linarith [radial_lt hz])
  exact ⟨value_ge h.1,value_le h⟩

theorem root_eq (z : Space) : root density z = rootProfile (radial z) := by
  simp [root,rootProfile,density,Real.sqrt_eq_rpow,one_div]

theorem root_range {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 5) : rootProfile r ∈ Icc (1:ℝ) 3 := by
  have h := q_range hr hr'
  have hg : 0 ≤ value (q r) := zero_le_one.trans (value_ge h.1)
  have he : rootProfile r ^ 2 = value (q r) := Real.sq_sqrt hg
  have hp : 0 ≤ rootProfile r := Real.sqrt_nonneg _
  constructor <;> nlinarith [value_ge h.1,value_le h]

theorem density_cont : ContinuousOn density (ball 0 2) := by
  have hv : Continuous value := by unfold value; fun_prop
  have hr : Continuous radial := by unfold radial; fun_prop
  intro z hz
  exact (hv.continuousAt.comp (q_cont (radial_nonneg z)
    (by linarith [radial_lt hz]) |>.comp hr.continuousAt)).continuousWithinAt

theorem density_integrable : IntegrableOn density (ball 0 2) volume := by
  refine Integrable.mono' (integrableOn_const (C := (6:ℝ)) measure_ball_lt_top.ne)
    (density_cont.aestronglyMeasurable measurableSet_ball) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact (Real.norm_of_nonneg (zero_le_one.trans (density_range hz).1)).trans_le
    (density_range hz).2

end PDEWeak.RoughModel
