import KahlerRigidity.GlobalPoleData

/-!
# Uniform bounds for compact logarithmic poles
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Filter PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {K : ParallelComplexStructure D}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

local notation "TX" => TangentSpace (𝓡 m)

namespace PoleData

variable {p : X} {U : Set X} (P : K.PoleData p U)

def weight (ε : ℝ) (x : X) : ℝ :=
  Real.log (ε + P.Q x) + Real.log (ε + 1) * P.φ x

theorem log_smooth {ε : ℝ} (hε : 0 < ε) :
    ContMDiff Iᵣ R ∞ (fun y => Real.log (ε + P.Q y)) := by
  intro x
  have h : ContMDiffAt Iᵣ R ∞ (fun y => ε + P.Q y) x :=
    contMDiffAt_const.add (P.smooth x)
  have hl : ContMDiffAt R R ∞ Real.log (ε + P.Q x) :=
    (Real.contDiffAt_log.mpr (add_pos_of_pos_of_nonneg hε (P.nonneg x)).ne').contMDiffAt
  exact hl.comp x h

theorem weight_smooth {ε : ℝ} (hε : 0 < ε) :
    ContMDiff Iᵣ R ∞ (P.weight ε) :=
  (P.log_smooth hε).add (contMDiff_const.mul P.cutoff)

theorem weight_zero (ε : ℝ) {x : X} (hx : x ∉ P.S) : P.weight ε x = 0 := by
  simp [weight,(P.outside x hx).1,(P.outside x hx).2]

theorem weight_near (ε : ℝ) {x : X} (hx : x ∈ ball p P.r) :
    P.weight ε x = Real.log (ε + P.Q x) := by
  simp [weight,(P.near x hx).1]

theorem log_pos_off {x : X} (hx : x ∈ P.S \ ball p P.r) :
    ContMDiffAt Iᵣ R ∞ (Real.log ∘ P.Q) x :=
  (Real.contDiffAt_log.mpr (P.pos x (by
    rintro rfl; exact hx.2 (mem_ball_self P.radius))).ne').comp_contMDiffAt (P.smooth x)

theorem correction {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) 1) :
    0 ≤ Real.log (ε + 1) ∧ Real.log (ε + 1) ≤ 1 := by
  refine ⟨Real.log_nonneg (by linarith [hε.1]),?_⟩
  linarith only [Real.log_le_sub_one_of_pos (show 0 < ε + 1 by linarith [hε.1]),hε.2]

theorem value_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0:ℝ) 1,
      (∀ x, P.weight ε x ≤ C) ∧
      (∀ x ∈ ball p P.r, P.weight ε x ≤ Real.log (ε + C * dist x p ^ 2)) ∧
      (∀ x ∉ ball p P.r, -C ≤ P.weight ε x) ∧
      ∀ x ∈ ball p P.r, Real.log (ε + C⁻¹ * dist x p ^ 2) ≤ P.weight ε x := by
  obtain ⟨M,hM⟩ := P.compact.bddAbove_image P.smooth.continuous.continuousOn
  obtain ⟨m₀,hm⟩ := (P.compact.diff isOpen_ball).bddBelow_image (f:=Real.log ∘ P.Q)
    (fun x hx => (P.log_pos_off hx).continuousAt.continuousWithinAt)
  let C := P.A + |M| + |m₀| + 2
  have hAC : P.A ≤ C := by unfold C; linarith [abs_nonneg M,abs_nonneg m₀]
  have hC := P.scale.trans_le hAC
  refine ⟨C,hC,fun ε hε => ?_⟩
  have hp := hε.1
  obtain ⟨hl,hu⟩ := correction hε
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ P.S
    · have h₁ : P.Q x ≤ M := hM ⟨x,hx,rfl⟩
      have h₂ := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg hp (P.nonneg x))
      have h₃ := mul_nonpos_of_nonneg_of_nonpos hl (P.range x).2
      unfold weight C
      linarith only [P.scale,h₁,h₂,h₃,hε.2,le_abs_self M,abs_nonneg m₀]
    rw [P.weight_zero ε hx]
    exact hC.le
  · intro x hx
    rw [P.weight_near ε hx]
    exact Real.log_le_log (add_pos_of_pos_of_nonneg hp (P.nonneg _))
      (add_le_add_right ((P.near x hx).2.2.trans
        (mul_le_mul_of_nonneg_right hAC (sq_nonneg _))) ε)
  · intro x hx
    by_cases hxs : x ∈ P.S
    · have h₁ : m₀ ≤ Real.log (P.Q x) := hm ⟨x,⟨hxs,hx⟩,rfl⟩
      have hpx := P.pos x (by rintro rfl; exact hx (mem_ball_self P.radius))
      have h₂ := Real.log_le_log hpx (show P.Q x ≤ ε + P.Q x by linarith)
      have h₃ := mul_le_mul_of_nonneg_left (P.range x).1 hl
      unfold weight C
      linarith only [P.scale,h₁,h₂,h₃,hu,abs_nonneg M,neg_le_abs m₀]
    rw [P.weight_zero ε hxs]
    exact neg_nonpos.mpr hC.le
  · intro x hx
    rw [P.weight_near ε hx]
    exact Real.log_le_log (by positivity)
      (add_le_add_right ((mul_le_mul_of_nonneg_right (inv_anti₀ P.scale hAC)
        (sq_nonneg (dist x p))).trans (P.near x hx).2.1) ε)

end PoleData
end KahlerRigidity.Liu.ParallelComplexStructure
