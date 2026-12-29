import CheegerColding.TriangleIntegral
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Removing the three endpoint perturbations

All side lengths and the change in height are measured in the original
metric. A fixed error in the three vertices produces a uniform additive
error in the squared-distance identity on a bounded ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology NNReal

namespace CheegerColding



theorem choose_triangle_scales {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ s ρ : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 < ρ ∧ ρ ≤ R ∧ 6*ρ ≤ s^2 ∧
      triangleCost (8*R)*s + 100*R*ρ ≤ ε := by
  have h₀ : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun s : ℝ => s^2/6) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h₀.pow 2).div_const 6
  have h₂ : Tendsto (fun s : ℝ => triangleCost (8*R)*s + 100*R*(s^2/6)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h₀.const_mul (triangleCost (8*R))).add (h₁.const_mul (100*R))
  obtain ⟨s,hs,h1,h2,h3⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
    ((h₀.eventually (gt_mem_nhds zero_lt_one)).and
      ((h₁.eventually (gt_mem_nhds hR)).and (h₂.eventually (gt_mem_nhds hε))))).exists
  exact ⟨s,s^2/6,hs,h1.le,by positivity,h2.le,by linarith,h3.le⟩

private theorem square_perturb {R ρ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 4*R) (hb' : b ≤ 4*R) (h : |a-b| ≤ 2*ρ) :
    |a^2-b^2| ≤ 16*R*ρ := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg ha hb)]
  have hρ : 0 ≤ 2*ρ := (abs_nonneg _).trans h
  have hw := mul_le_mul h (by linarith only [ha',hb'] : a+b ≤ 8*R) (add_nonneg ha hb) hρ
  linarith only [hw]

private theorem triangle_perturb_algebra {R ρ E a b d p a' b' d' p' : ℝ}
    (hρ : 0 ≤ ρ) (ha : |a^2-a'^2| ≤ 16*R*ρ) (hb : |b^2-b'^2| ≤ 16*R*ρ)
    (hd : |d^2-d'^2| ≤ 16*R*ρ) (hd₁ : |d-d'| ≤ 2*ρ)
    (hd₂ : |d'| ≤ 4*R) (hp : |p| ≤ 2*R) (hp' : |p-p'| ≤ 4*ρ)
    (h : |a'^2-(b'^2+2*d'*p'+d'^2)| ≤ E) :
    |a^2-(b^2+2*d*p+d^2)| ≤ E + 100*R*ρ := by
  have hR := (abs_nonneg _).trans hd₂
  have h₁ : |(d-d')*p| ≤ 2*ρ*(2*R) := by
    rw [abs_mul]; exact mul_le_mul hd₁ hp (abs_nonneg _) (by positivity)
  have h₂ : |d'*(p-p')| ≤ 4*R*(4*ρ) := by
    rw [abs_mul]; exact mul_le_mul hd₂ hp' (abs_nonneg _) hR
  have h₃ : 0 ≤ 4*R*ρ := mul_nonneg hR hρ
  rw [abs_le]
  constructor <;> linarith only [h₃,abs_le.mp h,abs_le.mp ha,abs_le.mp hb,abs_le.mp hd,
    abs_le.mp h₁,abs_le.mp h₂]

variable {X : Type*} [MetricSpace X] {o : X} {R ρ : ℝ} {B u : X → ℝ}

theorem close_height {x x' : X} (hB : LipschitzWith 1 B) (hx : x' ∈ ball x ρ)
    (hu : |u x' - B x'| ≤ ρ) : |u x' - B x| ≤ 2*ρ := by
  have h := hB.dist_le_mul x' x
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at h
  exact (abs_sub_le _ (B x') _).trans (by linarith [mem_ball.mp hx])

theorem close_distance {x y x' y' : X} (hx : x' ∈ ball x ρ) (hy : y' ∈ ball y ρ) :
    |dist x y - dist x' y'| ≤ 2*ρ := by
  have ha := abs_dist_sub_le x x' y
  have hb := abs_dist_sub_le y y' x'
  rw [dist_comm y x',dist_comm y' x'] at hb
  rw [dist_comm x x'] at ha
  rw [dist_comm y y'] at hb
  exact (abs_sub_le _ (dist x' y) _).trans (by linarith [mem_ball.mp hx,mem_ball.mp hy])

theorem triangle_perturb {x y z x' y' z' : X} {E : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hx : x ∈ closedBall o R) (hy : y ∈ closedBall o R) (hz : z ∈ closedBall o R)
    (hx' : x' ∈ ball x ρ) (hy' : y' ∈ ball y ρ) (hz' : z' ∈ ball z ρ)
    (hB : LipschitzWith 1 B)
    (hu : |u x' - B x'| ≤ ρ) (hv : |u y' - B y'| ≤ ρ)
    (h : |dist y' z' ^ 2 - (dist y' x' ^ 2 + 2*dist x' z'*(u x'-u y') + dist x' z' ^ 2)| ≤ E) :
    |dist y z ^ 2 - (dist y x ^ 2 + 2*dist x z*(B x-B y) + dist x z ^ 2)| ≤
      E + 100*R*ρ := by
  have hR := hρ.trans_le hρR
  have h₁ {a b : X} (ha : a ∈ closedBall o R) (hb : b ∈ closedBall o R) :
      dist a b ≤ 2*R := by
    linarith only [dist_triangle a o b,dist_comm o b,mem_closedBall.mp ha,mem_closedBall.mp hb]
  have h₂ {a b a' b' : X} (ha : a ∈ closedBall o R) (hb : b ∈ closedBall o R)
      (ha' : a' ∈ ball a ρ) (hb' : b' ∈ ball b ρ) : dist a' b' ≤ 4*R := by
    linarith only [(abs_le.mp (close_distance ha' hb')).1,h₁ ha hb,hρR]
  have h₃ {a b a' b' : X} (ha : a ∈ closedBall o R) (hb : b ∈ closedBall o R)
      (ha' : a' ∈ ball a ρ) (hb' : b' ∈ ball b ρ) :
      |dist a b^2 - dist a' b'^2| ≤ 16*R*ρ :=
    square_perturb dist_nonneg dist_nonneg (by linarith [h₁ ha hb])
      (h₂ ha hb ha' hb') (close_distance ha' hb')
  refine triangle_perturb_algebra hρ.le (h₃ hy hz hy' hz') (h₃ hy hx hy' hx')
    (h₃ hx hz hx' hz') (close_distance hx' hz') ?_ ?_ ?_ h
  · rw [abs_of_nonneg dist_nonneg]
    exact h₂ hx hz hx' hz'
  · have hh := hB.dist_le_mul x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at hh
    exact hh.trans (h₁ hx hy)
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp (close_height hB hx' hu),abs_le.mp (close_height hB hy' hv)]

end CheegerColding
