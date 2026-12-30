import KahlerRigidity.AtlasInverseOrientation
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Schwarz

/-!
# Holomorphic descent across the critical values

We apply the Schwarz estimate to differences of approximants to control
their complex Fréchet derivatives on a smaller ball. This argument is
valid in several variables and uses no inverse differential.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff

namespace KahlerRigidity.AtlasInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {e : OpenPartialHomeomorph E E} {G : E → ℂ} {ρ : E → ℝ} {m : ℕ}

omit [FiniteDimensional ℝ E] in
private theorem holomorphic_limit {o : E} {r : ℝ} (hr : 0 < r) {H : E → ℂ}
    (ha : ∀ ε > (0:ℝ), ∃ F : E → ℂ, DifferentiableOn ℂ F (ball o r) ∧
      ∀ z ∈ ball o r, dist (F z) (H z) ≤ ε) :
    DifferentiableAt ℂ H o := by
  let δ (n : ℕ) := 1 / ((n:ℝ)+1)
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hF hd using fun n : ℕ => ha (δ n) (by unfold δ; positivity)
  let D (n : ℕ) := fderiv ℂ (F n)
  let U := ball o (r/2)
  have hr' : 0 < r/2 := by linarith
  have hu : U ⊆ ball o r := ball_subset_ball (by linarith)
  have hD (n : ℕ) (x : E) (hx : x ∈ U) : HasFDerivAt (F n) (D n x) x :=
    ((hF n).differentiableAt (isOpen_ball.mem_nhds (hu hx))).hasFDerivAt
  have hc : UniformCauchySeqOn D atTop U := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (ht.eventually (gt_mem_nhds (show 0 < ε * r / 16 by positivity)))
    refine ⟨N, ?_⟩
    intro i hi j hj x hx
    let T := F i - F j
    have hsub : ball x (r/2) ⊆ ball o r := fun y hy =>
      mem_ball.mpr (by linarith [dist_triangle y x o, mem_ball.mp hy, mem_ball.mp hx])
    have hdif : DifferentiableOn ℂ T (ball x (r/2)) := ((hF i).sub (hF j)).mono hsub
    have hb (y : E) (hy : y ∈ ball o r) : ‖T y‖ ≤ δ i + δ j := by
      rw [show T y = F i y - F j y from rfl, ← dist_eq_norm]
      exact (dist_triangle_right _ _ (H y)).trans (add_le_add (hd i y hy) (hd j y hy))
    have hm : MapsTo T (ball x (r/2)) (closedBall (T x) (2 * (δ i + δ j))) := by
      intro y hy
      apply mem_closedBall.mpr
      rw [dist_eq_norm]
      linarith [norm_sub_le (T y) (T x), hb y (hsub hy), hb x (hu hx)]
    rw [dist_eq_norm, ← ((hD i x hx).sub (hD j x hx)).fderiv]
    refine lt_of_le_of_lt (Complex.norm_fderiv_le_div_of_mapsTo_ball hdif hm hr') ?_
    rw [div_lt_iff₀ hr']
    have hi' : δ i < ε * r / 16 := hN i hi
    have hj' : δ j < ε * r / 16 := hN j hj
    linarith [mul_pos hε hr]
  have hg : ∀ x ∈ U, ∃ u, Tendsto (fun n => D n x) atTop (𝓝 u) :=
    fun x hx => cauchySeq_tendsto_of_complete (hc.cauchySeq hx)
  choose! g hg' using hg
  have ht' (x : E) (hx : x ∈ U) : Tendsto (fun n => F n x) atTop (𝓝 (H x)) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    exact lt_of_le_of_lt (hd n x (hu hx)) hn
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball
    (hc.tendstoUniformlyOn_of_tendsto hg') hD ht' (mem_ball_self hr')).differentiableAt

namespace RealPair

/-- The quotient of a smooth real pair by the chart is holomorphic
on the whole chart target, including its critical values. -/
theorem differentiableAt (b : Module.Basis (Fin (m+1)) ℝ E)
    (h : RealPair e G) {z : E} (hz : z ∈ e.target) :
    DifferentiableAt ℂ (G ∘ e.symm) z := by
  let := FiniteDimensional.proper ℝ E
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hz)
  have a : Window e z (2 * (R/12)) :=
    ⟨by positivity,fun y hy => hsub (mem_ball.mpr (by linarith [mem_closedBall.mp hy]))⟩
  exact holomorphic_limit (show 0 < R/12 by positivity) (fun _ hε => h.approximate b a hε)

end RealPair
end KahlerRigidity.AtlasInverse
