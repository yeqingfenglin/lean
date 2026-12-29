import CheegerColding.CapGluing
import CheegerColding.SimpleMap
import CheegerColding.DegreeObstruction

/-!
# A simple harmonic center rules out a capped return map
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

open scoped Manifold ContDiff
open scoped NNReal

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (m+1))
local notation "V" => EuclideanSpace ℝ (Fin m)

variable {X : Type*} [MetricSpace X] [ProperSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {o p : X} {r : ℝ} {F U : X → EuclideanSpace ℝ (Fin (m+1))}
  {s : EuclideanSpace ℝ (Fin (m+1)) → X}

omit [ProperSpace X] in
theorem shifted_derivative (hU : ContMDiff (𝓡 (m+1)) (𝓡 (m+1)) ∞ U)
    (hin : Function.Injective (fderiv ℝ (U ∘ (chartAt E p).symm) (chartAt E p p))) :
    Function.Injective (fderiv ℝ ((fun x => splitFirst m (U x - U p)) ∘ (chartAt E p).symm)
      (chartAt E p p)) := by
  let c := chartAt E p
  let D := fderiv ℝ (U ∘ c.symm) (c p)
  let T := (splitFirst m).toContinuousLinearMap
  have hD := (Parity.smooth_in_chart hU
    (c.map_source (mem_chart_source E p))).differentiableAt (by decide)
  have hd : HasFDerivAt ((fun x => splitFirst m (U x - U p)) ∘ c.symm)
      (T.comp D) (c p) := T.hasFDerivAt.comp (c p) (hD.hasFDerivAt.sub_const (U p))
  rw [hd.fderiv]
  exact (splitFirst m).injective.comp hin

theorem CappedMap.no_simple_center (h : CappedMap o r s F) (hr : 2 ≤ r) (hs : s 0 = o)
    (hU : SimpleAtCenter o U) (hc : ∀ x ∈ ball o (1/2), dist (U x) (F x) ≤ 3/256) : False := by
  obtain ⟨hU,p,hp,hin,hsep⟩ := hU
  obtain ⟨W,hw,he,hp',hw'⟩ := h.glue hr hs hU.continuous hc
  have hnorm := hp' p hp
  have hsmall : p ∈ ball o (1/8) := ball_subset_ball (by norm_num) hp
  have hball : ball o (1/8) ⊆ interior (closedBall o (2*r)) :=
    (ball_subset_ball (by linarith : (1:ℝ)/8 ≤ 2*r)).trans
      (interior_maximal ball_subset_closedBall isOpen_ball)
  let T := splitFirst m
  let J (x : X) := T (W x - U p)
  let H (x : X) := T (U x - U p)
  have hcJ : Continuous J := T.continuous.comp (hw.sub continuous_const)
  have hsH : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ × V) ∞ H :=
    T.toContinuousLinearMap.contMDiff.comp (hU.sub contMDiff_const)
  have hl : J =ᶠ[𝓝 p] H := by
    filter_upwards [isOpen_ball.eventually_mem hsmall] with x hx
    simp only [J,H,he hx]
  have hpU : ‖U p‖ ≤ 3/64 := he hsmall ▸ hnorm
  refine Parity.no_simple_zero (by simp) (isCompact_closedBall o (2*r))
    (hball hsmall) hcJ hsH hl (shifted_derivative hU hin) ?_ ?_ ?_
  · simp [J,he hsmall]; rfl
  · intro x hx hz
    have hx' : W x = U p := sub_eq_zero.mp (T.injective (hz.trans (map_zero T).symm))
    have hx₀ : x ∈ ball o (1/8) := by
      have hb := (hw' x hx).1
      rw [hx'] at hb
      exact mem_ball.mpr (by linarith only [hb,hpU])
    have ht := hsep x (ball_subset_ball (by norm_num) hx₀)
    rw [← he hx₀,hx',dist_self,mul_zero] at ht
    exact (dist_eq_zero.mp (le_antisymm ht dist_nonneg)).symm
  · intro x hx hz hpos
    have hb : ‖W x - U p‖ = W x 0 - U p 0 :=
      axis_norm (x := W x - U p) hz hpos
    have hle : ‖W x‖ ≤ ‖W x - U p‖ + ‖U p‖ := by
      simpa using norm_add_le (W x - U p) (U p)
    have hfirst : -(U p 0) ≤ ‖U p‖ := by simpa using first_le_norm (-U p)
    apply interior_maximal ball_subset_closedBall isOpen_ball
    exact mem_ball.mpr (by linarith only [hr,hb,hle,hfirst,hpU,(hw' x hx).1,(hw' x hx).2])

end CheegerColding