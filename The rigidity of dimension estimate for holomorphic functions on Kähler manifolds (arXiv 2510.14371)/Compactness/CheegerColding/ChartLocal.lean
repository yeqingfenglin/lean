import CheegerColding.ChartTaylor
import CheegerColding.ChartPair
import CheegerColding.VolumePowers

/-!
# Local chart estimates from a harmonic frame

Only the upper gradient and pointwise Gram bounds at the selected
centers enter here. The Hessian cost is averaged along segments.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate RiemannianMetric
open scoped ENNReal

variable {m : ℕ} {L α ε v : ℝ}

def chartLower (m : ℕ) (v α : ℝ) :=
  v * euclideanUnitBallVolume (m+1) / modelVolume (m+1) ((1:ℝ)^2) (1+1) * α^(m+1)

theorem chartLower_pos (m : ℕ) (hv : 0 < v) (ha : 0 < α) : 0 < chartLower m v α :=
  mul_pos (div_pos (mul_pos hv (euclideanUnitBallVolume_pos _))
    (modelVolume_pos (by omega) (sq_nonneg _) (by norm_num))) (pow_pos ha _)

theorem RicciModel.chart_lower {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℝ} (M : RicciModel m k X) (hk : k ≤ 1) {o : X}
    (hv : 0 < v) (ho : v ≤ M.volume.real (ball o 1))
    (ha : 0 < α) (ha' : α ≤ 1) {x : X} (hx : x ∈ ball o (1/4))
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    chartLower m v α * s^(m+1) ≤ M.volume.real (ball x (α*s)) := by
  let _ := M.proper
  have hb := (M.bishop_gromov hk).lower_power (by omega) (hv.trans_le ho) zero_lt_one
    (ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) hx)) (mul_pos ha hs)
    ((mul_le_of_le_one_left hs.le ha').trans hs')
  rw [chartLower,mul_assoc (_ / _),← mul_pow]
  have hp := euclideanUnitBallVolume_pos (m+1)
  have hM := modelVolume_pos (by omega : 1 ≤ m+1) (sq_nonneg (1:ℝ)) (show (0:ℝ) < 1+1 by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ho hp.le) hM.le)
    (pow_nonneg (mul_pos ha hs).le _)) hb

theorem chart_cost_tolerance (m : ℕ) (hL : 1 ≤ L) (hv : 0 < v) (ha : 0 < α) :
    ∃ δ τ : ℝ, 0 < δ ∧ 0 < τ ∧ τ ≤ 1/2 ∧ τ + τ < δ * chartLower m v α ∧
      2*L^2*τ + ((m+1:ℕ):ℝ)*δ ≤ α := by
  let δ := α/2 / ((m+1:ℕ):ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have hL₀ := zero_lt_one.trans_le hL
  have hc := chartLower_pos m hv ha
  let τ := min (1/2 : ℝ) (min (δ * chartLower m v α / 4) (α/2 / (2*L^2)))
  have ht : 0 < τ := by unfold τ; positivity
  have h₁ : τ ≤ δ * chartLower m v α / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : τ ≤ α/2 / (2*L^2) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,τ,hd,ht,min_le_left _ _,by linarith only [ht,h₁],?_⟩
  have h₃ : ((m+1:ℕ):ℝ)*δ = α/2 := mul_div_cancel₀ _ (by positivity)
  linarith only [(le_div_iff₀ (by positivity : 0 < 2*L^2)).mp h₂,h₃]

variable {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X]
  [IsManifold (𝓡 (m+1)) ∞ X] {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {u : Fin (m+1) → X → ℝ} {o p : X} {δ τ η : ℝ}

theorem frameHess_majorizes (D : LeviCivitaData g) (u : Fin (m+1) → X → ℝ)
    (hL : 1 ≤ L) (hε : 0 < ε) (i : Fin (m+1)) (x : X) :
    Real.sqrt (hessianSq D (u i) x) ≤ frameHess D u L ε x := by
  apply sqrt_le_linear hε (hessianSq_nonneg _ _ _)
  have hm : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by simp
  have hL' : 1 ≤ (2*L)^2 := by nlinarith
  have hin := Finset.single_le_sum (f := fun j => hessianSq D (u j) x)
    (fun _ _ => hessianSq_nonneg _ _ _) (Finset.mem_univ i)
  exact hin.trans (le_mul_of_one_le_left ((hessianSq_nonneg _ _ _).trans hin) (hm.trans (le_mul_of_one_le_right (by positivity) hL')))

variable [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]

theorem ApproximateFrame.local_estimate (F : ApproximateFrame D o L η u)
    (hc : MetricComplete g) (hd : ∀ a b, dist a b = (g.edist a b).toReal)
    (hL : 1 ≤ L) (hε : 0 < ε) (ha : 0 < α) (hp : p ∈ ball o (1/4))
    (hg : coordinateGram D u p ≤ τ) (hτ : τ ≤ 1/2)
    (hsmall : 2*L^2*τ + ((m+1:ℕ):ℝ)*δ ≤ α)
    (s : ℝ) (hs : 0 < s) :
    ∀ᵐ y ∂g.volumeMeasure.restrict (ball p s),
      s * (timeCost (fun z => ENNReal.ofReal (frameHess D u L ε z)) p y).toReal ≤ δ →
        |dist (frameMap u p) (frameMap u y) - dist p y| ≤ α*s := by
  have hp' := ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 5) hp
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_unique_segment g (by omega) hc hd p s hs]
    with y hy hu hT
  obtain ⟨γ,hγ⟩ := smoothSegment_of_complete hc hd p y
  apply (hγ.frame_distance hu D F.smooth (hg.trans hτ) (fun i => F.lip i _ hp')
    (continuous_frameHess D F.smooth L ε) (frameHess_nonneg D u L hε)
    (frameHess_majorizes D u hL hε)).trans
  have hpy : dist p y ≤ s := by rw [dist_comm]; exact (mem_ball.mp hy).le
  apply mul_le_mul _ hpy dist_nonneg ha.le
  rw [mul_assoc ((m+1:ℕ):ℝ)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hpy ENNReal.toReal_nonneg).trans hT)
      (by positivity))).trans hsmall

end CheegerColding
