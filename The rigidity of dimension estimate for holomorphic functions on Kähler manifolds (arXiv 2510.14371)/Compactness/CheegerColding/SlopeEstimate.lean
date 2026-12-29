import CheegerColding.PairCost
import CheegerColding.SlopeBad
import CheegerColding.FluxTaylor

/-!
# Weak estimate for all short first differences

The exceptional set is quantified over every second endpoint, which
lets us pass to limits without differentiating maps on varying spaces.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate RiemannianMetric
open scoped ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {f : X → ℝ} {x y o : X} {ε k L : ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem lipschitz_of_gradient (hc : MetricComplete g)
    (hd : ∀ a b, dist a b = (g.edist a b).toReal)
    (hf : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ f)
    (hl : ∀ z ∈ ball o 5, g.tangentNorm z (D.gradient f z) ≤ L)
    (hL : 0 ≤ L) (hx : x ∈ ball o (1/4)) (hy : y ∈ ball x 1) :
    |f x - f y| ≤ L * dist x y := by
  obtain ⟨γ,h⟩ := smoothSegment_of_complete hc hd x y
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ ball o 5 := by
    have he : dist x (γ t) ≤ dist x y := by
      rw [(h.legs t ht).1]
      exact mul_le_of_le_one_left dist_nonneg ht.2
    rw [mem_ball]
    linarith only [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_left (γ t) o x,he,dist_comm x y]
  have hD (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ (f ∘ γ) t :=
    (h.chain_deriv ht ((hf _).mdifferentiableAt (by simp))).differentiableAt
  have hh := unit_interval_bound (show 0 ≤ L*dist x y by positivity)
    (G := fun _ => 1) continuousOn_const (fun _ => zero_le_one) hD (by
      intro t ht
      rw [mul_one]
      exact (h.velocity_le D hf ht).trans
        (mul_le_mul_of_nonneg_right (hl _ (hb t ht)) dist_nonneg))
  rw [abs_sub_comm]
  simpa [h.start,h.finish,Real.volume_Ioo] using hh

def slopeFactor (n : ℕ) (L ε : ℝ) :=
  slopeCost n (ε/2) (min 1 (ε / (4*L)))

theorem slopeFactor_ne_top (n : ℕ) (L ε : ℝ) : slopeFactor n L ε ≠ ⊤ :=
  slopeCost_ne_top _ _ _

theorem measure_slopeBad (hc : MetricComplete g)
    (hd : ∀ a b, dist a b = (g.edist a b).toReal) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    (hf : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ f)
    (hl : ∀ z ∈ ball o 5, g.tangentNorm z (D.gradient f z) ≤ L)
    (hL : 0 < L) (he : 0 < ε) :
    g.volumeMeasure (slopeBad o (1/32) (1/16) ε 0 f) ≤
      slopeFactor (m+1) L ε * ∫⁻ z in ball o 1, ENNReal.ofReal (energy D f z) ∂g.volumeMeasure := by
  let _ := proper_of_complete hc hd
  let β := min 1 (ε/(4*L))
  have hb : 0 < β := by unfold β; positivity
  have hb' : β ≤ 1 := min_le_left _ _
  have ha : β * (4*L) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  apply measure_of_cost_balls
  rintro x ⟨hx,y,hd₁,hh⟩
  have hd₀ : 0 < dist x y := dist_pos.mpr (by rintro rfl; simp at hh)
  refine ⟨6*dist x y,by positivity,by linarith,ball_subset_ball' (by
    linarith [mem_ball.mp hx,dist_comm x o]),?_⟩
  refine cost_of_separated D hc hd hk hk' hRic hf (half_pos he) hb hb' hd₀ hd₁ rfl ?_
  intro z hz w hw
  have hr := mul_le_of_le_one_left hd₀.le hb'
  have hx' : x ∈ ball o (1/4) := ball_subset_ball (by norm_num : (1/32:ℝ) ≤ 1/4) hx
  have hy' : y ∈ ball o (1/4) := mem_ball.mpr (by
    linarith [mem_ball.mp hx,dist_triangle y x o,dist_comm x y])
  have hl' := lipschitz_of_gradient hc hd hf hl hL.le (x := x) (y := z) hx'
    (mem_ball.mpr (by linarith [mem_ball.mp hz]))
  have hl'' := lipschitz_of_gradient hc hd hf hl hL.le (x := y) (y := w) hy'
    (mem_ball.mpr (by linarith [mem_ball.mp hw]))
  rw [dist_comm x z] at hl'
  rw [dist_comm y w,abs_sub_comm (f y)] at hl''
  have hz' := hl'.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hz).le hL.le)
  have hw' := hl''.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hw).le hL.le)
  linarith only [hh,hz',hw',mul_le_mul_of_nonneg_right ha hd₀.le,
    abs_sub_le (f x) (f z) (f y),abs_sub_le (f z) (f w) (f y)]

end CheegerColding
