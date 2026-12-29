import CheegerColding.TorsionEnergy
import CheegerColding.MeanBound

/-!
# Squared deviations of the height and the energy

The cap estimate controls the difference of gradient norms. On the
interior the independent gradient bound gives control of the difference
of their squares.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

private theorem torsion_square_estimate {E s r R M H y d ε : ℝ}
    (hs : s^2 = E) (hE : E ≤ H) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hy : 0 ≤ y) (hM : y ≤ M) (hl : (R^2-r^2)/2-ε ≤ y) (he : 0 ≤ ε)
    (hd : (s-r)^2 + (y-(R^2-r^2)/2+ε) ≤ d) :
    (E+2*y-R^2)^2 + (y-(R^2-r^2)/2)^2 ≤ (4*(H+R^2)+9*(M+R^2))*(d+ε) := by
  have hr2 := pow_le_pow_left₀ hr hrR 2
  have hH : 0 ≤ H := (sq_nonneg s).trans (hs.le.trans hE)
  have hd' : (s-r)^2 ≤ d := by linarith only [hd,hl]
  have hn := (sq_nonneg (s-r)).trans hd'
  have ht : (E-r^2)^2 ≤ 2*(H+R^2)*(d+ε) := by
    rw [← hs,show (s^2-r^2)^2 = (s+r)^2*(s-r)^2 by ring]
    exact mul_le_mul (by linarith only [hr2,hE,hs,sq_nonneg (s-r)])
      (hd'.trans (le_add_of_nonneg_right he)) (sq_nonneg _) (by positivity)
  have hb : (y-(R^2-r^2)/2)^2 ≤ (M+R^2)*(d+ε) := by
    rw [← sq_abs,pow_two]
    have hMp := hy.trans hM
    exact mul_le_mul (abs_le.mpr (by constructor <;> linarith only [hr2,sq_nonneg r,hy,hM]))
      (abs_le.mpr (by constructor <;> linarith only [hd,hl,hn,he,sq_nonneg (s-r)]))
      (abs_nonneg _) (by positivity)
  linarith only [ht,hb,sq_nonneg ((E-r^2)-2*(y-(R^2-r^2)/2))]

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

variable {o : X} {F : X → ℝ} {R r ε k : ℝ} {D : LeviCivitaData g}

def quadraticDefect (D : LeviCivitaData g) (o : X) (R : ℝ) (F : X → ℝ) (x : X) :=
  (energy D F x + 2*F x - R^2)^2 + (F x - (R^2-dist o x ^ 2)/2)^2

def torsionCost (m : ℕ) (R : ℝ) :=
  4*(torsionEnergyBound m R + R^2)+9*(torsionBound m R+R^2)

theorem torsionCost_nonneg (m : ℕ) {R : ℝ} (hR : 0 < R) : 0 ≤ torsionCost m R := by
  have := torsionBound_pos m hR
  unfold torsionCost torsionEnergyBound
  positivity

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem continuous_quadraticDefect (D : LeviCivitaData g) (o : X) (R : ℝ)
    (hF : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ F) : Continuous (quadraticDefect D o R F) := by
  have h := (smooth_energy D hF).continuous
  have h' := hF.continuous
  unfold quadraticDefect
  fun_prop

theorem TorsionTest.integral_quadratic (h : TorsionTest D o R ε F)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    (hR : 0 < R) (he : 0 ≤ ε) (hr : r ≤ R/4) :
    (∫ x in ball o r, quadraticDefect D o R F x ∂g.volumeMeasure) ≤
      torsionCost m R * (torsionMomentBound m k R ε g.volumeMeasure o +
        ε * g.volumeMeasure.real (ball o R)) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨hi,hb⟩ := h.integral_defect hm hc hd hk hRic hR
  have hj : IntegrableOn (fun _ => ε) (ball o R) g.volumeMeasure :=
    integrableOn_const measure_ball_lt_top.ne
  have hsub := ball_subset_ball (x := o) (show r ≤ R by linarith)
  have h₁ := torsionCost_nonneg m hR
  have h₂ : ∀ᵐ x ∂g.volumeMeasure, 0 ≤ torsionCost m R * (torsionDefect D o R ε F x + ε) := by
    filter_upwards [h.defect_nonneg] with x hx using mul_nonneg h₁ (add_nonneg hx he)
  have hh : IntegrableOn (fun x => torsionDefect D o R ε F x + ε) (ball o R) g.volumeMeasure :=
    hi.add hj
  have ht := hh.const_mul (torsionCost m R)
  refine (integral_mono_ae (integrable_ball_of_continuous
    (continuous_quadraticDefect D o R h.smooth) o r) (IntegrableOn.mono_set ht hsub) ?_).trans
    ((setIntegral_mono_set ht (ae_restrict_of_ae h₂) (Eventually.of_forall fun _ hx => hsub hx)).trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae h.defect_lower] with x hx hx'
    have hx'R : dist o x < r := by rw [dist_comm]; exact mem_ball.mp hx
    exact torsion_square_estimate (gradNorm_sq D F x)
      (h.energy_le hm hc hd hk hk' hRic hR (ball_subset_closedBall (ball_subset_ball hr hx)))
      dist_nonneg (by linarith only [hx'R,hr,hR]) (h.bounds x).1 (h.bounds x).2 (h.lower x) he hx'
  · rw [integral_const_mul,integral_add hi hj,setIntegral_const,smul_eq_mul,mul_comm _ ε]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hb _) h₁

end CheegerColding