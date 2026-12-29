import CheegerColding.SlopeEstimate
import CheegerColding.SmoothDefect
import CheegerColding.SharpSmoothing

/-!
# First differences of a distance coordinate and its harmonic replacement

The pole and the harmonic replacement stay fixed as the smoothing
tolerance goes to zero. The exceptional set then works up to the
diagonal, including distances much shorter than the approximation error.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {o : X} {δ : ℝ} {u v f χ : X → ℝ}
  {a : X} {k ε t : ℝ}

def correctionCost (m : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  slopeFactor (m+1) (harmonicLip m + 2) ε * ENNReal.ofReal (smoothDefectCost m)

theorem correctionCost_ne_top (m : ℕ) (ε : ℝ) : correctionCost m ε ≠ ⊤ :=
  ENNReal.mul_ne_top (slopeFactor_ne_top _ _ _) ENNReal.ofReal_ne_top

theorem UnitHeight.distance_correction (hu : UnitHeight D o δ f u)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 < ε)
    (ha : ∀ x ∈ ball o 5, |t - dist x a - f x| ≤ δ/2) :
    g.volumeMeasure (slopeBad o (1/32) (1/16) ε 0 (fun x => u x + dist x a)) ≤
      correctionCost m ε * ENNReal.ofReal δ * g.volumeMeasure (ball o 5) := by
  let _ := proper_of_complete hc hd
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply slopeBad_of_tolerance
  intro η hη
  obtain ⟨b,hb,h₁,h₂⟩ := sharp_distance_approx g a hδ
    (lt_min (half_pos hδ) (half_pos hη))
  let v := fun y => t - b y
  let w := fun y => u y - v y
  have hv : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ v := contMDiff_const.sub hb
  have hw : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ w := hu.smooth.sub hv
  have hb' (x : X) : |b x - dist x a| ≤ min (δ/2) (η/2) := by
    rw [dist_comm,hd]
    exact h₁ x
  have hl (x : X) (_ : x ∈ ball o 5) : g.tangentNorm x (D.gradient v x) ≤ 1 + δ := by
    have ht : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (fun _ : X => t) := contMDiff_const
    have h₀ : D.gradient (fun _ : X => t) x = 0 := by simp [LeviCivitaData.gradient,mvfderiv_const]
    change ‖D.gradient (fun y => t - b y) x‖ ≤ _
    rw [gradient_subtract D ht hb,h₀,zero_sub,norm_neg]
    exact (D.gradient_norm_le_iff b x (by positivity : 0 ≤ 1+δ)).mpr (h₂ x)
  have hv' (x : X) (hx : x ∈ ball o 5) : |v x - f x| ≤ δ := by
    unfold v
    obtain ⟨h₃,h₄⟩ := abs_le.mp ((hb' x).trans (min_le_left _ _))
    obtain ⟨h₅,h₆⟩ := abs_le.mp (ha x hx)
    rw [abs_le]
    constructor <;> linarith only [h₃,h₄,h₅,h₆]
  have hsub : slopeBad o (1/32) (1/16) ε η (fun x => u x + dist x a) ⊆
      slopeBad o (1/32) (1/16) ε 0 w := by
    rintro x ⟨hx,y,hy,hh⟩
    refine ⟨hx,y,hy,?_⟩
    obtain ⟨h₃,h₄⟩ := abs_le.mp ((hb' x).trans (min_le_right _ _))
    obtain ⟨h₅,h₆⟩ := abs_le.mp ((hb' y).trans (min_le_right _ _))
    unfold w v
    rw [lt_abs] at hh ⊢
    rcases hh with hh|hh
    · left; linarith only [h₃,h₆,hh]
    · right; linarith only [h₄,h₅,hh]
  have hLip := harmonicLip_pos m
  have hl' (x : X) (hx : x ∈ ball o 5) :
      g.tangentNorm x (D.gradient w x) ≤ harmonicLip m + 2 := by
    change ‖D.gradient (fun y => u y - v y) x‖ ≤ _
    rw [gradient_subtract D hu.smooth hv]
    apply (norm_sub_le _ _).trans
    exact add_le_add (hu.lip x (ball_subset_ball (by norm_num : (5:ℝ) ≤ 10) hx))
      ((hl x hx).trans (by linarith))
  have hi := integrable_ball_of_continuous (smooth_energy D hw).continuous o 1
    (ν := g.volumeMeasure)
  apply ((measure_mono hsub).trans (measure_slopeBad hc hd hk hk' hRic hw hl'
    (by positivity) he)).trans
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (energy_nonneg D w))]
  have hle := ENNReal.ofReal_le_ofReal (hu.smooth_defect hd hδ hδ' hv hv' hl)
  have hpos := smoothDefectCost_pos m
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hpos.le,Measure.real,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne] at hle
  exact (mul_le_mul_right hle _).trans_eq (by unfold correctionCost; ac_rfl)

end CheegerColding
