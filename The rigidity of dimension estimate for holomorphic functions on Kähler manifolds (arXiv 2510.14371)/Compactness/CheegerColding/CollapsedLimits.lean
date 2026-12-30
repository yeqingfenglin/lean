import CheegerColding.BlowDownIteration
import CheegerColding.BlowDownGrowth
import CheegerColding.BlowDownVolume
import CheegerColding.BlowDownSplitting
import CheegerColding.FullRank

/-!
# Moving limits and the obstruction to full rank

Blowing up at moving points preserves the controlled drift condition.
For each fixed accuracy a single inner scale is enough. In particular
the outer approximation still occurs at arbitrarily large scales.
A full Euclidean factor at any such stage precludes collapse.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

open PoincareMT RiemannianMetric

variable {m : ℕ} {X Z Y : Type*} [MetricSpace X] [MetricSpace Z] [MetricSpace Y]
    {p : X} {o : Z} {y : Y}

/-- Composing with approximations at variable centers. The size of
the required outer ball may depend on the accuracy. -/
theorem MovingLimit.of_rescalings (h : MovingLimit p o)
    {s : ℕ → Ioi (0 : ℝ)} {q : ℕ → Z}
    (L : PointedLimit y (fun i => Rescaling Z (s i)) (fun i => ⟨q i⟩)) :
    MovingLimit p y := by
  intro R hR ε hε
  let δ := ε/3
  have hd : 0 < δ := by unfold δ; positivity
  let e (i : ℕ) : Z ≃ Rescaling Z (s i) := ⟨Rescaling.mk, Rescaling.val,
    fun _ => rfl,fun _ => rfl⟩
  have ht := approximates_of_pointed (r := s) e (fun i _ _ => rfl) q L
  obtain ⟨i,hg⟩ := (ht (R+3*δ) (by positivity) δ hd).exists
  let g (b : Y) := (L.sample i b).val
  let t := (s i).val
  have hs : 0 < t := (s i).property
  obtain ⟨C,hC,hlarge⟩ := h (dist (g y) o + (R+4*δ)*t) (by positivity)
    (δ*t) (by positivity)
  refine ⟨(C + (dist (g y) o + δ*t))/t,by positivity,fun L => ?_⟩
  obtain ⟨r,f,hr,hL,hp,hf⟩ := hlarge (L/t)
  refine ⟨r*t, f ∘ g, mul_pos hr hs, (div_lt_iff₀ hs).mp hL, ?_,
    (BallApprox.comp hr hs hR hd hf hg).mono le_rfl (by unfold δ; linarith)⟩
  have hu := (abs_le.mp (hf.distortion (g y) o
    (le_add_of_nonneg_right (by positivity)) (by simp; positivity))).2
  rw [Function.comp_apply, mul_comm r t,← mul_assoc,div_mul_cancel₀ _ hs.ne',add_mul]
  refine (dist_triangle p (f o) _).trans (add_le_add hp ?_)
  rw [dist_comm]
  exact (div_le_iff₀ hr).mp (by linarith only [hu])

variable [MeasurableSpace X] [BorelSpace X]

/-- Euclidean volume convergence at one fixed tolerance and a
Bishop–Gromov center shift force a positive asymptotic ratio. -/
theorem MovingLimit.positive_ratio (h : MovingLimit p o) (M : RicciModel m 0 X)
    (hm : 0 < m) (e : Z ≃ᵢ Flat (m+1)) : 0 < asymptoticRatio M p := by
  have hp := euclideanUnitBallVolume_pos (m+1)
  obtain ⟨R,ε,hR,hε,hv⟩ := euclidean_volume_lower M hm o e (half_lt_self hp)
  obtain ⟨C,hC,hf⟩ := h R hR ε hε
  have hc : 0 < (1+C)^(m+1) := by positivity
  refine lt_of_lt_of_le (div_pos (half_pos hp) hc) ?_
  refine le_ciInf fun s => ?_
  obtain ⟨r,f,hr,hl,hd,hfr⟩ := hf s
  have hsmall : s.val ≤ (1+C)*r := by nlinarith
  have hs := ratio_shift_bound M (f o) p hr (show 0 < (1+C)*r by positivity)
    (by rw [dist_comm]; nlinarith)
  rw [mul_div_cancel_right₀ _ hr.ne'] at hs
  rw [div_le_iff₀ hc,mul_comm]
  exact ((hv f r hr hfr).trans hs).trans (mul_le_mul_of_nonneg_left
    (ratio_antitone M p s.property (show 0 < (1+C)*r by positivity) hsmall) hc.le)

/-- A moving limit of a collapsed manifold cannot carry a Euclidean
factor of the full real dimension. -/
theorem MovingLimit.no_full_factor [ProperSpace Z] (h : MovingLimit p o)
    (M : RicciModel m 0 X) (hm : 0 < m) (hz : asymptoticRatio M p = 0) :
    ¬SplitsEuclidean (m+1) Z := by
  intro he
  obtain ⟨W,d,N,c,⟨L⟩⟩ := h.ricci_limit M
  let _ : ∀ i, MetricSpace (W i) := d
  obtain ⟨e⟩ := he.full_rank (L.hasSegments fun i => (N i).hasSegments) o
    (L.dimension_le N (K:=0) (fun _ => le_rfl) univ)
  exact (h.positive_ratio M hm e).ne hz.symm

end CheegerColding.BlowDown
