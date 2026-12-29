import CheegerColding.ScaledRicci
import CheegerColding.LimitComparison
import CheegerColding.VolumeGrowth
import PoincareLib.Geometry.Riemannian.Comparison.Volume.Precompact
import PoincareLib.Geometry.Riemannian.Comparison.Volume.ModelBounds

/-!
# Bishop–Gromov comparison and normalization on smooth sources

We use the intrinsic local comparison on a precompact ball larger
than both working balls. The same inequality holds with any larger
curvature parameter and for every scalar multiple of the volume.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding.RicciModel

open Metric RiemannianMetric
open scoped ENNReal

variable {m : ℕ} {k K : ℝ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (M : RicciModel m k X)

instance finite_volume_compacts : IsFiniteMeasureOnCompacts M.volume := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  exact inferInstanceAs (IsFiniteMeasureOnCompacts M.g.volumeMeasure)

instance positive_volume : M.volume.IsOpenPosMeasure := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  exact inferInstanceAs (M.g.volumeMeasure.IsOpenPosMeasure)

theorem bishop_gromov_local (hk : k ≤ K) (p : X) {S : ℝ} (hS : 0 < S) :
    AntitoneOn (fun r => M.volume (ball p r) / ENNReal.ofReal (modelVolume (m+1) (K^2) r))
      (Ioo 0 S) ∧
    Tendsto (fun r => M.volume (ball p r) / ENNReal.ofReal (modelVolume (m+1) (K^2) r))
      (𝓝[>] 0) (𝓝 1) := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  let _ : ProperSpace X := M.proper
  have heq (r : ℝ) : M.g.ball p r = ball p r := by
    ext y
    change M.g.edist p y < ENNReal.ofReal r ↔ dist y p < r
    rw [dist_comm, M.intrinsic,ENNReal.lt_ofReal_iff_toReal_lt (M.g.edist_ne_top p y)]
  have hcompact : IsCompact (closure (M.g.ball p S)) := by
    rw [heq]
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hRic (x : X) (v : TangentSpace (𝓡 (m+1)) x) :
      -((((m+1 : ℕ):ℝ)-1)*K^2)*M.g.inner x v v ≤ M.D.ricci x v v := by
    let _ : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
      ⟨M.g.toRiemannianMetric⟩
    have hv : 0 ≤ M.g.inner x v v := real_inner_self_nonneg (x := v)
    have h₀ := M.nonneg
    simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    apply le_trans _ (M.ricci x v)
    rw [neg_mul (m:ℝ)]
    apply mul_le_mul_of_nonneg_right _ hv
    apply neg_le_neg
    gcongr
  have h := M.g.relativeVolumeComparison_of_precompact_ball p (by omega) hS (sq_nonneg K)
    hcompact M.D (fun x _ => hRic x)
  simp only [heq] at h
  exact h

/-- Relative volume comparison with a single model for all sources. -/
theorem bishop_gromov (hk : k ≤ K) :
    RelativeVolumeComparison M.volume (modelVolume (m+1) (K^2)) := by
  let _ : ProperSpace X := M.proper
  intro p r R hr hrR
  have hR := hr.trans_le hrR
  have hl (s : ℝ) (hs : 0 < s) := modelVolume_pos (n := m+1) (by omega) (sq_nonneg K) hs
  have h := (M.bishop_gromov_local hk p (show 0 < R+1 by positivity)).1
    (show r ∈ Ioo (0:ℝ) (R+1) from ⟨hr,by linarith⟩) ⟨hR,lt_add_one R⟩ hrR
  have h' := ENNReal.toReal_mono (ENNReal.div_ne_top measure_ball_lt_top.ne
    (ENNReal.ofReal_pos.mpr (hl r hr)).ne') h
  rw [ENNReal.toReal_div,ENNReal.toReal_div,ENNReal.toReal_ofReal (hl R hR).le,
    ENNReal.toReal_ofReal (hl r hr).le] at h'
  exact (div_le_div_iff₀ (hl R hR) (hl r hr)).mp h'

/-- Divide by the volume of the open unit ball at the chosen center. -/
def normalizedVolume (p : X) : Measure X := (M.volume (ball p 1))⁻¹ • M.volume

instance finite_normalized_compacts (p : X) : IsFiniteMeasureOnCompacts (M.normalizedVolume p) := by
  have h : M.volume (ball p 1) ≠ 0 := (isOpen_ball.measure_pos _ (nonempty_ball.mpr zero_lt_one)).ne'
  constructor
  intro K hK
  rw [normalizedVolume,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_of_ne_zero h)) hK.measure_lt_top

theorem normalizedVolume_unit (p : X) : M.normalizedVolume p (ball p 1) = 1 := by
  let _ : ProperSpace X := M.proper
  rw [normalizedVolume,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel
    (isOpen_ball.measure_pos _ (nonempty_ball.mpr zero_lt_one)).ne' measure_ball_lt_top.ne]

theorem normalized_comparison (hk : k ≤ K) (p : X) :
    RelativeVolumeComparison (M.normalizedVolume p) (modelVolume (m+1) (K^2)) :=
  (M.bishop_gromov hk).smul _

theorem normalizedVolume_real (p : X) (A : Set X) :
    (M.normalizedVolume p).real A = M.volume.real A / M.volume.real (ball p 1) := by
  rw [normalizedVolume,Measure.real,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,div_eq_inv_mul]
  rfl

theorem volume_le_model (hk : k ≤ K) (p : X) {r : ℝ} (hr : 0 < r) :
    M.volume.real (ball p r) ≤ modelVolume (m+1) (K^2) r := by
  obtain ⟨hb,ht⟩ := M.bishop_gromov_local hk p (show 0 < r+1 by positivity)
  have hratio : M.volume (ball p r) / ENNReal.ofReal (modelVolume (m+1) (K^2) r) ≤ 1 := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht₀ htr
    exact hb ⟨ht₀,htr.trans (lt_add_one r)⟩ ⟨hr,lt_add_one r⟩ htr.le
  have h := ENNReal.toReal_mono ENNReal.one_ne_top hratio
  have hv := modelVolume_pos (n := m+1) (by omega) (sq_nonneg K) hr
  rw [ENNReal.toReal_div,ENNReal.toReal_ofReal hv.le,ENNReal.toReal_one,div_le_one hv] at h
  exact h

end CheegerColding.RicciModel
