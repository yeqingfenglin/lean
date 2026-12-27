import PDEWeak.RoughMixedApprox
import PDEWeak.RoughMixedGreen
import InteriorCMA.Symmetry

/-!
# Testing the Green average of a bounded measurable density

Pass the symmetry identity from continuous approximations to a bounded
density. The radius can then tend to zero on the test function side.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open MeasureTheory Metric Set Filter InteriorCMA InteriorCMA.Regularity
open scoped Topology
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughMixed

variable {n : ℕ}
local notation "X" => ComplexModel n

/-- The Green average of a continuous function converges at every point. -/
theorem green_pointwise {φ : X → ℝ} (hφ : Continuous φ) (z : X) :
    Tendsto (fun t => green φ t z) (𝓝[>] (0:ℝ)) (𝓝 (φ z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (x := z)) (ε/2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hm (y : X) (hy : y ∈ closedBall z t) : |φ y - φ z| < ε/2 := by
    rw [← Real.dist_eq]
    exact h ((mem_closedBall.mp hy).trans_lt ht.2)
  have hl : φ z - ε/2 ≤ green φ t z := LLZPrepare.lower hφ ht.1
    (fun y hy => by linarith only [(abs_lt.mp (hm y hy)).1])
  have hu : green φ t z ≤ φ z + ε/2 := LLZPrepare.upper hφ ht.1
    (fun y hy => by linarith only [(abs_lt.mp (hm y hy)).2])
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem bounded_green_limit {h : ℕ → X → ℝ} {g : X → ℝ} {C t : ℝ}
    (hh : ∀ j, Continuous (h j)) (hb : ∀ j x, h j x ∈ Icc 0 C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun j => h j x) atTop (𝓝 (g x)))
    (ht : 0 < t) (z : X) :
    Tendsto (fun j => green (h j) t z) atTop (𝓝 (green g t z)) := by
  have hq : Measure.QuasiMeasurePreserving (fun y : X => z + t • y) volume volume :=
    (measurePreserving_add_left volume z).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume ht.ne')
  have hh' (j : ℕ) : Continuous (pull z t (h j)) :=
    (hh j).comp (show Continuous (fun y : X => z + t • y) by fun_prop)
  have hlim := green_limit (h := fun j => pull z t (h j)) (g := pull z t g)
    (d := fun _ => C) (fun j => (hh' j).measurable) (fun j y => hb j _) (hq.ae hl)
    one_pos (closedBall_subset_ball (x := (0:X)) (by norm_num : (1:ℝ) < 2))
    (integrableOn_const measure_ball_lt_top.ne)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (radial_integrable continuous_const _ _))
  simpa only [green_pull _ z 0 ht, mul_one, smul_zero, add_zero] using hlim

private theorem bounded_pairing_limit {h : ℕ → X → ℝ} {g φ : X → ℝ} {C : ℝ}
    (hh : ∀ j, Continuous (h j)) (hb : ∀ j x, ‖h j x‖ ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun j => h j x) atTop (𝓝 (g x)))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun z => g z * φ z) volume ∧
      Tendsto (fun j => ∫ z, h j z * φ z) atTop (𝓝 (∫ z, g z * φ z)) := by
  have hi : Integrable (fun z => C * ‖φ z‖) volume :=
    (hφ.integrable_of_hasCompactSupport hc).norm.const_mul _
  have hm (j : ℕ) : AEStronglyMeasurable (fun z => h j z * φ z) volume :=
    ((hh j).mul hφ).aestronglyMeasurable
  have hu (j : ℕ) (z : X) : ‖h j z * φ z‖ ≤ C * ‖φ z‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb j z) (norm_nonneg _)
  have ht : ∀ᵐ z ∂volume, Tendsto (fun j => h j z * φ z) atTop (𝓝 (g z * φ z)) :=
    hl.mono (fun z hz => hz.mul_const _)
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ?_,
    tendsto_integral_of_dominated_convergence _ hm hi (fun j => Eventually.of_forall (hu j)) ht⟩
  filter_upwards [ht] with z hz
  exact le_of_tendsto hz.norm (Eventually.of_forall fun j => hu j z)

/-- The compactly supported factor may be signed and need only be continuous. -/
theorem green_dual [NeZero n] {g φ : X → ℝ} {B : ℝ}
    (hg : Measurable g) (hb : ∀ z, g z ∈ Icc 0 B)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z => green g t z * φ z) volume ∧
      (∫ z, green g t z * φ z) = ∫ z, g z * green φ t z := by
  obtain ⟨h,hs,hb',hl⟩ := smooth_approx hg hb
  have hh (j : ℕ) := (hs j).continuous
  have hu (j : ℕ) (z : X) : ‖h j z‖ ≤ B+1 := by
    rw [Real.norm_of_nonneg (hb' j z).1.le]
    exact (hb' j z).2
  have ht' := bounded_green_limit hh (C := B+1)
    (fun j z => ⟨(hb' j z).1.le, (hb' j z).2⟩) hl ht
  have hu' (j : ℕ) (z : X) : ‖green (h j) t z‖ ≤ B+1 := by
    rw [← G_real (hh j) ht.le]
    exact LLZPrepare.G_norm (hh j) ht (fun z _ => hu j z)
  obtain ⟨hi,hl₁⟩ := bounded_pairing_limit (h := fun j => green (h j) t)
    (g := green g t) (fun j => continuous_green (hh j) ht.le) hu'
    (Eventually.of_forall ht') hφ hc
  have hl₂ := (bounded_pairing_limit hh hu hl (continuous_green hφ ht.le)
    (hasCompactSupport_green hc ht.le)).2
  refine ⟨hi,tendsto_nhds_unique (hl₁.congr fun j => ?_) hl₂⟩
  simpa only [mul_comm (φ _)] using integral_green_symm hφ hc (hh j) ht

/-- Weak convergence of Green means for every bounded nonnegative
measurable density, with no pointwise continuity assumption on it. -/
theorem green_dual_limit [NeZero n] {g φ : X → ℝ} {B : ℝ}
    (hg : Measurable g) (hb : ∀ z, g z ∈ Icc 0 B)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ z, green g t z * φ z) (𝓝[>] (0:ℝ)) (𝓝 (∫ z, g z * φ z)) := by
  suffices h : Tendsto (fun t => ∫ z, g z * green φ t z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z, g z * φ z)) by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (green_dual hg hb hφ hc ht).2.symm
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hφ
  let K := cthickening (1:ℝ) (tsupport φ)
  have hK : IsCompact K := hc.cthickening
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator (fun _ => B*C))
    ?_ ?_ ((integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const hK.measure_lt_top.ne)) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hg.mul (continuous_green hφ (show 0 < t from ht).le).measurable).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    filter_upwards with z
    rw [norm_mul]
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, ← G_real hφ ht.1.le]
      exact mul_le_mul ((Real.norm_of_nonneg (hb z).1).trans_le (hb z).2)
        (LLZPrepare.G_norm hφ ht.1 (fun y _ => hC y)) (norm_nonneg _) ((hb z).1.trans (hb z).2)
    rw [indicator_of_notMem hz, ← G_real hφ ht.1.le]
    have hzero : ‖G φ t z‖ ≤ 0 := by
      apply LLZPrepare.G_norm hφ ht.1
      intro y hy
      have hnot : y ∉ tsupport φ := by
        intro h
        apply hz
        apply closedBall_subset_cthickening h
        rw [mem_closedBall,dist_comm]
        exact (mem_closedBall.mp hy).trans ht.2.le
      rw [image_eq_zero_of_notMem_tsupport hnot, norm_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hzero
  exact Eventually.of_forall fun z => (green_pointwise hφ z).const_mul _

end PDEWeak.RoughMixed
