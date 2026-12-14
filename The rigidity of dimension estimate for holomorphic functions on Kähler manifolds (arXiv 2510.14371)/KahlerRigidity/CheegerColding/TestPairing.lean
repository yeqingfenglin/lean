import KahlerRigidity.CheegerColding.Measured

/-!
# Stability of weak tests on varying balls

A test on the Euclidean limit is approximated in normalized L¹ by source
tests annihilating the function algebra. The approximants are independent
of the sequence of functions. This permits the weak equation to be
transferred without assuming a mean-value theorem for the sequence.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter MeasureTheory Metric
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem average_bound {s : Set X} {v : X → ℂ} {w : X → ℝ}
    (hs : MeasurableSet s) (hv : IntegrableOn v s μ) (hw : IntegrableOn w s μ)
    (h : ∀ y ∈ s, ‖v y‖ ≤ w y) :
    ‖⨍ y in s, v y ∂μ‖ ≤ ⨍ y in s, w y ∂μ := by
  rw [setAverage_eq,setAverage_eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hv.norm hw hs h)) (by positivity)

private theorem pairing_bound {s : Set X} {v f F : X → ℂ} {a b : X → ℝ}
    {B C δ : ℝ} (hs : MeasurableSet s) (ht : μ s ≠ ⊤)
    (hv : IntegrableOn v s μ) (hu : IntegrableOn (fun y => b y • f y) s μ)
    (he : IntegrableOn (fun y => ‖a y - b y‖) s μ)
    (hz : (∫ y in s, b y • f y ∂μ) = 0)
    (h : ∀ y ∈ s, v y = a y • F y ∧ ‖a y‖ ≤ C ∧ ‖f y‖ ≤ B ∧ dist (f y) (F y) < δ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) :
    ‖⨍ y in s, v y ∂μ‖ ≤ C * δ + (⨍ y in s, ‖a y - b y‖ ∂μ) * B := by
  let _ : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using ht.lt_top⟩
  have hp : IntegrableOn (fun y => C*δ + ‖a y - b y‖ * B) s μ :=
    (integrable_const _).add (he.mul_const _)
  have hpt (y) (hy : y ∈ s) : ‖v y - b y • f y‖ ≤ C * δ + ‖a y - b y‖ * B := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h y hy
    have heq : v y - b y • f y = a y • (F y - f y) + (a y - b y) • f y := by
      rw [h₁,smul_sub,sub_smul]; abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,← dist_eq_norm,dist_comm (F y)]
    exact add_le_add (mul_le_mul h₂ h₄.le dist_nonneg hC)
      (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))
  have hb := average_bound hs (hv.sub hu) hp hpt
  simp only [Pi.sub_apply,setAverage_eq,integral_sub hv hu,hz,sub_zero] at hb
  rw [setAverage_eq,setAverage_eq]
  refine hb.trans ?_
  rw [integral_add (integrable_const _) (he.mul_const B),setIntegral_const,
    integral_mul_const, smul_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,smul_eq_mul,← mul_assoc]
  rcases (measureReal_nonneg (μ := μ) (s := s)).eq_or_lt with h0|h0
  · simpa [← h0] using mul_nonneg hC hδ
  · rw [inv_mul_cancel₀ h0.ne',one_mul,mul_assoc]

variable [MetricSpace X] [OpensMeasurableSpace X] {k : ℕ}
  {D : BlowDown X (0 : EuclideanSpace ℝ (Fin k))} {A : Subalgebra ℂ (X → ℂ)}
  {p : X} {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)

namespace BlowDown.Measured

/-- An L¹ approximation criterion for a single translated test function.
In applications the functions b are Laplacians of compactly supported
source potentials, with the scaling absorbed into the potentials. -/
def TestApprox (M : D.Measured μ) (A : Subalgebra ℂ (X → ℂ)) (x : E) (ψ : E → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (∀ t, t ∉ ball (0 : E) r → ψ t = 0) ∧
    ∃ b : ℕ → X → ℝ, (∀ i, Continuous (b i)) ∧
      (∀ᶠ i in atTop, ∀ g ∈ A, (∫ y in D.sourceBall i x r, b i y • g y ∂μ) = (0 : ℂ)) ∧
      Tendsto (fun i => ⨍ y in D.sourceBall i x r, ‖ψ (x - M.coord i y) - b i y‖ ∂μ)
        atTop (𝓝 0)

variable [ProperSpace X]

private theorem local_integrable {g : X → ℂ} (hg : Continuous g) {y : X} {r : ℝ}
    (hf : μ (ball y r) ≠ ⊤) : IntegrableOn g (ball y r) μ := by
  let _ : IsFiniteMeasure (μ.restrict (ball y r)) := ⟨by simpa using hf.lt_top⟩
  obtain ⟨B,hB⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable B
    ((ae_restrict_mem measurableSet_ball).mono fun z hz => hB z (ball_subset_closedBall hz))

set_option maxHeartbeats 650000 in
theorem integral_test (M : D.Measured μ)
    (hf : ∀ y r, 0 < r → μ (ball y r) ≠ ⊤)
    (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A) (hcont : ∀ g ∈ A, Continuous g)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {f : ℕ → X → ℂ} (hg : ∀ i, f i ∈ growthSpace A p d)
    (hn : ∀ i y, dist (D.center (φ i)) y ≤ D.scale (φ i) → ‖f i y‖ ≤ 1)
    {F : E → ℂ} (ha : TendstoLocallyUniformly (fun i z => f i (D.sample (φ i) z)) F atTop)
    (hF : Continuous F) {x : E} {ψ : E → ℝ} (hψ : Continuous ψ)
    (ht : M.TestApprox A x ψ) : (∫ t, ψ t • F (x-t)) = 0 := by
  obtain ⟨r,hr,hs,b,hb,hz,he⟩ := ht
  let G (z : E) := ψ (x-z) • F z
  have hG : Continuous G := (hψ.comp (continuous_const.sub continuous_id)).smul hF
  have hw := (M.weak x r hr G hG).comp hφ.tendsto_atTop
  let s (i : ℕ) := D.sourceBall (φ i) x r
  let R := 2+‖x‖+r+1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (show Continuous (fun z : E => ψ (x-z)) from hψ.comp (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hF.continuousOn
  have hc₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self hR.le))
  have hv : Tendsto (fun i => ⨍ y in s i, G (M.coord (φ i) y) ∂μ) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hδ₁,hδ₂⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ C*δ < ε/2 := by
      refine ⟨min 1 (ε/2 / (C+1)),by positivity,min_le_left ..,?_⟩
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_add_one C) (by positivity))
        (by rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < C+1)).mp (min_le_right ..))
    have he' := (he.comp hφ.tendsto_atTop).mul_const (B+1)
    rw [zero_mul] at he'
    filter_upwards [M.uniform_on_ball hc h hφ hg hn ha x r hr δ hδ,
      hφ.tendsto_atTop.eventually hz,he'.eventually (gt_mem_nhds (half_pos hε))] with i hi hzero hsmall
    let u := M.coord (φ i)
    let a (y : X) := ψ (x-u y)
    have hmeas : MeasurableSet (s i) := measurableSet_ball
    have hfin : μ (s i) ≠ ⊤ := hf _ _ (mul_pos (D.pos _) hr)
    let _ : IsFiniteMeasure (μ.restrict (s i)) := ⟨by simpa using hfin.lt_top⟩
    have hu : Measurable u := M.measurable _
    have hu' (y : X) (hy : y ∈ s i) : u y ∈ closedBall (0 : E) R := by
      rw [mem_closedBall,dist_zero_right]; exact (hi y hy).1
    have hv' : IntegrableOn (fun y => G (u y)) (s i) μ := by
      obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hG.continuousOn
      exact Integrable.of_bound (hG.measurable.comp hu).aestronglyMeasurable L
        ((ae_restrict_mem hmeas).mono fun y hy => hL _ (hu' y hy))
    have hb' : IntegrableOn (b (φ i)) (s i) μ := by
      obtain ⟨L,hL⟩ := (isCompact_closedBall (D.sample (φ i) x)
        (D.scale (φ i)*r)).exists_bound_of_continuousOn (hb (φ i)).continuousOn
      exact Integrable.of_bound (hb _).aestronglyMeasurable L
        ((ae_restrict_mem hmeas).mono fun y hy => hL y (ball_subset_closedBall hy))
    have ha' : IntegrableOn a (s i) μ :=
      Integrable.of_bound (hψ.measurable.comp (measurable_const.sub hu)).aestronglyMeasurable C
        ((ae_restrict_mem hmeas).mono fun y hy => hC _ (hu' y hy))
    have hprod : IntegrableOn (fun y => b (φ i) y • f i y) (s i) μ :=
      local_integrable ((hb _).smul (hcont _ (hg i).1)) hfin
    rw [dist_zero_right]
    refine lt_of_le_of_lt (pairing_bound (F := F ∘ u) (B := B+1) hmeas hfin hv' hprod
      (ha'.sub hb').norm (hzero _ (hg i).1) ?_ hc₀ hδ.le) ?_
    · intro y hy
      refine ⟨rfl,hC _ (hu' y hy),?_,(hi y hy).2⟩
      exact (norm_le_norm_sub_add (f i y) (F (u y))).trans (by
        rw [← dist_eq_norm,add_comm B]
        exact add_le_add ((hi y hy).2.le.trans hδ₁) (hB _ (hu' y hy)))
    · exact (add_lt_add hδ₂ hsmall).trans_eq (add_halves _)
  have hz' : (⨍ t in ball (0 : E) r, G (x-t)) = 0 := tendsto_nhds_unique hw hv
  rw [setAverage_eq] at hz'
  have hp := ENNReal.toReal_pos (measure_ball_pos (volume : Measure E) 0 hr).ne' measure_ball_ne_top
  have hint := (smul_eq_zero.mp hz').resolve_left (inv_ne_zero hp.ne')
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : E) r)
    (fun t h => by rw [hs t h,zero_smul])]
  simpa only [G,sub_sub_cancel] using hint

end BlowDown.Measured
end KahlerRigidity.CheegerColding
