import Applications.ConePotentialVolume
import Applications.ConePotentialScaling

/-!
# Large-scale radial potentials on the original Riemannian manifold
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

open Set Filter Metric MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal

namespace CheegerColding.ConePotential

open GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

variable (M : RicciModel m 0 X)

/-- A radial approximation at scale R. The stated L² bound is an
average of the squared tensor norm. -/
def Radial (p : X) (R δ : ℝ) : Prop :=
  letI := M.charts
  letI := M.smooth
  ∃ u : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u ∧
    (∀ x ∈ ball p (2*R), M.D.laplacian u x = (m:ℝ)+1) ∧
    (∀ x ∈ ball p (2*R), M.g.tangentNorm x (M.D.gradient u x) ≤ gradBound m * R) ∧
    (∀ x ∈ closedBall p R, |u x - (dist p x)^2/2| ≤ δ*R^2) ∧
    MeanBound M.volume (ball p R) (hessianError M.D u) δ ∧
    MeanBound M.volume (ball p R)
      (fun x => (M.g.tangentNorm x (M.D.gradient u x) - dist p x)^2) (R^2*δ)

omit [MetricSpace X] [BorelSpace X] in
private theorem cancel_mass {μ : Measure X} {S : Set X} {f : X → ℝ}
    {a : ℝ} {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ⊤)
    (h : MeanBound (t • μ) S f a) : MeanBound μ S f a := by
  obtain ⟨hi,hm⟩ := h
  rw [IntegrableOn,Measure.restrict_smul,integrable_smul_measure ht ht'] at hi
  rw [Measure.restrict_smul,integral_smul_measure,smul_eq_mul,Measure.real,
    Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,mul_left_comm a] at hm
  exact ⟨hi,le_of_mul_le_mul_left hm (ENNReal.toReal_pos ht ht')⟩

theorem realize {p : X} {r : Ioi (0:ℝ)} {δ : ℝ} (h : AtScale M r p δ) :
    Radial M p r.val δ := by
  let _ := M.charts
  let _ := M.smooth
  have hr : 0 < r.val := r.property
  have hb (s : ℝ) : (letI := M.scaledSpace r; ball p s) = ball p (s*r.val) := by
    ext x
    change @dist X (M.scaledSpace r).toPseudoMetricSpace.toDist x p < s ↔ dist x p < s*r.val
    rw [M.scaled_dist r,div_lt_iff₀ hr]
  obtain ⟨F,hF,hΔ,hg,hv,hm,ht⟩ := h
  refine ⟨restore r.val F,restore_smooth _ hF,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hx' : x ∈ (letI := M.scaledSpace r; ball p 2) := by rwa [hb]
    rw [restore_laplacian M.D hr hF]
    exact (congrArg Neg.neg (hΔ x hx')).trans (neg_neg _)
  · intro x hx
    have hx' : x ∈ (letI := M.scaledSpace r; ball p 2) := by rwa [hb]
    rw [restore_gradient_norm M.D hr hF,mul_comm (gradBound m)]
    exact mul_le_mul_of_nonneg_left (hg x hx') hr.le
  · intro x hx
    have hx' : x ∈ (letI := M.scaledSpace r; closedBall p 1) := by
      change @dist X (M.scaledSpace r).toPseudoMetricSpace.toDist x p ≤ 1
      rwa [M.scaled_dist r,div_le_iff₀ hr,one_mul,← mem_closedBall]
    specialize hv x hx'
    rw [M.scaled_dist r] at hv
    have he : restore r.val F x - (dist p x)^2/2 =
        -(F x - (64^2 - (dist p x/r.val)^2)/2) * r.val^2 := by
      unfold restore
      field_simp
      ring
    rw [he,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg r.val)]
    exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)
  · let c := ENNReal.ofReal (r.val⁻¹)^(m+1)
    have hc : c ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr)).ne'
    have hc' : c ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have he := funext (restore_hessian M.D hr hF)
    rw [he]
    apply cancel_mass hc hc'
    have hm' := hm
    rw [hb,one_mul] at hm'
    unfold c
    rw [← M.rescale_volume r]
    exact hm'
  · let c := ENNReal.ofReal (r.val⁻¹)^(m+1)
    have hc : c ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr)).ne'
    have hc' : c ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    apply cancel_mass hc hc'
    rw [hb,one_mul] at ht
    unfold c
    rw [← M.rescale_volume r]
    have hh := ht.mul (sq_nonneg r.val)
    let G := rescaledMetric M.g (r.val⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2)
    let D' := rescaledMetric_connection M.g M.D (r.val⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2)
    have he : (fun x => (M.g.tangentNorm x (M.D.gradient (restore r.val F) x) - dist p x)^2) =
        fun x => r.val^2 * (G.tangentNorm x (D'.gradient F x) - dist p x / r.val)^2 := by
      funext x
      rw [restore_gradient_norm M.D hr hF,← mul_pow,mul_sub,mul_div_cancel₀ _ hr.ne']
    rw [he]
    simp_rw [M.scaled_dist r] at hh
    exact hh


/-- No subsequence or smoothness assumption on a blow-down is needed. -/
theorem eventually_radial (hm : 0 < m) {p : X}
    (hc : 0 < BlowDown.asymptoticRatio M p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, Radial M p R δ := by
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose r hr hb using fun i : ℕ => hn ((i:ℝ)+1)
  let s : ℕ → Ioi (0:ℝ) := fun i => ⟨r i,lt_of_lt_of_le (by positivity) (hr i)⟩
  have ht : Tendsto (fun i => (s i).val) atTop atTop := by
    refine tendsto_atTop_mono (fun i => (le_add_of_nonneg_right zero_le_one).trans (hr i)) ?_
    exact tendsto_natCast_atTop_atTop
  obtain ⟨i,hi⟩ := (along_scales M hm hc hδ ht).exists
  exact hb i (realize M hi)

end CheegerColding.ConePotential
