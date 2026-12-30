import Applications.ConeFrameBall
import Applications.ConeFrameGradient
import CheegerColding.SlopeEstimate

/-!
# Mean orthogonality to the radial direction

Near the smaller center the initial coordinates have small increments.
The radial remainder estimate transports from the original center
and controls the mixed Gram entries.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {q x : X} {R δ ε s a c : ℝ} {u : X → ℝ} {b : Fin k → X → ℝ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "E" => EuclideanSpace ℝ (Fin (m+1))



open GradientEstimate RiemannianMetric

theorem Sharp.grad_le (hu : Sharp K q R δ u) (hR : 0 < R) (ha : 0 < a)
    (hδ : δ ≤ a^2) {y : X} (hy : y ∈ ball q R) :
    g.tangentNorm y (D.gradient u y) ≤ dist q y + 2*a*R := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(hu.gradient y hy).trans ?_⟩
  have h := (abs_le.mp (hu.value y hy)).2
  have ht := mul_le_mul_of_nonneg_right hδ (sq_nonneg R)
  nlinarith [show 0 ≤ dist q y * (a*R) by positivity,sq_nonneg (a*R)]

variable [ConnectedSpace X]

theorem Frame.difference (h : Frame D q R δ b) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (i : Fin k) (x y : X) (hs : dist q x + dist x y < R) :
    |b i x - b i y| ≤ 2 * dist x y := by
  obtain ⟨γ,hγ⟩ := smoothSegment_of_complete hc hd x y
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ ball q R := by
    have he : dist x (γ t) ≤ dist x y := by
      rw [(hγ.legs t ht).1]
      exact mul_le_of_le_one_left dist_nonneg ht.2
    rw [mem_ball,dist_comm]
    exact (dist_triangle _ _ _).trans_lt (lt_of_le_of_lt (add_le_add_right he _) hs)
  have hD (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ (b i ∘ γ) t :=
    (hγ.chain_deriv ht ((h.smooth i _).mdifferentiableAt (by simp))).differentiableAt
  have hh := unit_interval_bound (show 0 ≤ 2*dist x y by positivity)
    (G := fun _ => 1) continuousOn_const (fun _ => zero_le_one) hD (by
      intro t ht
      rw [mul_one]
      exact (hγ.velocity_le D (h.smooth i) ht).trans
        (mul_le_mul_of_nonneg_right (h.gradient i _ (hb t ht)) dist_nonneg))
  rw [abs_sub_comm]
  simpa [hγ.start,hγ.finish,Real.volume_Ioo] using hh

theorem Frame.remainder_mean (h : Frame D q R δ b) (hu : Sharp K q R δ u)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hR : 0 < R) (hδ : δ ≤ 1) {t : ℝ} (ht : 0 < t) (hdt : 16 * δ ≤ t^2) (i : Fin k) :
    MeanBound g.volumeMeasure (ball q R)
      (fun y => g.tangentNorm y (D.gradient (radialRemainder D q u (b i)) y)) t := by
  let _ := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  let f := radialRemainder D q u (b i)
  have hf : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ f := remainder_smooth D _ hu.smooth (h.smooth i)
  have hI : IntegrableOn (fun y => g.tangentNorm y (D.gradient f y)) (ball q R) g.volumeMeasure :=
    integrable_ball_of_continuous (g.continuous_tangentNorm_gradient hf) _ _
  have hb := ((h.hessianMean i).mul (show 0 ≤ 8*R^2 by positivity)).add
    (hu.hessianMean.mul (show (0:ℝ) ≤ 8 by norm_num))
  have hw := ((hb.add (MeanBound.const
    (KahlerRigidity.CheegerColding.volume_ball_ne_top hc hd q _ hR) (t^2))).mul
    (show 0 ≤ (2*t)⁻¹ by positivity))
  apply (hw.mono measurableSet_ball hI _).weaken
  · rw [inv_mul_le_iff₀ (by positivity),show 8*R^2 * (δ/R^2) = 8*δ by field_simp]
    linarith
  intro y hy
  have hr := (mem_ball.mp hy).le
  rw [dist_comm] at hr
  have hU : energy D u y ≤ 4*R^2 := by
    have ha := (abs_le.mp (hu.value y hy)).2
    have hn := pow_le_pow_left₀ dist_nonneg hr 2
    unfold energy
    nlinarith [hu.gradient y hy,mul_le_mul_of_nonneg_right hδ (sq_nonneg R)]
  have hB : energy D (b i) y ≤ 4 := by
    rw [← gradNorm_sq]
    exact (pow_le_pow_left₀ (show 0 ≤ g.tangentNorm y (D.gradient (b i) y) from
      Real.sqrt_nonneg _) (h.gradient i y hy) 2).trans_eq (by norm_num)
  have he := remainder_energy D q hu.smooth (h.smooth i) y
  rw [le_inv_mul_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hU (hessianSq_nonneg D (b i) y)
  have h₂ := mul_le_mul_of_nonneg_right hB (hessianError_nonneg D u y)
  unfold f
  nlinarith only [h₁,h₂,he,sq_nonneg
    (g.tangentNorm y (D.gradient (radialRemainder D q u (b i)) y)-t)]

theorem Frame.radial_mean (h : Frame D q R δ b) (hu : Sharp K q R δ u)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hr : ∀ x v, 0 ≤ D.ricci x v v)
    (hR : 0 < R) (hc' : 0 < c) (hca : c ≤ a) (ha : a ≤ 1/12)
    (hδ : δ ≤ a^2) {t : ℝ} (ht : 0 < t) (hdt : 16*δ ≤ t^2)
    (hta : (2:ℝ)^(m+1) * t * (frameCost m c)^2 ≤ a)
    (hx : dist q x ≤ R/4) (hs : c*R ≤ s) (hs' : s ≤ a*R)
    (i : Fin k) (hi : |b i x - b i q| ≤ δ*R) :
    MeanBound g.volumeMeasure (ball x s) (fun y => |radialAction D u (b i) y|) (12*a*R) := by
  let _ := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  have h₁ := hc'.trans_le hca
  have h₂ : a*R ≤ R/12 := by nlinarith
  have h₃ : δ ≤ a := by nlinarith
  have hg := h.remainder_mean K hu hc hd hR (by linarith) ht hdt i
  have hw (y) (hy : y ∈ ball q (c*R)) :
      |radialRemainder D q u (b i) y| ≤ 8*a*R := by
    have hy' : dist q y ≤ a*R := by
      rw [dist_comm]
      exact (mem_ball.mp hy).le.trans (mul_le_mul_of_nonneg_right hca hR.le)
    have hyR : y ∈ ball q R := mem_ball.mpr (by rw [dist_comm]; linarith)
    have hh : |radialAction D u (b i) y| ≤ 2*(dist q y + 2*a*R) := by
      let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
      exact (abs_real_inner_le_norm (D.gradient (b i) y) (D.gradient u y)).trans
        (mul_le_mul (h.gradient i y hyR) (hu.grad_le K hR h₁ hδ hyR)
          (norm_nonneg _) (by norm_num))
    have h' := h.difference hc hd i q y (by rw [dist_self]; linarith)
    rw [abs_sub_comm] at h'
    exact (abs_sub _ _).trans (by linarith)
  have hp := radial_oscillation D hc hd hr hR hc' hx hs (hs'.trans h₂)
    (remainder_smooth D q hu.smooth (h.smooth i)) ht.le hg hw
  have hfin := KahlerRigidity.CheegerColding.volume_ball_ne_top hc hd x s
    ((mul_pos hc' hR).trans_le hs)
  have hi' := integrable_ball_of_continuous (ν := g.volumeMeasure)
    (radialAction_smooth D hu.smooth (h.smooth i)).continuous.abs x s
  apply ((hp.add (MeanBound.const hfin (3*a*R))).mono measurableSet_ball hi' _).weaken
  · linarith only [mul_le_mul_of_nonneg_left hta hR.le]
  intro y hy
  have hy' : dist x y ≤ a*R := by rw [dist_comm]; exact (mem_ball.mp hy).le.trans hs'
  have hl := h.difference hc hd i x y (by linarith)
  have h' := abs_sub_le (b i y) (b i x) (b i q)
  rw [abs_sub_comm (b i y) (b i x)] at h'
  have h₂' : |b i y - b i q| ≤ 3*a*R := by
    linarith [mul_le_mul_of_nonneg_right h₃ hR.le]
  unfold radialRemainder
  have hh := abs_sub_le (radialAction D u (b i) y) (b i y-b i q) 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans (add_le_add_right h₂' _)

end CheegerColding.ConePotential
