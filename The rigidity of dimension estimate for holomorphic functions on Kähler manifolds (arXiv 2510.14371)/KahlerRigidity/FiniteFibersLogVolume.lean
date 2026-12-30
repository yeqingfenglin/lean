import KahlerRigidity.JacobianRank
import KahlerRigidity.FiniteFibersWeightedMass

/-!
# An unconditional logarithmic lower volume bound

A tuple regular at the center has positive projective mass on a unit
ball. Iteration of the mixed mass estimate and Bishop comparison
therefore force the ball volume to grow at least as fast as
`r^(2*n) / (1 + log r)^n`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

open Set Filter MeasureTheory PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

open CheegerColding UniformWeight Jacobian

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

omit [ConnectedSpace X] [BorelSpace X] in
private theorem log_bound {μ : Measure X} (hbg : BishopGromov μ n p)
    {a C : ℝ} (ha' : 0 < a) (hC : 0 ≤ C)
    (hv : ∀ k : ℕ, a ≤ C * (((k:ℝ)+1)/(6^k)^2)^n * (μ (ball p (6^(k+n+1)))).toReal) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r →
      c * r^(2*n) ≤ (1 + Real.log r)^n * (μ (ball p r)).toReal := by
  have hC' : 0 < C := hC.lt_of_ne (by
    intro he
    have h₀ := hv 0
    rw [← he,zero_mul,zero_mul] at h₀
    exact ha'.not_ge h₀)
  have h₆ := Real.log_pos (by norm_num : (1:ℝ)<6)
  let L := 1 + (Real.log 6)⁻¹
  have hL : 0 < L := by unfold L; positivity
  have hc₀ : 0 < C * ((6:ℝ)^(n+1))^(2*n) * L^n :=
    mul_pos (mul_pos hC' (by positivity)) (pow_pos hL _)
  refine ⟨_,div_pos ha' hc₀,fun r hr => ?_⟩
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hr (by norm_num : (1:ℝ)<6)
  have hkr : r ≤ 6^(k+n+1) :=
    hk'.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) (by omega))
  have hratio := hbg (show r ∈ Set.Ioi 0 from by change 0<r; linarith)
    (show 6^(k+n+1) ∈ Set.Ioi 0 from by change 0 < (6:ℝ)^(k+n+1); positivity) hkr
  have hlog := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at hlog
  have hlr := Real.log_nonneg hr
  have hkL : (k:ℝ)+1 ≤ L * (1 + Real.log r) := by
    have hh' : (k:ℝ) ≤ (Real.log 6)⁻¹ * Real.log r := by
      rw [inv_mul_eq_div,le_div_iff₀ h₆]
      exact hlog
    unfold L
    linarith [inv_pos.mpr h₆]
  have hrp : 0 < r := by linarith
  rw [← le_div_iff₀ (by positivity : 0 < r^(2*n)), div_le_iff₀ (by positivity)]
  refine (hv k).trans ?_
  let c := C * (6^(n+1))^(2*n)
  have hc' : 0 < c := by unfold c; positivity
  calc
    _ = c * ((k:ℝ)+1)^n * volumeRatio μ n p (6^(k+n+1)) := by
      unfold c volumeRatio
      rw [show k+n+1=k+(n+1) by omega,pow_add,mul_pow,pow_mul _ 2 n,div_pow]
      field_simp
      rw [pow_mul, mul_comm]
    _ ≤ c * (L * (1+Real.log r))^n * volumeRatio μ n p r :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkL n) hc'.le)
        hratio (volumeRatio_nonneg _ _ _ (by positivity)) (by positivity)
    _ = _ := by unfold c volumeRatio; rw [mul_pow]; ring


theorem log_volume_of_regular_tuple (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hr : ∀ x v, 0 ≤ D.ricci x v v) {F : X → Fin n → ℂ} (hf : HolomorphicTuple K F)
    (he : ∀ i, HasGrowth p d (fun y => F y i)) (hp : Nondegenerate (m+1) F p) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r →
      c * r^(2*n) ≤ (1 + Real.log r)^n * (g.volumeMeasure (ball p r)).toReal := by
  let _ := proper_of_complete hc hd
  let _ := g.volumeMeasure_isOpenPosMeasure
  let _ := g.volumeMeasure_isLocallyFinite
  have hj : 0 < jacSq D F p := (jacSq_pos_iff_rank K hf hdim p).mpr hp
  rw [← complexVolume_sq K hf] at hj
  have hj' : weightedVolume D F p ≠ 0 :=
    mul_ne_zero (inv_ne_zero (sq_pos_of_pos (targetHeight_pos _)).ne') (by
      intro h; rw [h] at hj; norm_num at hj)
  let u := weightedVolume D F
  let a := ∫ y in ball p 1, u y ∂g.volumeMeasure
  have hu : Continuous u := weightedVolume_continuous K hf
  have hi (r : ℝ) : IntegrableOn u (ball p r) g.volumeMeasure :=
    (hu.continuousOn.integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  have ha' : 0 < a := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall (weightedVolume_nonneg K hf)) (hi 1)).mpr
    exact ((hu.isOpen_support).inter isOpen_ball).measure_pos _ ⟨p,hj',mem_ball_self zero_lt_one⟩
  obtain ⟨C,hC,h⟩ := weighted_mass K hc hd hf he
  have hv (k : ℕ) : a ≤ C * (((k:ℝ)+1)/(6^k)^2)^n *
      (g.volumeMeasure (ball p (6^(k+n+1)))).toReal :=
    (setIntegral_mono_set (hi _) (Eventually.of_forall (weightedVolume_nonneg K hf))
      (Eventually.of_forall (ball_subset_ball (one_le_pow₀ (by norm_num))))).trans (h k)
  exact log_bound ((measureContraction_of_ricci D (by omega) hdim hc hd hr).bishopGromov
    (volume_ball_ne_top hc hd) p) ha' hC hv

end KahlerRigidity.Liu.ParallelComplexStructure
