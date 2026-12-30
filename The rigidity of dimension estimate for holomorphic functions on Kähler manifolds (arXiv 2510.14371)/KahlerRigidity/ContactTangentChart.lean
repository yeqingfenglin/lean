import KahlerRigidity.NullTangent
import KahlerRigidity.RadialContact

/-! # Sharp power bounds in a single local orthonormal exponential chart -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter PoincareMT PoincareMT.RiemannianMetric PoincareMT.CoordinateExponential
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n d : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "T" => TangentSpace (𝓡 m)
local notation "I₀" => 𝓡 m
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Cₙ" => (Fin n → ℂ)

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace ContactFrame

variable [ConnectedSpace X]

/-- A single chart suffices for all small radii. Its inverse radius
dominates distance on the whole target and realizes distance for a
suitable preimage of each nearby point. -/
theorem chart (D : LeviCivitaData g) (hc : MetricComplete g)
    (hd : ∀ y z, dist y z = (g.edist y z).toReal) (p : X) :
    ∃ (B : OpenPartialHomeomorph E X) (R : ℝ), 0 < R ∧ (0 : E) ∈ B.source ∧ B 0 = p ∧
      ContMDiffOn I₀ I₀ ∞ B B.source ∧ ContMDiffOn I₀ I₀ ∞ B.symm B.target ∧
      (∀ v ∈ B.source, ∀ a : E,
        g.inner (B v) (mfderiv I₀ I₀ B v v) (mfderiv I₀ I₀ B v a) = inner ℝ v a) ∧
      (∀ y ∈ B.target, dist p y ≤ ‖B.symm y‖) ∧
      ∀ x, dist p x < R → ∃ v ∈ B.source, B v = x ∧ dist p x = ‖v‖ := by
  obtain ⟨L, e, hL, he, he0, hed, hrad⟩ :=
    g.exists_orthonormal_radial_exponential_of_metricComplete hc p zero_lt_one
  have ho := he.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hn := g.pullbackCoefficients_zero_of_orthonormal p ho he0 hed hL
  have hi := isInvertible_mfderiv_zero_of_chart_derivative
    (ho.mdifferentiableAt (by simp)) he0 hed
  obtain ⟨B, h0, hsub, heB, hB, hBi⟩ := exists_smooth_inverse_branch Metric.isOpen_ball he
    (Metric.mem_ball_self zero_lt_one) hi
  obtain ⟨R, hR, hRB⟩ := Metric.mem_nhds_iff.mp (B.open_source.mem_nhds h0)
  refine ⟨B,min R 1,lt_min hR zero_lt_one,h0,(heB h0).symm.trans he0,hB,hBi,?_,?_,?_⟩
  · intro v hv
    have heq : e =ᶠ[𝓝 v] B := Filter.eventuallyEq_of_mem (B.open_source.mem_nhds hv) heB
    have hg := g.radial_gauss_identity D he hn (fun z hz => (hrad z hz).1) v (hsub hv)
    rw [heq.mfderiv_eq, heq.self_of_nhds] at hg
    exact hg
  · intro y hy
    have hh := ((hrad _ (hsub (B.map_target hy))).2 1 (by simp)).2
    rw [one_smul, heB (B.map_target hy), B.right_inv hy,
      ENNReal.ofReal_one, mul_one] at hh
    rw [hd]
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  · intro x hsmall
    have hcov := Poincare.VolumeComparison.image_localMinimizingSet_eq_ball g p zero_lt_one
      (g.isCompact_closure_ball_of_metricComplete hc p 1) L e hL he0 hed
      (fun v hv => (hrad v hv).1)
    have hx : x ∈ g.ball p 1 := by
      change g.edist p x < ENNReal.ofReal 1
      rw [ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top p x), ← hd]
      exact hsmall.trans_le (min_le_right _ _)
    rw [← hcov] at hx
    obtain ⟨v, ⟨_, hvmin⟩, hx⟩ := hx
    change g.edist p (e v) = ENNReal.ofReal ‖v‖ at hvmin
    have hvnorm : dist p x = ‖v‖ := by
      rw [hd, ← hx, hvmin, ENNReal.toReal_ofReal (norm_nonneg _)]
    have hvB : v ∈ B.source := hRB (by
      rw [Metric.mem_ball, dist_zero_right, ← hvnorm]
      exact hsmall.trans_le (min_le_left _ _))
    exact ⟨v,hvB,(heB hvB).symm.trans hx,hvnorm⟩

omit [ConnectedSpace X] in
/-- The contact gradient at a near-pole maximizer is the radial vector
multiplied by the inverse squared radius. -/
theorem gradient (D : LeviCivitaData g) {p : X}
    {B : OpenPartialHomeomorph E X}
    (hB : ContMDiffOn I₀ I₀ ∞ B B.source) (hBi : ContMDiffOn I₀ I₀ ∞ B.symm B.target)
    (hg : ∀ v ∈ B.source, ∀ a : E,
      g.inner (B v) (mfderiv I₀ I₀ B v v) (mfderiv I₀ I₀ B v a) = inner ℝ v a)
    (hmajor : ∀ y ∈ B.target, dist p y ≤ ‖B.symm y‖)
    {f : X → ℂ} {C : ℝ} (hf : ContMDiff I₀ 𝓘(ℝ,ℂ) ∞ f)
    (hpos : 1 ≤ d) (hC : 0 < C)
    (hbound : ∀ y, ‖f y‖ ≤ C * dist p y ^ d)
    {v : E} (hv : v ∈ B.source) (hv0 : v ≠ 0) (hdist : dist p (B v) = ‖v‖)
    (heq : ‖f (B v)‖ = C * dist p (B v) ^ d) :
    D.gradient (fun y => (2 * (d : ℝ))⁻¹ *
      (Real.log (‖f y‖ ^ 2) - Real.log (C ^ 2))) (B v) =
      ‖v‖⁻¹ • mfderiv I₀ I₀ B v (‖v‖⁻¹ • v) := by
  let F := fun y => (2 * (d : ℝ))⁻¹ *
      (Real.log (‖f y‖ ^ 2) - Real.log (C ^ 2))
  let ρ := fun y => ‖B.symm y‖
  have hpx : 0 < dist p (B v) := (norm_pos_iff.mpr hv0).trans_eq hdist.symm
  have hfn : 0 < ‖f (B v)‖ := by rw [heq]; positivity
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr hpos
  have h0 : ρ (B v) = dist p (B v) := by simp [ρ,B.left_inv hv,hdist]
  have hb := B.map_source hv
  have hρ : SmoothGerm m ρ (B v) := by
    have hc := (B.symm.continuousAt hb).norm
    filter_upwards [B.open_target.mem_nhds hb, hc.eventually (lt_mem_nhds
      (show 0 < ‖B.symm (B v)‖ by rw [B.left_inv hv]; exact norm_pos_iff.mpr hv0))] with y hy hpos
    exact smooth_inverse_branch_radius B hBi hy (norm_pos_iff.mp hpos)
  have hlog : SmoothGerm m (Real.log ∘ ρ) (B v) := by
    filter_upwards [hρ,hρ.self_of_nhds.continuousAt.eventually
      (lt_mem_nhds (show 0 < ρ (B v) by rwa [h0]))] with y hy h
    exact (Real.contDiffAt_log.mpr (show 0 < ρ y from h).ne').comp_contMDiffAt hy
  have hF : SmoothGerm m F (B v) := by
    have hn : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (fun y => ‖f y‖ ^ 2) := by
      obtain ⟨hu,hv⟩ := smooth_parts_on (U := Set.univ) hf.contMDiffOn
      apply contMDiffOn_univ.mp
      simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      exact (hu.mul hu).add (hv.mul hv)
    filter_upwards [hf.continuous.norm.continuousAt.eventually (lt_mem_nhds hfn)] with y hy
    exact contMDiffAt_const.mul
      (((Real.contDiffAt_log.mpr (sq_pos_of_pos (show 0 < ‖f y‖ from hy)).ne').comp_contMDiffAt
        (f := fun t => ‖f t‖ ^ 2) (hn y)).sub contMDiffAt_const)
  have hm : IsLocalMax (fun y => F y - (Real.log ∘ ρ) y) (B v) := by
    have hdist' : ContinuousAt (fun y => dist p y) (B v) :=
      continuousAt_const.dist continuousAt_id
    filter_upwards [hf.continuous.norm.continuousAt.eventually (lt_mem_nhds hfn),
      hdist'.eventually (lt_mem_nhds hpx),B.open_target.mem_nhds hb] with y hy hp hyB
    have hp' : 0 < dist p y := hp
    have ht := Real.log_le_log hy (hbound y)
    rw [Real.log_mul hC.ne' (pow_pos hp' d).ne',Real.log_pow] at ht
    have hl : Real.log (dist p y) ≤ Real.log (ρ y) := Real.log_le_log hp' (hmajor y hyB)
    simp only [F,Function.comp_apply,h0,heq,Real.log_mul hC.ne' (pow_pos hpx d).ne',
      Real.log_pow,Nat.cast_ofNat]
    field_simp
    nlinarith only [ht,mul_le_mul_of_nonneg_left hl hd.le]
  have hh := (smooth_contact D hF hlog hm).1
  rw [D.gradient_comp (hρ.self_of_nhds.mdifferentiableAt (by simp))
    (Real.differentiableAt_log (show 0 < ρ (B v) by rwa [h0]).ne'),
    Real.deriv_log,h0,hdist,D.gradient_radial_coordinate B hB hBi hv hv0 (hg v hv)] at hh
  exact hh

end ContactFrame

end KahlerRigidity.Liu.ParallelComplexStructure
