import CheegerColding.ConeVelocity
import CheegerColding.SpokeChoice

/-!
# A quantitative cosine formula along a good radius

Integrate the first variation on the truncated radius only. The radial
velocity penalty is common to all the auxiliary points. No lower bound
on the lengths of the joining segments is required.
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
  {o z y : X} {γ : ℝ → X} {s τ : ℝ} {G : X → ℝ≥0∞}

omit [ConnectedSpace X] in
theorem SmoothSegment.radial_integrable (h : SmoothSegment g o z γ) (hs : 0 < s)
    (hG : Measurable G) (hsmall : (∫⁻ t in Ioo s 1, G (γ t)) < ENNReal.ofReal (τ^2)) :
    IntegrableOn (fun t => (G (γ t)).toReal) (Ioo s 1) ∧
    (∫ t in Ioo s 1, (G (γ t)).toReal) ≤ τ^2 ∧
    ∀ᵐ t ∂volume.restrict (Ioo s 1), G (γ t) ≠ ⊤ := by
  have hm : AEMeasurable (fun t => G (γ t)) (volume.restrict (Ioo s 1)) :=
    hG.comp_aemeasurable ((h.geodesic.contMDiffOn.continuousOn.mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hs.le))).aemeasurable measurableSet_Ioo)
  have ht := (hsmall.trans_le le_top).ne
  have hfin := ae_lt_top' hm ht
  refine ⟨integrable_toReal_of_lintegral_ne_top hm ht,?_,hfin.mono fun _ hh => hh.ne⟩
  rw [integral_toReal hm hfin]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall.le).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg _))

set_option maxHeartbeats 720000 in
theorem SmoothSegment.cosine_estimate (h : SmoothSegment g o z γ)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {D : LeviCivitaData g} {R ε : ℝ} {F : X → ℝ} (hF : TorsionTest D o R ε F)
    (hs : 0 < s) (hs' : s ≤ 1) (hτ : 0 < τ) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ t ∈ Ioo s 1, dist y (γ t) ≤ L)
    (hG : Measurable G) (hsmall : (∫⁻ t in Ioo s 1, G (γ t)) < ENNReal.ofReal (τ^2))
    (ho : ∀ x, G x ≠ ⊤ →
      MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) (fun w => (g.edist o w).toReal) x ∧
      torsionDefect D o R ε F x ≤ (G x).toReal)
    (hsp : SpokeCost g (fun x => ENNReal.ofReal (coneError D o R F x)) y (τ^2) G) :
    s * |dist y (γ s) ^ 2 - coneChord s (dist o z) (dist o y) (dist y z)| ≤
      (2*L+5+L^4)*τ := by
  let r := fun t => (g.edist y (γ t)).toReal
  have hr (t) : r t = dist y (γ t) := (hd _ _).symm
  have hy : (F y - (R^2-dist o y ^ 2)/2)^2 ≤ τ^2 :=
    (le_add_of_nonneg_right (coneHessianSq_nonneg D F y)).trans
      ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hsp.endpoint)
  obtain ⟨hi,hint,hfin⟩ := h.radial_integrable hs hG hsmall
  rw [← hr s,show dist y z = r 1 by rw [hr,h.finish]]
  apply cone_integral_bound hs hs' hτ hL (h.radial_ac hd hs hs' y) hi hint
  filter_upwards [hfin,ae_restrict_mem measurableSet_Ioo] with t ht ht'
  have ht₀ : t ∈ Ioo (0:ℝ) 1 := ⟨hs.trans ht'.1,ht'.2⟩
  have ht₁ := Ioo_subset_Icc_self ht₀
  have hreg := hsp.regular (γ t) ht
  have hvel := (h.cone_velocity hd hF t ht₀ (ho _ ht).1 hreg).trans (ho _ ht).2
  have htay := hreg.cone_taylor (o := o) (R := R) D hc hd hF.smooth (ne_top_of_le_ne_top ht (hsp.joined _))
  have htay' := htay.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ht
    (hsp.joined (γ t))) (by positivity))
  have hw := ENNReal.toReal_mono ht (hsp.value (γ t))
  rw [ENNReal.toReal_ofReal (coneError_nonneg D o R F _)] at hw
  have hw' := (le_add_of_nonneg_right (coneHessianSq_nonneg D F (γ t))).trans hw
  rw [(h.legs t ht₁).1] at hw'
  have hdr : HasDerivAt r (deriv r t) t :=
    (h.chain_deriv ht₁ hreg.2).differentiableAt.hasDerivAt
  have he := coneRemainder_deriv (dist o z) (dist o y) ht₀.1 hdr
  rw [hr] at he
  exact cone_derivative_bound hs ht'.1.le hτ dist_nonneg (hl t ht')
    ENNReal.toReal_nonneg he hvel htay' hw' hy

end CheegerColding