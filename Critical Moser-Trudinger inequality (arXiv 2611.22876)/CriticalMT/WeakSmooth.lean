import CriticalMT.MeanField
import CriticalMT.GibbsTail

/-!
# From the smooth equation to the finite-energy equation

The real-coordinate equation uses normalized volume. Pushing its right-hand
side to the complex ball produces the normalization factor n! / πⁿ, which
also occurs in the partition function and hence cancels.
-/

set_option autoImplicit false
open Filter MeasureTheory Metric Set
open scoped Topology ENNReal ComplexOrder ContDiff
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsSmoothPshOn isSmoothPshOn_of_psh)
noncomputable section
namespace CriticalMT.Weak

variable {n : ℕ} {Λ : ℝ} {u : E n → ℝ}

private theorem map_gibbs (u : E n → ℝ) {a : ℝ} (ha : 0 < a) :
    Measure.map (complexCoordinates n)
      (((volume0 n).restrict (unitBall n)).withDensity
        (fun x => ENNReal.ofReal (a * Real.exp (-u x)))) =
    rhs (realModelPotential u) (((n.factorial : ℝ) / Real.pi^n) * a) := by
  let W := (n.factorial : ℝ) / Real.pi^n
  have hW : 0 < W := by unfold W; positivity
  ext S hS
  let F := fun z => ENNReal.ofReal (W*a) * EReal.exp (-realModelPotential u z)
  have hmap := (((complexCoordinates_measurePreserving n).restrict_preimage
    (complexUnitBall n).isOpen.measurableSet).restrict_preimage hS).lintegral_comp_emb
      (complexCoordinates n).toMeasurableEquiv.measurableEmbedding F
  rw [preimage_complexUnitBall] at hmap
  rw [Measure.map_apply (complexCoordinates n).continuous.measurable hS,
    withDensity_apply _ (hS.preimage (complexCoordinates n).continuous.measurable),
    rhs, withDensity_apply _ hS, volume0, Measure.restrict_smul, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine Eq.trans ?_ hmap
  apply lintegral_congr
  intro x
  simp only [F,realModelPotential,LinearIsometryEquiv.symm_apply_apply,← EReal.coe_neg,
    EReal.exp_coe, ENNReal.ofReal_mul ha.le, ENNReal.ofReal_mul hW.le, mul_assoc]
  rfl

/-- The two partition functions differ by the inverse Euclidean ball volume. -/
theorem partition_eq (h : MeanField.Solution Λ u) :
    MeanField.Z u = ((n.factorial : ℝ) / Real.pi^n) *
      (∫⁻ z in (complexUnitBall n : Set (ComplexModel n)),
        EReal.exp (-realModelPotential u z)).toReal := by
  have hz : 0 < MeanField.Z u := by
    by_contra! he
    exact h.2.1.not_ge (div_nonpos_of_nonneg_of_nonpos
      (div_nonneg h.1.le (by positivity)) he)
  have hi : IntegrableOn (fun x => Real.exp (-u x)) (unitBall n) (volume0 n) :=
    Integrable.of_integral_ne_zero hz.ne'
  have he : meanExp (realModelPotential u) = ENNReal.ofReal (MeanField.Z u) := by
    rw [meanExp_eq,exponentialIntegral, MeanField.Z,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet :
      MeasurableSet (unitBall n))] with x hx
    simp only [finiteEnergyWeight,if_pos hx,ENNReal.rpow_one,realModelPotential,
      LinearIsometryEquiv.symm_apply_apply,expNeg_coe]
  have hreal := congrArg ENNReal.toReal he.symm
  rwa [meanExp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hz.le,
    ENNReal.toReal_ofReal (by positivity)] at hreal

/-- A smooth solution with mass Λ gives a finite-energy solution of the
normalized weak Monge–Ampère equation on the complex ball. -/
theorem smooth_to_weak (hn : 0 < n) (h : MeanField.Solution Λ u) :
    ∃ hv : IsE1 (complexUnitBall n) (realModelPotential u),
      domainMA hv = rhs (realModelPotential u)
        (Λ / (2 * Real.pi)^n / (∫⁻ z in (complexUnitBall n : Set (ComplexModel n)),
          EReal.exp (-realModelPotential u z)).toReal) := by
  have hs := h.2
  have hE := isE0_onBall_of_smooth_real_model hs.2.1
    (fun x hx => (hs.2.2.1 x hx).posSemidef) hs.2.2.2.2
  refine ⟨hE.isE1,?_⟩
  let e := complexCoordinates n
  have hC : ContDiffOn ℝ ∞ (u ∘ e.symm) (complexUnitBall n) := by
    obtain ⟨U,_,hBU,hU⟩ := hs.2.1
    apply hU.comp e.symm.toContinuousLinearEquiv.contDiff.contDiffOn
    intro z hz
    apply hBU
    apply ball_subset_closedBall
    change dist (e.symm z) 0 < 1
    rw [dist_zero_right,e.symm.norm_map]
    exact mem_ball_zero_iff.mp hz
  have hP : IsSmoothPshOn (complexUnitBall n) (u ∘ e.symm) :=
    isSmoothPshOn_of_psh hC hE.psh
  have hM : topMeasure hE.locallyBoundedPsh =
      Measure.map e ((d0TopMeasure u).restrict (unitBall n)) :=
    topMeasure_eq_map_d0TopMeasure_unitBall hP
  refine (domainMA_eq_topMeasure hn (r₀ := 1) (by exact Subset.rfl) hE).trans (hM.trans ?_)
  rw [hs.d0TopMeasure_eq]
  refine (map_gibbs u hs.1).trans ?_
  apply congrArg (rhs (realModelPotential u))
  rw [partition_eq h,div_mul_eq_div_div,← mul_div_assoc]
  have hW : (n.factorial : ℝ) / Real.pi^n ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hW]

/-- Explicit weak solutions for every positive subcritical mass, including
complex dimension one. -/
theorem explicit_weak_solution (hn : 0 < n) (hΛ : 0 < Λ) (hlt : Λ < MeanField.criticalMass n) :
    let v := realModelPotential (radialPotential n (MeanField.parameter n Λ))
    ∃ hv : IsE1 (complexUnitBall n) v, domainMA hv = rhs v
      (Λ / (2 * Real.pi)^n / (∫⁻ z in (complexUnitBall n : Set (ComplexModel n)),
        EReal.exp (-v z)).toReal) :=
  smooth_to_weak hn (MeanField.explicit_solution hn hΛ hlt)

end CriticalMT.Weak
