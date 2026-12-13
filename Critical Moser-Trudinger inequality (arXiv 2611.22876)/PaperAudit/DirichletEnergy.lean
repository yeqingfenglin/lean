import CriticalMT.LogEndpoint
import CriticalMT.Paper
import KEBall.BrezisMerleDiscMass
import KEBall.MoserTrudingerSmoothGibbsExtension

/-!
# The Dirichlet normalization of the logarithmic inequality on the disc

The integration by parts uses the divergence of the potential times its
gradient. The gradient calculation adapts BrezisMerleGreen and
DirichletFirstJetEnergy in HongyuChern/KE-ball-symmetry-lean (Apache 2.0).
All integrals below use the normalized ball volume.
-/

set_option autoImplicit false
open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Gradient Laplacian Topology
open KEBall KEBall.BedfordTaylor KEBall.BrezisMerle KEBall.Cegrell KEBall.MoserTrudinger CriticalMT
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (isSmoothPshOn_of_psh)

namespace PaperAudit

private theorem divergence_gradient_at {n : ℕ} {u : E n → ℝ} {x : E n}
    (hu : ContDiffAt ℝ ∞ u x) : euclideanDivergence (∇ u) x = Δ u x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun _ _)]
  unfold euclideanDivergence
  apply Finset.sum_congr rfl
  intro i _
  let e := EuclideanSpace.basisFun (Fin (2 * n)) ℝ i
  have hc (y : E n) : (∇ u y) i = fderiv ℝ u y e := by
    rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left]
  simp only [hc, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_clm_apply ((hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    (differentiableAt_const e)]
  simp [e, ContinuousLinearMap.flip_apply]

/-- Green's energy identity on the ball with zero boundary trace.
No sign or subharmonicity condition is required. -/
theorem green_energy {n : ℕ} (hn : 0 < n) {u : E n → ℝ}
    (hu : SmoothNear (closedUnitBall n) u)
    (hz : ∀ x ∈ unitSphere n, u x = 0) :
    (∫ x in unitBall n, -u x * Δ u x ∂volume0 n) =
      ∫ x in unitBall n, ‖∇ u x‖ ^ 2 ∂volume0 n := by
  obtain ⟨v, hv, he⟩ := exists_global_contDiff_of_smoothNear hu
  have hvz (x : E n) (hx : x ∈ unitSphere n) : v x = 0 :=
    (he x (sphere_subset_closedBall hx)).self_of_nhds.trans (hz x hx)
  have hg : ContDiff ℝ ∞ (∇ v) :=
    (toDual ℝ (E n)).symm.toContinuousLinearEquiv.contDiff.comp
      (hv.fderiv_right (m := ∞) (by simp))
  let V (x : E n) := v x • ∇ v x
  have hV : ContDiff ℝ ∞ V := hv.smul hg
  have hd (x : E n) : euclideanDivergence V x = v x * Δ v x + ‖∇ v x‖ ^ 2 := by
    rw [euclideanDivergence_smul (hv.differentiable (by simp) x)
      (hg.differentiable (by simp) x), divergence_gradient_at hv.contDiffAt,
      ← inner_gradient_left, real_inner_self_eq_norm_sq]
  have hf (x : Sphere n) : inner ℝ x.1 (V x.1) = 0 := by
    simp only [V, hvz x.1 x.2, zero_smul, inner_zero_right]
  have hi {f : E n → ℝ} (h : Continuous f) : IntegrableOn f (unitBall n) (volume0 n) :=
    h.continuousOn.integrableOn_of_subset_isCompact (isCompact_closedBall _ _)
      measurableSet_ball ball_subset_closedBall
      (by rw [volume0_unitBall n hn]; exact ENNReal.one_ne_top)
  have hΔ := continuous_laplacian
    (hv.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  have h₁ : IntegrableOn (fun x => v x * Δ v x) (unitBall n) (volume0 n) :=
    hi (hv.continuous.mul hΔ)
  have h₂ : IntegrableOn (fun x => ‖∇ v x‖ ^ 2) (unitBall n) (volume0 n) :=
    hi (hg.continuous.norm.pow 2)
  have h := integral_unitBall_divergence_normalized hn (hV.of_le (by simp))
  simp only [hd, hf, integral_zero, mul_zero] at h
  rw [integral_add h₁ h₂] at h
  calc
    _ = ∫ x in unitBall n, -v x * Δ v x ∂volume0 n := by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      have he' := he x (ball_subset_closedBall hx)
      dsimp only
      rw [he'.self_of_nhds, (laplacian_congr_nhds he').self_of_nhds]
    _ = ∫ x in unitBall n, ‖∇ v x‖ ^ 2 ∂volume0 n := by
      simp_rw [neg_mul, integral_neg]
      linarith
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      dsimp only
      rw [(he x (ball_subset_closedBall hx)).gradient_eq]

/-- In complex dimension one the smooth Bedford–Taylor energy equals
one fourth of the Dirichlet integral for normalized area. -/
theorem disc_smooth_energy {v : E 1 → ℝ} (hv : SmoothNear (closedUnitBall 1) v)
    (hpos : ∀ x ∈ unitBall 1, (complexHessian v x).PosSemidef)
    (hz : ∀ x ∈ unitSphere 1, v x = 0) :
    smoothEnergy v = (∫ x in unitBall 1, ‖∇ v x‖ ^ 2 ∂volume0 1) / 4 := by
  rw [← green_energy (by decide) hv hz, ← integral_div]
  have hA : ContinuousOn (fun x => (complexHessian v x).det.re) (unitBall 1) := by
    obtain ⟨U,hU,hsub,hs⟩ := hv
    exact (Complex.continuous_re.comp_continuousOn
      (matrixField_det_contDiffOn (complexHessian_contDiffOn hU hs)).continuousOn).mono
        (ball_subset_closedBall.trans hsub)
  have hm : AEMeasurable (fun x => ENNReal.ofReal (complexHessian v x).det.re)
      ((volume0 1).restrict (unitBall 1)) :=
    (hA.aemeasurable measurableSet_ball).ennreal_ofReal
  rw [smoothEnergy, d0TopMeasure_eq_density, restrict_withDensity
    (show MeasurableSet (unitBall 1) from measurableSet_ball),
    integral_withDensity_eq_integral_toReal_smul₀ hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume0 1)
    (show MeasurableSet (unitBall 1) from measurableSet_ball)] with x hx
  have hp : 0 ≤ (complexHessian v x).det.re :=
    (Complex.nonneg_iff.mp (hpos x hx).det_nonneg).1
  rw [ENNReal.toReal_ofReal hp, smul_eq_mul,
    complexHessian_det_re_eq_laplacian_div_four (hv.contDiffAt (ball_subset_closedBall hx))]
  ring

/-- The full energy term in (1.4) on the disc. With Lebesgue area the
coefficient of the squared gradient integral is therefore 1/(16π). -/
theorem disc_dirichlet_energy {v : E 1 → ℝ} (hv : SmoothNear (closedUnitBall 1) v)
    (hpos : ∀ x ∈ unitBall 1, (complexHessian v x).PosSemidef)
    (hz : ∀ x ∈ unitSphere 1, v x = 0) :
    logCoefficient 1 * paperEnergy (isE0_onBall_of_smooth_real_model hv hpos hz).isE1 =
      (∫ x in unitBall 1, ‖fderiv ℝ v x‖ ^ 2 ∂volume0 1) / 16 := by
  have hgn (x : E 1) : ‖∇ v x‖ = ‖fderiv ℝ v x‖ := by
    rw [← toDual_gradient]
    exact ((toDual ℝ (E 1)).norm_map (∇ v x)).symm
  rw [log_energy_eq, energy_realModelPotential (by decide) hv
      (isE0_onBall_of_smooth_real_model hv hpos hz),
    disc_smooth_energy hv hpos hz]
  norm_num [energyCoefficient, hgn]
  ring

private theorem energy_congr {u w : ComplexModel 1 → EReal}
    (hu : IsE1 (complexUnitBall 1) u) (hw : IsE1 (complexUnitBall 1) w)
    (he : u = w) : paperEnergy hu = paperEnergy hw := by
  subst w
  rfl

/-- Transfer the smooth test in the logarithmic inequality to the real
disc. Both the exponential average and the energy are taken with respect
to the same probability measure. -/
theorem disc_real_coordinates (u : ComplexModel 1 → ℝ) (W : Opens (ComplexModel 1))
    (hW : closure (complexUnitBall 1 : Set (ComplexModel 1)) ⊆ W)
    (hs : ContDiffOn ℝ ∞ u W)
    (hp : PshLines.PlurisubharmonicOn (fun z => (u z : EReal)) (complexUnitBall 1))
    (hz : EqOn u 0 (frontier (complexUnitBall 1 : Set (ComplexModel 1)))) :
    let v := u ∘ complexCoordinates 1
    SmoothNear (closedUnitBall 1) v ∧
    (∀ x ∈ closedUnitBall 1, v x ≤ 0) ∧
    (∀ x ∈ unitSphere 1, v x = 0) ∧
    logCoefficient 1 * paperEnergy
        (smooth_memE0 (R := 1) Subset.rfl hW hs hp hz).isE1 =
      (∫ x in unitBall 1, ‖fderiv ℝ v x‖ ^ 2 ∂volume0 1) / 16 ∧
    (meanExp (fun z => (u z : EReal))).toReal =
      ∫ x in unitBall 1, Real.exp (-v x) ∂volume0 1 := by
  let e := complexCoordinates 1
  let v := u ∘ e
  have hu := smooth_memE0 (R := 1) Subset.rfl hW hs hp hz
  have he (x : E 1) (hx : x ∈ unitBall 1) : e x ∈ complexUnitBall 1 := by
    change x ∈ e ⁻¹' (complexUnitBall 1 : Set (ComplexModel 1))
    simpa only [e, preimage_complexUnitBall] using hx
  have hv : SmoothNear (closedUnitBall 1) v := by
    refine ⟨e ⁻¹' (W : Set (ComplexModel 1)), W.isOpen.preimage e.continuous, ?_,
      hs.comp e.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hx => hx)⟩
    intro x hx
    apply hW
    change e x ∈ closure (ball (0 : ComplexModel 1) 1)
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, e.norm_map]
    exact mem_closedBall_zero_iff.mp hx
  have hvz (x : E 1) (hx : x ∈ unitSphere 1) : v x = 0 := by
    have hfront : e x ∈ frontier (ball (0 : ComplexModel 1) 1) := by
      rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm, e.norm_map]
      exact mem_sphere_zero_iff_norm.mp hx
    exact hz hfront
  have heq : v ∘ e.symm = u := by
    funext z
    simp only [v, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  have hpos (x : E 1) (hx : x ∈ unitBall 1) : (complexHessian v x).PosSemidef := by
    rw [← complexHessian_coordinates (hv.contDiffAt (ball_subset_closedBall hx)), heq]
    exact (isSmoothPshOn_of_psh (hs.mono (subset_closure.trans hW)) hp).2.2 _ (he x hx)
  have hrep : (fun z => (u z : EReal)) = realModelPotential v := by
    funext z
    exact congrArg (fun a : ℝ => (a : EReal)) (congrFun heq z).symm
  refine ⟨hv, ?_, hvz, ?_, ?_⟩
  · intro x hx
    rcases (mem_closedBall_zero_iff.mp hx).lt_or_eq with hlt | heq'
    · exact hu.nonpositive_unitBall (by decide) _ (he x (mem_ball_zero_iff.mpr hlt))
    exact (hvz x (mem_sphere_zero_iff_norm.mpr heq')).le
  · rw [energy_congr hu.isE1 (isE0_onBall_of_smooth_real_model hv hpos hvz).isE1 hrep]
    exact disc_dirichlet_energy hv hpos hvz
  · rw [hrep, meanExp_eq, exponentialIntegral_realModelPotential (by decide) hv]
    simp only [normalizingIntegral, neg_mul, one_mul]
    exact ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)

end PaperAudit

#print axioms PaperAudit.green_energy
#print axioms PaperAudit.disc_smooth_energy
#print axioms PaperAudit.disc_dirichlet_energy
#print axioms PaperAudit.disc_real_coordinates
