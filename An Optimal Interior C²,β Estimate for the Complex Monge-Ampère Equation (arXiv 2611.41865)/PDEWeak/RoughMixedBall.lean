import PDEWeak.InteriorExtensions
import PDEWeak.RoughMixedApprox
import KEBall.DirichletPrescribedDensitySolvable
import KEBall.MoserTrudingerDirichletDensityLimit
import KEBall.CegrellBallBoundary

/-!
# Unit-ball corrections with measurable bounded right hand side

Pass the smooth Dirichlet ABP estimate to the Bedford–Taylor limit.
The solutions are extended continuously outside the ball where no
equation is imposed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory Metric Set
open scoped Topology ComplexOrder ENNReal ContDiff
open PshLines.FirstPass (ComplexModel)
open KEBall KEBall.BedfordTaylor KEBall.Cegrell
noncomputable section
namespace PDEWeak.RoughMixed

variable {n : ℕ}
local notation "X" => ComplexModel n
local notation "ν" => Measure.restrict (volume0 n) (unitBall n)

theorem coords_ae {P : X → Prop} (hp : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂ν, P (complexCoordinates n x) := by
  apply ae_restrict_of_ae
  rw [volume0]
  exact Measure.ae_smul_measure ((complexCoordinates_measurePreserving n).quasiMeasurePreserving.ae hp) _

private theorem coords_density (d : X → ℝ) :
    Measure.map (complexCoordinates n)
      ((ν).withDensity (fun x => ENNReal.ofReal (d (complexCoordinates n x)))) =
    determinantMeasure (complexUnitBall n) d := by
  let e := (complexCoordinates n).toHomeomorph.toMeasurableEquiv
  let B := (complexUnitBall n : Set X)
  have hm : MeasurePreserving e (volume.restrict (unitBall n)) (volume.restrict B) := by
    refine ⟨e.measurable, ?_⟩
    have hvol : Measure.map e (volume : Measure (E n)) = volume :=
      (complexCoordinates_measurePreserving n).map_eq
    have he : e ⁻¹' B = unitBall n := preimage_complexUnitBall n
    rw [← he,← e.restrict_map,hvol]
  change Measure.map e _ = _
  rw [volume0,Measure.restrict_smul,withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,determinantMeasure]
  ext s hs
  rw [Measure.map_apply e.measurable hs,withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs,← hm.setLIntegral_comp_preimage_emb e.measurableEmbedding]
  apply lintegral_congr
  intro x
  exact (ENNReal.ofReal_mul (by positivity : 0 ≤ (n.factorial:ℝ)/Real.pi^n)).symm

theorem square_limit {B : ℝ} {p : ℕ → E n → ℝ} {d : E n → ℝ} [NeZero n]
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j x, p j x ∈ Icc 0 B)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun j => p j x) atTop (𝓝 (d x))) :
    Tendsto (fun j => ∫ x, p j x ^ 2 ∂ν) atTop (𝓝 (∫ x, d x ^ 2 ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
    (fun j => ((hp j).pow_const 2).aestronglyMeasurable) (integrable_const _)
  · intro j
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hb j x).1 (hb j x).2 _
  filter_upwards [hl] with x hx
  exact hx.pow 2

private theorem abp (hn : 0 < n) {v f : E n → ℝ}
    (hv : SmoothNear (closedUnitBall n) v) (hf : ContinuousOn f (closedUnitBall n))
    (hv0 : ∀ x ∈ unitSphere n, v x = 0)
    (hvP : ∀ x ∈ unitBall n, (complexHessian v x).PosDef)
    (heq : ∀ x ∈ unitBall n, (complexHessian v x).det.re = f x)
    {x : E n} (hx : x ∈ unitBall n) :
    (|v x| / 2) ^ (2*n) ≤ (4:ℝ) ^ (2*n) * ∫ y, f y ^ 2 ∂ν := by
  have hvE := MoserTrudinger.isE0_onBall_of_smooth_real_model hv
    (fun y hy => (hvP y hy).posSemidef) hv0
  let e := complexCoordinates n
  have hB : e x ∈ complexUnitBall n := by
    change x ∈ e ⁻¹' (complexUnitBall n : Set X)
    rw [preimage_complexUnitBall]
    exact hx
  have hneg : v x ≤ 0 := by
    have h := hvE.nonpositive_unitBall hn (e x) hB
    change v (e.symm (e x)) ≤ 0 at h
    simpa only [LinearIsometryEquiv.symm_apply_apply] using h
  rw [abs_of_nonpos hneg]
  exact dirichlet_abp hn hv hf hv0 hvP heq (ball_subset_closedBall hx) hneg

theorem ball_correction (hn : 2 ≤ n) {d : X → ℝ} {B : ℝ}
    (hd : Measurable d) (hb : ∀ x, d x ∈ Icc 0 B) :
    ∃ w : X → ℝ, Continuous w ∧ BTSolution (complexUnitBall n) w d ∧
      ∀ z ∈ ball (0:X) 1, (|w z| / 2) ^ (2*n) ≤
        (4:ℝ) ^ (2*n) * ∫ x, d (complexCoordinates n x) ^ 2 ∂ν := by
  have hn' : 0 < n := by omega
  let _ : NeZero n := ⟨hn'.ne'⟩
  let e := complexCoordinates n
  obtain ⟨h,hh,hb',hl⟩ := smooth_approx hd hb
  let p (j : ℕ) := h j ∘ e
  have hp (j : ℕ) : ContDiff ℝ ∞ (p j) := (hh j).comp e.toContinuousLinearEquiv.contDiff
  have hpB (j : ℕ) (x : E n) : p j x ∈ Icc 0 (B+1) := ⟨(hb' j _).1.le,(hb' j _).2⟩
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun j => p j x) atTop (𝓝 ((d ∘ e) x)) := coords_ae hl
  choose u hu hu0 huP heq using fun j =>
    exists_smoothNear_dirichlet_prescribed_density hn (hp j) (fun _ _ => (hb' j _).1)
  obtain ⟨v,hU,hv,_,hvE,hμ⟩ :=
    MoserTrudinger.exists_dirichletLimit_of_ae_of_bounded_density hn' hu
      (fun j => (hp j).continuous.continuousOn) (hd.comp e.continuous.measurable).aemeasurable
      hu0 huP heq (fun j => Eventually.of_forall (hpB j)) hlim
  have hs : BTSolution (complexUnitBall n) (v ∘ e.symm) d := by
    refine ⟨Eventually.of_forall (fun x => (hb x).1),hd.aemeasurable,?_⟩
    rw [← (hμ.trans (coords_density d))]
    exact isLocalBedfordTaylorMeasure_top hvE.locallyBoundedPsh
  obtain ⟨q,hq⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall
    ⟨_,continuousOn_iff_continuous_domRestrict.mp hv⟩
  have he (z : X) (hz : z ∈ ball (0:X) 1) : e.symm z ∈ unitBall n := by
    apply mem_ball_zero_iff.mpr
    rw [e.symm.norm_map]
    exact mem_ball_zero_iff.mp hz
  have hqv (z : X) (hz : z ∈ ball (0:X) 1) : q (e.symm z) = v (e.symm z) :=
    DFunLike.congr_fun hq ⟨_,ball_subset_closedBall (he z hz)⟩
  refine ⟨q ∘ e.symm,q.continuous.comp e.symm.continuous,
    hs.congr_potential (fun z hz => (hqv z hz).symm),?_⟩
  intro z hz
  rw [Function.comp_apply,hqv z hz]
  have hI := square_limit (fun j => (hp j).continuous.measurable) hpB hlim
  apply le_of_tendsto_of_tendsto'
    (((hU.tendsto_at (ball_subset_closedBall (he z hz))).abs.div_const 2).pow (2*n))
    (hI.const_mul ((4:ℝ)^(2*n)))
  exact fun j => abp hn' (hu j) (hp j).continuous.continuousOn (hu0 j) (huP j) (heq j) (he z hz)

end PDEWeak.RoughMixed
