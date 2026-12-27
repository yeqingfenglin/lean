import PDEWeak.MixedContinuous
import PDEWeak.InteriorExtensions

/-!
# The Green determinant bound on physical balls

The averaging ball may be any compactly contained closed ball. Values
of the potential and density outside the open domain are irrelevant.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
open Filter Metric MeasureTheory Set InteriorCMA
open scoped ComplexOrder Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian_isHermitian)
noncomputable section
namespace PDEWeak
variable {n : ℕ} {u v f g : ComplexModel n → ℝ} {o z : ComplexModel n}
  {α β K L t : ℝ}
local notation "X" => ComplexModel n

/-- Even almost everywhere equality on B₂ gives equality of the Green
averages on a neighborhood of the centre. -/
theorem green_germ_ae (he : u =ᵐ[volume.restrict (ball o 2)] v)
    (ht : 0 < t) (hz : closedBall z t ⊆ ball o 2) :
    green u t =ᶠ[𝓝 z] green v t := by
  obtain ⟨δ,hδ,hs⟩ := (isCompact_closedBall z t).exists_cthickening_subset_open isOpen_ball hz
  rw [cthickening_closedBall hδ.le ht.le] at hs
  filter_upwards [closedBall_mem_nhds z hδ] with x hx
  have hi : closedBall x t ⊆ ball o 2 := by
    intro y hy
    exact hs (mem_closedBall.mpr (by
      linarith [dist_triangle y x z,mem_closedBall.mp hx,mem_closedBall.mp hy]))
  simp only [green, intervalIntegral.integral_of_le ht.le]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hst
  dsimp only
  rw [ballMean_eq_setAverage _ _ hst.1,ballMean_eq_setAverage _ _ hst.1,
    setAverage_eq,setAverage_eq]
  have hi' : closedBall x s ⊆ ball o 2 := (closedBall_subset_closedBall hst.2).trans hi
  rw [integral_congr_ae (show u =ᵐ[volume.restrict (closedBall x s)] v from
    ae_mono (Measure.restrict_mono hi' le_rfl) he)]

theorem green_germ (he : EqOn u v (ball o 2)) (ht : 0 < t)
    (hz : closedBall z t ⊆ ball o 2) : green u t =ᶠ[𝓝 z] green v t :=
  green_germ_ae (ae_restrict_of_forall_mem measurableSet_ball (fun _ hx => he hx)) ht hz

/-- Recover the actual mixed trace and the nonnegative averaged density
root on the entire range of physical balls from the open-ball data. -/
theorem BTSolution.mixed_holder (hs : BTSolution (interiorBall o) u f)
    (hn : 0 < n) (ha : 0 < α) (hb : 0 < β) (hK : 0 < K)
    (grad : GradientBound u (ball o 2) α K)
    (hh : ∀ x ∈ ball o 2, ∀ y ∈ ball o 2, |f x - f y| ≤ L * dist y x ^ β) :
    MixedEstimate o u (root f) ∧
    ∀ t, 0 < t → ∀ z, closedBall z t ⊆ ball o 2 → 0 ≤ green (root f) t z := by
  obtain ⟨v,g,hv,hg,heu,hef,ht⟩ := interior_extensions hs ha hb hK grad hh
  have he : EqOn (root f) (root g) (ball o 2) :=
    fun _ hx => congrArg (fun a : ℝ => a ^ (n:ℝ)⁻¹) (hef hx)
  constructor
  · intro t hpos z hz M hM hdet
    have hmix := ht.mixed_continuous hn hv ((gradient_congr isOpen_ball heu grad).one ha) hg
    unfold averageHessian
    rw [(green_germ he hpos hz).eq_of_nhds,← complexPart_eq,
      (green_germ heu hpos hz).fderiv.fderiv_eq,complexPart_eq]
    exact hmix t hpos z hz M hM hdet
  intro t hpos z hz
  have hc : Continuous (root g) := hg.rpow_const (fun _ => Or.inr (by positivity))
  rw [(green_germ he hpos hz).eq_of_nhds]
  apply green_lower hpos (radial_integrable hc z t)
  intro s hst
  rw [ballMean,setAverage_eq,smul_eq_mul]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_closedBall ?_)
  intro y hy
  exact Real.rpow_nonneg (ht.nonneg_at (hz (shifted_mem hst hy))
    hg.continuousAt.upperSemicontinuousAt) _

/-- The positivity and determinant lower bound of (2.6) for Hölder
densities, without any separate averaged inequality or density floor. -/
theorem BTSolution.green_determinant (hs : BTSolution (interiorBall o) u f)
    (hn : 0 < n) (ha : 0 < α) (hb : 0 < β) (hK : 0 < K)
    (grad : GradientBound u (ball o 2) α K)
    (hh : ∀ x ∈ ball o 2, ∀ y ∈ ball o 2, |f x - f y| ≤ L * dist y x ^ β)
    (ht : 0 < t) (hz : closedBall z t ⊆ ball o 2) :
    ContDiffAt ℝ 2 (green u t) z ∧ (averageHessian u t z).PosSemidef ∧
      green (root f) t z ^ n ≤ (averageHessian u t z).det.re := by
  obtain ⟨v,hv,he⟩ := local_green_two (grad.one ha) ht hz
  have hc := hv.contDiffAt.congr_of_eventuallyEq he
  obtain ⟨hmix,h0⟩ := hs.mixed_holder hn ha hb hK grad hh
  exact ⟨hc,(mixed_iff_det hn (complexHessian_isHermitian hc) (h0 t ht z hz)).mp
    (hmix t ht z hz)⟩

/-- In the continuous case the upper semicontinuous representative
of Section 4 can be used without any additional mixed trace assumption. -/
theorem BTSolution.mixed_representative [NeZero n] {m : ℝ}
    (hs : BTSolution (interiorBall o) u f) (hu : Continuous u)
    (hd : ContDiffOn ℝ 1 u (ball o 2)) (hf : Continuous f)
    (data : Density.Data o (root f) m L) :
    MixedEstimate o u (Density.representative o (root f) L) := by
  intro t ht x hx M hM hdet
  rw [(green_germ_ae data.ae_eq ht hx).eq_of_nhds]
  exact hs.mixed_continuous (NeZero.pos n) hu hd hf t ht x hx M hM hdet

end PDEWeak
