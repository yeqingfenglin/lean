import PDEWeak.RoughPoissonMeanShell

/-!
# The fixed-scale mean and local existence of weak Hessian entries

The dyadic averages of a harmonic distribution are stationary. Pairing
them with smooth tests and passing to the limit identifies the stationary
average with the distribution times the mass of the compact kernel.
For locally integrable data this gives the a.e. mean identity by
uniqueness. For a Hessian entry it gives a locally integrable representative.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter Metric Set MeasureTheory Laplacian InteriorCMA.Poisson
open scoped ContDiff Topology
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughPoisson
open Mean
variable {n : ℕ} {o a b : ComplexModel n} {R r : ℝ} {u V : ComplexModel n → ℝ}
local notation "X" => ComplexModel n

private theorem pair_fixed {s : ℝ} (hs : 0 < s)
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable V volume)
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (ht : HasCompactSupport φ) :
    (∫ x, Mean.average n s u V a b x * φ x) =
      (∫ y, u y * approx n s (D a b φ) y) - ∫ y, V y * approx n s φ y := by
  have hρ := (rho_bump (E := X) n).shrink_smooth s
  have hρc := (rho_bump (E := X) n).shrink_compact hs
  have hd := (cont_conv hu (smoothD hρ a b).continuous (compactD hρc a b)).div_const
    (s^Module.finrank ℝ X)
  have hi : Integrable (fun x => conv (D a b (shrink (rho n) s)) u x /
      s^Module.finrank ℝ X * φ x) volume :=
    (hd.mul hφ.continuous).integrable_of_hasCompactSupport ht.mul_left
  have hj : Integrable (fun x => approx n s V x * φ x) volume :=
    ((cont_approx n hv hs).mul hφ.continuous).integrable_of_hasCompactSupport ht.mul_left
  simp only [Mean.average_eq,sub_mul]
  rw [integral_sub hi hj,approx_pairing n hs hv hφ.continuous ht]
  unfold approx
  simp_rw [div_mul_eq_mul_div,← mul_div_assoc]
  rw [integral_div,integral_div,swap_D hu hρ hρc (even_rho n s) hφ ht a b,integral_div]

private theorem pair_mean {s : ℝ} (hs : 0 < s) (hR : s ≤ R-r)
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable V volume)
    (h : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball o R →
      action u V a b (Δ ψ) = 0) {φ : X → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (ht : tsupport φ ⊆ ball o r) :
    (∫ x, Mean.average n s u V a b x * φ x) =
      action u V a b φ * ∫ y : X, rho n y := by
  have hc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall o r) ((subset_tsupport φ).trans (ht.trans ball_subset_closedBall))
  have he (j : ℕ) (x : X) (hx : x ∈ ball o r) :
      Mean.average n (radius s j) u V a b x = Mean.average n s u V a b x := by
    induction j with
    | zero => simp [radius]
    | succ j ih =>
      rw [radius_succ,same_average hu hv h hx (radius_bounds hs j).1
        ((radius_bounds hs j).2.trans hR),ih]
  have hlim := (pair_limit n hs hu (smoothD hφ a b).continuous (compactD hc a b)).sub
    (pair_limit n hs hv hφ.continuous hc)
  rw [action,sub_mul _ _ (∫ y : X, rho n y)]
  refine tendsto_nhds_unique tendsto_const_nhds (hlim.congr' ?_)
  filter_upwards with j
  rw [← pair_fixed (radius_bounds hs j).1 hu hv hφ hc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : φ x = 0
  · simp [hx]
  rw [he j x (ht (subset_tsupport φ hx))]

theorem harmonic_mean {F : X → ℝ} (hr : 0 < r) (hF : LocallyIntegrable F volume)
    (h : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball o (2*r) →
      (∫ y, F y * Δ ψ y) = 0) :
    ∀ᵐ x ∂volume.restrict (ball o r), approx n r F x = F x * ∫ y : X, rho n y := by
  let m := ∫ y : X, rho n y
  have hu : LocallyIntegrable (fun _ : X => (0:ℝ)) volume := locallyIntegrable_const _
  have h' (ψ : X → ℝ) (hψ : ContDiff ℝ ∞ ψ) (ht : tsupport ψ ⊆ ball o (2*r)) :
      action (fun _ => 0) F 0 0 (Δ ψ) = 0 := by simp [action,h ψ hψ ht]
  have he (x : X) : Mean.average n r (fun _ => 0) F 0 0 x = -approx n r F x := by
    simp [Mean.average_eq,conv]
  let G := approx n r F - m • F
  have hc := cont_approx n hF hr
  have hi : LocallyIntegrable G volume := hc.locallyIntegrable.sub (hF.smul m)
  have hz : ∀ᵐ x ∂volume, x ∈ ball o r → G x = 0 := by
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.locallyIntegrableOn _)
    intro φ hφ hcomp ht
    have hμ := pair_mean hr (by linarith : r ≤ 2*r-r) hu hF h' hφ ht
    simp only [he,action,zero_mul,integral_zero,zero_sub,neg_mul,integral_neg,neg_inj] at hμ
    have hi₁ : Integrable (fun x => approx n r F x * φ x) volume :=
      (hc.mul hφ.continuous).integrable_of_hasCompactSupport hcomp.mul_left
    have hi₂ : Integrable (fun x => F x * φ x) volume :=
      hF.integrable_smul_right_of_hasCompactSupport hφ.continuous hcomp
    have hpoint (x : X) : φ x • G x = approx n r F x * φ x - F x * φ x * m := by
      simp only [G,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    simp_rw [hpoint]
    rw [integral_sub hi₁ (hi₂.mul_const _),integral_mul_const]
    exact sub_eq_zero.mpr hμ
  filter_upwards [ae_restrict_of_ae hz,ae_restrict_mem measurableSet_ball] with x hx hxr
  have heq := sub_eq_zero.mp (hx hxr)
  simpa only [Pi.smul_apply,smul_eq_mul,mul_comm m] using heq

theorem weak_entry [NeZero n] (_hr : 0 < r) (hlt : r < R)
    (hu : Continuous u) (hv : MemLp V 2 volume)
    (h : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball o R →
      (∫ y, V y * Δ ψ y) = ∫ y, u y * fderiv ℝ (fderiv ℝ (Δ ψ)) y a b) :
    ∃ F : X → ℝ, LocallyIntegrable F volume ∧
      ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball o r →
        (∫ y, F y * ψ y) = ∫ y, u y * fderiv ℝ (fderiv ℝ ψ) y a b := by
  have hs : 0 < R-r := sub_pos.mpr hlt
  let m := ∫ y : X, rho n y
  have hm : 0 < m := mass_pos n
  let W := Mean.average n (R-r) u V a b
  have hv' := hv.locallyIntegrable (by norm_num)
  have hw : Continuous W := cont_average n hs hu.locallyIntegrable hv' a b
  have h' (ψ : X → ℝ) (hψ : ContDiff ℝ ∞ ψ) (ht : tsupport ψ ⊆ ball o R) :
      action u V a b (Δ ψ) = 0 := sub_eq_zero.mpr (h ψ hψ ht).symm
  refine ⟨V + m⁻¹ • W,hv'.add (hw.locallyIntegrable.smul _),?_⟩
  intro ψ hψ ht
  have hc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall o r) ((subset_tsupport ψ).trans (ht.trans ball_subset_closedBall))
  have hi : Integrable (fun x => V x * ψ x) volume :=
    hv'.integrable_smul_right_of_hasCompactSupport hψ.continuous hc
  have hj : Integrable (fun x => W x * ψ x) volume :=
    (hw.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hw' : (∫ x, W x * ψ x) = action u V a b ψ * m :=
    pair_mean hs le_rfl hu.locallyIntegrable hv' h' hψ ht
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc m⁻¹]
  rw [integral_add hi (hj.const_mul _),integral_const_mul,hw',mul_comm _ m,
    inv_mul_cancel_left₀ hm.ne',action]
  simp only [D,add_sub_cancel]

end PDEWeak.RoughPoisson
