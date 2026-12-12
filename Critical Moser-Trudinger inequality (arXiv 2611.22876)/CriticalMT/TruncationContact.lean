/-
Adapted from KEBall/BedfordTaylorProductEnvelopeApproximation.lean,
BedfordTaylorProductEnvelopeHessian.lean and BedfordTaylorProductEnvelopeContact.lean
in HongyuChern/KE-ball-symmetry-lean (5f23b1b, Apache 2.0).
Changes: replace the zero-extended smooth obstacle by a continuous obstacle with
uniform quadratic upper supports, and specialize the product ball to the unit ball.
-/
import KEBall.BedfordTaylorProductEnvelopeContact
import KEBall.BedfordTaylorSmoothCompatibility

/-!
# Monge–Ampère support of the envelope of a semiconcave obstacle

The two affine branches of the obstacle used for the critical estimate can
meet at an angle. The argument needs upper quadratic supports, so it applies
without smoothing their minimum.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal NNReal Topology

namespace CriticalMT

open KEBall KEBall.BedfordTaylor
open PshLines (translationPairing integrable_indicator_of_locallyIntegrableOn_isCompact)
open PshLines.FirstPass (ComplexModel)
open PshLines.Regularization.HolomorphicPullback (explicitRadialKernel)
open PshLines.FirstPass.MongeAmpere
  (IsLocallyBoundedPshOn IsDecreasingApproximation RelativelyCompactIn
    locallyIntegrableOn_of_plurisubharmonicOn_real smoothDensity complexHessian_isHermitian)

local notation "modelHessian" => PshLines.FirstPass.MongeAmpere.complexHessian

/-- Upper supports with bounded slopes and a common quadratic error. -/
def UpperSupports {d : ℕ} (Ω : Opens (ComplexModel d)) (f : ComplexModel d → ℝ) : Prop :=
  ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
    ∀ x ∈ Ω, ∃ p : ComplexModel d →L[ℝ] ℝ, ‖p‖ ≤ L ∧
      ∀ y ∈ Ω, f y ≤ f x + p (y - x) + C * ‖y - x‖ ^ 2

set_option maxHeartbeats 800000 in
/-- On a neighborhood of every point of the product ball, the envelope of
a supported obstacle has decreasing smooth PSH approximants
with uniformly bounded full real Hessians. -/
private theorem exists_boundedHessianApproximation_supportedEnvelope {n m : ℕ}
    {g v : ComplexModel (n + m) → ℝ} (hsup : UpperSupports (complexProductBall n m) g)
    (hv : IsLocallyBoundedPshOn (complexProductBall n m) v)
    (hvf : ∀ x ∈ complexProductBall n m, v x ≤ g x)
    (hgreatest : ∀ w : ComplexModel (n + m) → ℝ, IsLocallyBoundedPshOn (complexProductBall n m) w →
      (∀ x ∈ complexProductBall n m, w x ≤ g x) →
        ∀ x ∈ complexProductBall n m, w x ≤ v x)
    {a : ComplexModel (n + m)} (ha : a ∈ complexProductBall n m) :
    ∃ W : Opens (ComplexModel (n + m)), a ∈ W ∧ RelativelyCompactIn W (complexProductBall n m) ∧
      Convex ℝ (W : Set (ComplexModel (n + m))) ∧ ∃ q : ℕ → ComplexModel (n + m) → ℝ, IsDecreasingApproximation W v q ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j x, x ∈ W → ‖fderiv ℝ (fderiv ℝ (q j)) x‖ ≤ C) ∧
      ∃ (ρ : ℝ) (hρ : 0 < ρ) (K : Set (ComplexModel (n + m))),
        IsCompact K ∧ K ⊆ complexProductBall n m ∧ (W : Set (ComplexModel (n + m))) ⊆ interior K ∧
        ∀ j, q j = translationPairing volume (K.indicator v) (explicitRadialKernel ρ hρ j) := by
  let e := complexProductCoordinates n m
  obtain ⟨ha₁, ha₂⟩ := mem_complexProductBall.mp ha
  let r := (max ‖(e a).1‖ ‖(e a).2‖ + 1) / 2
  have hmax : max ‖(e a).1‖ ‖(e a).2‖ < 1 := max_lt ha₁ ha₂
  have hr : r < 1 := by dsimp only [r]; linarith
  have hcenter : max ‖(e a).1‖ ‖(e a).2‖ < r := by dsimp only [r]; linarith
  let δ := (1 - r) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hr)
  have hrδ : r + δ < 1 := by dsimp only [δ]; linarith
  let Ω : Opens (ComplexModel (n + m)) := ⟨e ⁻¹' (ball 0 r ×ˢ ball 0 r),
    (isOpen_ball.prod isOpen_ball).preimage e.continuous⟩
  have hmem (x : ComplexModel (n + m)) : x ∈ Ω ↔ ‖(e x).1‖ < r ∧ ‖(e x).2‖ < r := by
    change e x ∈ ball 0 r ×ˢ ball 0 r ↔ _
    simp only [mem_prod, mem_ball, dist_zero_right]
  have hΩ : Ω ≤ complexProductBall n m := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := (hmem x).mp hx
    exact mem_complexProductBall.mpr ⟨h₁.trans hr, h₂.trans hr⟩
  have haΩ : a ∈ Ω := (hmem a).mpr
    ⟨(le_max_left _ _).trans_lt hcenter, (le_max_right _ _).trans_lt hcenter⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen a haΩ
  let W : Opens (ComplexModel (n + m)) := ⟨ball a (ε / 2), isOpen_ball⟩
  have hrel : RelativelyCompactIn W Ω :=
    ⟨(isCompact_closedBall a (ε / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans ((closedBall_subset_ball (half_lt_self hε)).trans hball)⟩
  obtain ⟨C₀, L₀, hC₀, hL₀, hsupport⟩ := hsup
  obtain ⟨C, hC, hdiff⟩ := exists_obstacleEnvelope_centered_difference_bound_product hδ.le hrδ hC₀ hL₀
    hv hvf hgreatest hsupport
  have hdiffΩ (x : ComplexModel (n + m)) (hx : x ∈ Ω) (h : ComplexModel (n + m)) (hh : ‖h‖ ≤ δ) :
      v (x + h) + v (x - h) - 2 * v x ≤ C * ‖h‖ ^ 2 :=
    hdiff x ((hmem x).mp hx).1.le ((hmem x).mp hx).2.le h hh
  obtain ⟨f, hf, _, hpreserve, ρ, hρ, K, hK, hKΩ, hWK, hformula, _⟩ := exists_order_preserving_smoothApproximation_centered hrel
  let hvΩ := IsLocallyBoundedPshOn.mono hv hΩ
  refine ⟨W, mem_ball_self (half_pos hε), ⟨hrel.1, hrel.2.trans hΩ⟩, convex_ball _ _, f v, hf v hvΩ,
    ⟨C, hC, fun j x hx => ?_⟩, ρ, hρ, K, hK, hKΩ.trans hΩ, hWK, hformula v⟩
  apply norm_fderiv_fderiv_le_of_eventually_centered_difference ((hf v hvΩ).1 j) hx hC
  have hd : ∀ᶠ h : ComplexModel (n + m) in 𝓝 0, ‖h‖ ≤ δ := by
    filter_upwards [ball_mem_nhds (0 : ComplexModel (n + m)) hδ] with h hh
    exact (show ‖h‖ < δ by simpa only [mem_ball, dist_zero_right] using hh).le
  have hplus : ∀ᶠ h : ComplexModel (n + m) in 𝓝 0, x + h ∈ W := by
    have hcont : Continuous (fun h : ComplexModel (n + m) => x + h) := continuous_const.add continuous_id
    have hx' : x + (0 : ComplexModel (n + m)) ∈ W := by rwa [add_zero]
    exact hcont.continuousAt (x := 0) (W.isOpen.mem_nhds hx')
  have hminus : ∀ᶠ h : ComplexModel (n + m) in 𝓝 0, x - h ∈ W := by
    have hcont : Continuous (fun h : ComplexModel (n + m) => x - h) := continuous_const.sub continuous_id
    have hx' : x - (0 : ComplexModel (n + m)) ∈ W := by rwa [sub_zero]
    exact hcont.continuousAt (x := 0) (W.isOpen.mem_nhds hx')
  filter_upwards [hd, hplus, hminus] with h hh hp hm
  exact hpreserve v hvΩ C δ hdiffΩ j x hx h hh hp hm

/-- The envelope of a supported obstacle is locally C¹,¹
inside the product ball. -/
private theorem exists_lipschitz_fderiv_supportedEnvelope {n m : ℕ}
    {g v : ComplexModel (n + m) → ℝ} (hsup : UpperSupports (complexProductBall n m) g)
    (hv : IsLocallyBoundedPshOn (complexProductBall n m) v)
    (hvf : ∀ x ∈ complexProductBall n m, v x ≤ g x)
    (hgreatest : ∀ w : ComplexModel (n + m) → ℝ, IsLocallyBoundedPshOn (complexProductBall n m) w →
      (∀ x ∈ complexProductBall n m, w x ≤ g x) →
        ∀ x ∈ complexProductBall n m, w x ≤ v x)
    {a : ComplexModel (n + m)} (ha : a ∈ complexProductBall n m) :
    ∃ W : Opens (ComplexModel (n + m)), a ∈ W ∧ RelativelyCompactIn W (complexProductBall n m) ∧
      DifferentiableOn ℝ v W ∧ ∃ C : ℝ≥0, LipschitzOnWith C (fderiv ℝ v) W := by
  obtain ⟨W, haW, hrel, hW, q, hq, ⟨C, hC, hess⟩, _⟩ :=
    exists_boundedHessianApproximation_supportedEnvelope hsup hv hvf hgreatest ha
  have hWle : W ≤ complexProductBall n m := subset_closure.trans hrel.2
  have h := differentiableOn_lipschitz_fderiv_of_boundedHessian
    (IsLocallyBoundedPshOn.mono hv hWle) hW hq hC hess
  exact ⟨W, haW, hrel, h.1, ⟨⟨C, hC⟩, h.2⟩⟩

set_option maxHeartbeats 800000 in
/-- On each interior neighborhood, the very same radial sequence used for
the Bedford–Taylor limit converges in its complex Hessians almost everywhere. -/
private theorem exists_ae_hessianApproximation_supportedEnvelope {n m : ℕ}
    {g v : ComplexModel (n + m) → ℝ} (hsup : UpperSupports (complexProductBall n m) g)
    (hv : IsLocallyBoundedPshOn (complexProductBall n m) v)
    (hvf : ∀ x ∈ complexProductBall n m, v x ≤ g x)
    (hgreatest : ∀ w : ComplexModel (n + m) → ℝ, IsLocallyBoundedPshOn (complexProductBall n m) w →
      (∀ x ∈ complexProductBall n m, w x ≤ g x) →
        ∀ x ∈ complexProductBall n m, w x ≤ v x)
    {a : ComplexModel (n + m)} (ha : a ∈ complexProductBall n m) :
    ∃ W : Opens (ComplexModel (n + m)), a ∈ W ∧ RelativelyCompactIn W (complexProductBall n m) ∧
      ∃ q : ℕ → ComplexModel (n + m) → ℝ, IsDecreasingApproximation W v q ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j x, x ∈ W → ‖fderiv ℝ (fderiv ℝ (q j)) x‖ ≤ C) ∧
      ∀ᵐ x ∂volume.restrict (W : Set (ComplexModel (n + m))),
        Tendsto (fun j => modelHessian (q j) x) atTop (𝓝 (modelHessian (potentialTaylorModel v x) x)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (0 : ComplexModel (n + m)),
          |v (x + h) - potentialTaylorModel v x (x + h)| ≤ ε * ‖h‖ ^ 2 := by
  obtain ⟨W, haW, hrel, hW, q, hq, ⟨C, hC, hess⟩, ρ, hρ, K, hK, hKP, hWK, hformula⟩ :=
    exists_boundedHessianApproximation_supportedEnvelope hsup hv hvf hgreatest ha
  have hWle : W ≤ complexProductBall n m := subset_closure.trans hrel.2
  obtain ⟨hdiff, hLip⟩ := differentiableOn_lipschitz_fderiv_of_boundedHessian
    (IsLocallyBoundedPshOn.mono hv hWle) hW hq hC hess
  have hdiff' (x : ComplexModel (n + m)) (hx : x ∈ W) : DifferentiableAt ℝ v x :=
    (hdiff x hx).differentiableAt (W.isOpen.mem_nhds hx)
  have hg : LocallyIntegrable (K.indicator v) volume :=
    (integrable_indicator_of_locallyIntegrableOn_isCompact
      (locallyIntegrableOn_of_plurisubharmonicOn_real hv.1) hK hKP).locallyIntegrable
  refine ⟨W, haW, hrel, q, hq, ⟨C, hC, hess⟩, ?_⟩
  filter_upwards [hLip.ae_differentiableWithinAt (μ := volume) W.isOpen.measurableSet,
    ae_restrict_mem W.isOpen.measurableSet] with x hgrad hx
  have hD := (hgrad.differentiableAt (W.isOpen.mem_nhds hx)).hasFDerivAt
  have ht (ε : ℝ) (hε : 0 < ε) : ∀ᶠ h in 𝓝 (0 : ComplexModel (n + m)),
      |v (x + h) - v x - fderiv ℝ v x h - fderiv ℝ (fderiv ℝ v) x h h / 2| ≤ ε * ‖h‖ ^ 2 := by
    simpa only [Real.norm_eq_abs] using
      eventually_quadratic_remainder_of_hasFDerivAt_fderiv W.isOpen hx hdiff' hD hε
  have hShift : ∀ᶠ h : ComplexModel (n + m) in 𝓝 0, x + h ∈ K := by
    have hc : Continuous (fun h : ComplexModel (n + m) => x + h) := continuous_const.add continuous_id
    have hx' : x + (0 : ComplexModel (n + m)) ∈ interior K := by rw [add_zero]; exact hWK hx
    have hnear : ∀ᶠ h : ComplexModel (n + m) in 𝓝 0, x + h ∈ interior K :=
      hc.continuousAt (x := 0) (isOpen_interior.mem_nhds hx')
    exact hnear.mono fun _ h => interior_subset h
  have hgrem (ε : ℝ) (hε : 0 < ε) : ∀ᶠ h in 𝓝 (0 : ComplexModel (n + m)),
      |K.indicator v (x + h) - v x - fderiv ℝ v x h - fderiv ℝ (fderiv ℝ v) x h h / 2| ≤ ε * ‖h‖ ^ 2 := by
    filter_upwards [ht ε hε, hShift] with h hsmall hh
    rwa [indicator_of_mem hh]
  refine ⟨?_, ?_⟩
  · simpa only [hformula, potentialTaylorModel] using
      tendsto_complexHessian_radialPairing_of_quadratic_expansion ρ hρ hg x (v x)
        (fderiv ℝ v x) (fderiv ℝ (fderiv ℝ v) x) hgrem
  · intro ε hε
    filter_upwards [ht ε hε] with h hh
    have he : v (x + h) - potentialTaylorModel v x (x + h) =
        v (x + h) - v x - fderiv ℝ v x h - fderiv ℝ (fderiv ℝ v) x h h / 2 := by
      simp only [potentialTaylorModel, quadraticTaylorModel, add_sub_cancel_left]
      ring
    rwa [he]

set_option maxHeartbeats 900000 in
/-- The Bedford–Taylor measure of the greatest PSH minorant of a continuous
obstacle with upper quadratic supports is carried by
the contact set. -/
private theorem topMeasure_supportedEnvelope_off_contact_eq_zero {n m : ℕ} (hn : 0 < n + m)
    {g v : ComplexModel (n + m) → ℝ} (hsup : UpperSupports (complexProductBall n m) g)
    (hv : IsLocallyBoundedPshOn (complexProductBall n m) v)
    (hvf : ∀ x ∈ complexProductBall n m, v x ≤ g x)
    (hgreatest : ∀ w : ComplexModel (n + m) → ℝ, IsLocallyBoundedPshOn (complexProductBall n m) w →
      (∀ x ∈ complexProductBall n m, w x ≤ g x) →
        ∀ x ∈ complexProductBall n m, w x ≤ v x) :
    Continuous g → topMeasure hv {x ∈ complexProductBall n m | v x < g x} = 0 := by
  let X := ComplexModel (n + m)
  let P := complexProductBall n m
  intro hgc
  let f := g
  let S : Set X := {x ∈ P | v x < f x}
  let μ := topMeasure hv
  have hf : Continuous f := hgc
  have hvCont : ContinuousOn v P := by
    intro x hx
    obtain ⟨W, hxW, _, hdiff, _⟩ :=
      exists_lipschitz_fderiv_supportedEnvelope hsup hv hvf hgreatest hx
    exact ((hdiff x hxW).differentiableAt (W.isOpen.mem_nhds hxW)).continuousAt.continuousWithinAt
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr (by
    intro x hx
    have hmem : ∀ᶠ y in 𝓝 x, y ∈ P := P.isOpen.mem_nhds hx.1
    have hvx := (hvCont x hx.1).continuousAt (P.isOpen.mem_nhds hx.1)
    have hlt := hvx.tendsto.eventually_lt hf.continuousAt.tendsto hx.2
    filter_upwards [hmem, hlt] with y hy hy'
    exact ⟨hy, hy'⟩)
  have hlocal (a : X) (ha : a ∈ P) : ∃ W : Opens X, a ∈ W ∧ μ (S ∩ W) = 0 := by
    obtain ⟨W, haW, hrel, q, hq, ⟨C, _, hess⟩, hAE⟩ :=
      exists_ae_hessianApproximation_supportedEnvelope hsup hv hvf hgreatest ha
    have hW : W ≤ P := subset_closure.trans hrel.2
    let ν := volume.restrict (W : Set X)
    let Q (x : X) := potentialTaylorModel v x
    let d (x : X) := smoothDensity (Q x) x
    have hcont : Continuous (fun M : Matrix (Fin (n + m)) (Fin (n + m)) ℂ =>
        ((n + m).factorial : ℝ) / Real.pi ^ (n + m) * M.det.re) :=
      continuous_const.mul (Complex.continuous_re.comp continuous_id.matrix_det)
    have hlim : ∀ᵐ x ∂ν, Tendsto (fun j => smoothDensity (q j) x) atTop (𝓝 (d x)) := by
      filter_upwards [hAE] with x hx
      exact (hcont.tendsto _).comp hx.1
    obtain ⟨D, _, hD⟩ := exists_smoothDensity_bound_of_boundedHessian (n := n + m) C
    have hDensity := topMeasure_eq_withDensity_of_smoothDensity_limit
      (IsLocallyBoundedPshOn.mono hv hW) hq (fun j x hx => hD _ _ (hess j x hx)) hlim
    refine ⟨W, haW, ?_⟩
    change topMeasure hv (S ∩ (W : Set X)) = 0
    rw [← Measure.restrict_apply' W.isOpen.measurableSet, topMeasure_restrict hv hW, hDensity,
      withDensity_apply _ hS.measurableSet]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_of_ae (s := S) hAE, ae_restrict_mem (μ := ν) hS.measurableSet,
      ae_restrict_of_ae (s := S) (ae_restrict_mem W.isOpen.measurableSet)] with x hx hxS hxW
    have hQ : ContDiff ℝ ∞ (Q x) := contDiff_quadraticTaylorModel _ _ _ _
    have hQ₂ : ContDiffAt ℝ 2 (Q x) x := hQ.contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    have hpsd : (modelHessian (Q x) x).PosSemidef := posSemidef_of_tendsto_of_isHermitian
      (complexHessian_isHermitian hQ₂) hx.1 (fun j => (hq.1 j).2.2 x hxW)
    have hQc (y : X) : modelHessian (Q x) y = modelHessian (Q x) x := by
      simp only [Q, potentialTaylorModel, complexHessian_quadraticTaylorModel]
    have hQx : Q x x = v x := by
      simp [Q, potentialTaylorModel, quadraticTaylorModel]
    have hdet := det_eq_zero_of_quadratic_expansion_off_contact hn hv hvf hgreatest hxS.1
      hf.continuousAt hxS.2 hQ hQx hQc hpsd hx.2
    change ENNReal.ofReal (smoothDensity (Q x) x) = 0
    simp [smoothDensity, hdet]
  choose W hW hNull using (fun a : (P : Set X) => hlocal a a.2)
  have hCover : S ⊆ ⋃ a : (P : Set X), (W a : Set X) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx.1⟩, hW ⟨x, hx.1⟩⟩
  obtain ⟨I, hI, hICover⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    (fun a : (P : Set X) => (W a : Set X)) (fun a => (W a).isOpen) hCover
  have hSub : S ⊆ ⋃ a ∈ I, S ∩ (W a : Set X) := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hICover hx)
    obtain ⟨haI, hax⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨haI, hx, hax⟩⟩
  change μ S = 0
  exact nonpos_iff_eq_zero.mp ((measure_mono hSub).trans_eq
    ((measure_biUnion_null_iff hI).mpr (fun a _ => hNull a)))

private theorem productBall_zero (n : ℕ) :
    complexProductBall n 0 = complexUnitBall n := by
  ext x
  have hz : (complexProductCoordinates n 0 x).2 = 0 := Subsingleton.elim _ _
  change x ∈ complexProductBall n 0 ↔ x ∈ complexUnitBall n
  rw [mem_complexProductBall]
  change _ ↔ x ∈ ball (0 : ComplexModel n) 1
  rw [mem_ball, dist_zero_right, hz, norm_zero]
  refine ⟨fun h => ?_, fun h =>
    ⟨(norm_fst_complexProductCoordinates_le (n := n) (m := 0) x).trans_lt h, zero_lt_one⟩⟩
  have hbound := norm_le_complexProductCoordinates (n := n) (m := 0) x
  rw [hz, norm_zero, add_zero (‖(complexProductCoordinates n 0 x).1‖)] at hbound
  exact hbound.trans_lt h.1

private theorem continuousOn_supportedEnvelope_product {n m : ℕ}
    {g v : ComplexModel (n + m) → ℝ} (hsup : UpperSupports (complexProductBall n m) g)
    (hv : IsLocallyBoundedPshOn (complexProductBall n m) v)
    (hvg : ∀ x ∈ complexProductBall n m, v x ≤ g x)
    (hgreatest : ∀ w : ComplexModel (n + m) → ℝ, IsLocallyBoundedPshOn (complexProductBall n m) w →
      (∀ x ∈ complexProductBall n m, w x ≤ g x) → ∀ x ∈ complexProductBall n m, w x ≤ v x) :
    ContinuousOn v (complexProductBall n m) := by
  intro a ha
  obtain ⟨W, haW, _, hdiff, _⟩ :=
    exists_lipschitz_fderiv_supportedEnvelope hsup hv hvg hgreatest ha
  exact (hdiff.continuousOn.continuousAt (W.isOpen.mem_nhds haW)).continuousWithinAt

/-- A bounded PSH envelope with uniform quadratic upper supports on the
obstacle is continuous in the interior of the ball. -/
theorem continuousOn_supportedEnvelope {n : ℕ}
    {g v : ComplexModel n → ℝ} (hsup : UpperSupports (complexUnitBall n) g)
    (hv : IsLocallyBoundedPshOn (complexUnitBall n) v)
    (hvg : ∀ x ∈ complexUnitBall n, v x ≤ g x)
    (hgreatest : ∀ w : ComplexModel n → ℝ, IsLocallyBoundedPshOn (complexUnitBall n) w →
      (∀ x ∈ complexUnitBall n, w x ≤ g x) → ∀ x ∈ complexUnitBall n, w x ≤ v x) :
    ContinuousOn v (complexUnitBall n) := by
  have main := @continuousOn_supportedEnvelope_product n 0 g v
  rw [productBall_zero] at main
  exact main hsup hv hvg hgreatest

/-- On the unit ball the Monge–Ampère measure of the PSH envelope is
supported on its contact set. -/
theorem topMeasure_off_contact_eq_zero {n : ℕ} (hn : 0 < n)
    {g v : ComplexModel n → ℝ} (hsup : UpperSupports (complexUnitBall n) g)
    (hv : IsLocallyBoundedPshOn (complexUnitBall n) v)
    (hvg : ∀ x ∈ complexUnitBall n, v x ≤ g x)
    (hgreatest : ∀ w : ComplexModel n → ℝ, IsLocallyBoundedPshOn (complexUnitBall n) w →
      (∀ x ∈ complexUnitBall n, w x ≤ g x) → ∀ x ∈ complexUnitBall n, w x ≤ v x)
    (hgc : Continuous g) :
    topMeasure hv {x ∈ complexUnitBall n | v x < g x} = 0 := by
  have main := @topMeasure_supportedEnvelope_off_contact_eq_zero n 0 hn g v
  rw [productBall_zero] at main
  exact main hsup hv hvg hgreatest hgc

end CriticalMT
