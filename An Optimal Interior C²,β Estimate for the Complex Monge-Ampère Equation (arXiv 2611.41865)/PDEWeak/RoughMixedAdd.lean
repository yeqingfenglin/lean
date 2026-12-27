import PDEWeak.GreenDeterminant
import KEBall.BedfordTaylorQuadraticPerturbation

/-!
# Superadditivity for two local Bedford–Taylor potentials

The smooth estimate follows from the mixed trace tests. We pass to
decreasing local approximations against compactly supported tests, as
in the quadratic perturbation argument of KEBall.BedfordTaylor.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter MeasureTheory Metric Set TopologicalSpace InteriorCMA
open scoped ComplexOrder ContDiff Distributions ENNReal Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
open KEBall.BedfordTaylor
noncomputable section
namespace PDEWeak.RoughMixed

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {u v : ComplexModel n → ℝ}
local notation "X" => ComplexModel n

private theorem powers {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n) :
    a^n+b^n ≤ (a+b)^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ,pow_succ,pow_succ _ k, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (le_add_of_nonneg_right hb) _) ha)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (le_add_of_nonneg_left ha) _) hb)

private theorem det_add {A B : Herm n} (hn : 0 < n) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    A.det.re + B.det.re ≤ (A+B).det.re := by
  let a := A.det.re ^ (n:ℝ)⁻¹
  let b := B.det.re ^ (n:ℝ)⁻¹
  have ha' := (Complex.nonneg_iff.mp ha.det_nonneg).1
  have hb' := (Complex.nonneg_iff.mp hb.det_nonneg).1
  have hpa : 0 ≤ a := Real.rpow_nonneg ha' _
  have hpb : 0 ≤ b := Real.rpow_nonneg hb' _
  have hea : a^n = A.det.re := Real.rpow_inv_natCast_pow ha' hn.ne'
  have heb : b^n = B.det.re := Real.rpow_inv_natCast_pow hb' hn.ne'
  rw [← hea,← heb]
  apply (powers hpa hpb hn).trans
  refine ((mixed_iff_det hn (ha.add hb).isHermitian (add_nonneg hpa hpb)).mp ?_).2
  intro M hM hdet
  rw [mul_add,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  exact add_le_add (det_to_mixed hn ha hpa hea.le hM hdet)
    (det_to_mixed hn hb hpb heb.le hM hdet)

private theorem hess_add {x : X} (hu : IsSmoothPshOn Ω u) (hv : IsSmoothPshOn Ω v)
    (hx : x ∈ Ω) :
    complexHessian (fun z => u z + v z) x = complexHessian u x + complexHessian v x :=
  complexHessian_add ((hu.1.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    ((hv.1.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))

private theorem smooth_add (hu : IsSmoothPshOn Ω u) (hv : IsSmoothPshOn Ω v) :
    IsSmoothPshOn Ω (fun z => u z + v z) := by
  apply isSmoothPshOn_of_coordinateHessian (hu.1.add hv.1)
  intro x hx
  rw [hess_add hu hv hx]
  exact (hu.2.2 x hx).add (hv.2.2 x hx)

theorem density_add {μ : Measure X} {p q : X → ℝ≥0∞} (hq : AEMeasurable q μ) :
    μ.withDensity p + μ.withDensity q = μ.withDensity (fun x => p x + q x) := by
  ext s hs
  rw [Measure.add_apply,withDensity_apply _ hs,withDensity_apply _ hs,
    withDensity_apply _ hs,lintegral_add_right' _ hq.restrict]

private theorem smooth_measure_add (hn : 0 < n) (hu : IsSmoothPshOn Ω u)
    (hv : IsSmoothPshOn Ω v) :
    smoothMeasure Ω u hu + smoothMeasure Ω v hv ≤
      smoothMeasure Ω _ (smooth_add hu hv) := by
  unfold smoothMeasure
  have hm := (continuousOn_smoothDensity hv.1).aemeasurable (μ := volume) Ω.isOpen.measurableSet
  rw [density_add hm.ennreal_ofReal]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [← ENNReal.ofReal_add (smoothDensity_nonneg (hu.2.2 x hx))
    (smoothDensity_nonneg (hv.2.2 x hx)), smoothDensity,smoothDensity,smoothDensity,
    hess_add hu hv hx, ← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (det_add hn (hu.2.2 x hx) (hv.2.2 x hx)) (by positivity))

theorem top_add (hn : 0 < n) (hu : IsLocallyBoundedPshOn Ω u)
    (hv : IsLocallyBoundedPshOn Ω v) :
    topMeasure hu + topMeasure hv ≤ topMeasure (locallyBoundedPsh_add hu hv) := by
  refine ambientMeasure_le_of_smooth_test (U := Ω) ?_ (topMeasure_compl _) ?_ ?_ ?_
  · rw [Measure.add_apply,topMeasure_compl hu,topMeasure_compl hv,zero_add]
  · intro K hK hKΩ
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨topMeasure_finite_on_compact hu hK hKΩ,
      topMeasure_finite_on_compact hv hK hKΩ⟩
  · exact fun _ => topMeasure_finite_on_compact _
  intro φ hφ
  obtain ⟨V, hVo, hφV, hVΩ, hVc⟩ :=
    exists_open_between_and_isCompact_closure φ.hasCompactSupport Ω.isOpen φ.tsupport_subset
  let W : Opens X := ⟨V,hVo⟩
  have hrel : RelativelyCompactIn W Ω := ⟨hVc,hVΩ⟩
  let ψ : 𝓓(W, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφV⟩
  have hU := isLocalBedfordTaylorMeasure_top hu
  have hV := isLocalBedfordTaylorMeasure_top hv
  have hS := isLocalBedfordTaylorMeasure_top (locallyBoundedPsh_add hu hv)
  obtain ⟨p,hp⟩ := hU.approximations_exist hrel
  obtain ⟨q,hq⟩ := hV.approximations_exist hrel
  have hs : IsDecreasingApproximation W (fun x => u x + v x) (fun j x => p j x + q j x) :=
    ⟨fun j => smooth_add (hp.1 j) (hq.1 j),
      fun x hx i j hij => add_le_add (hp.2.1 x hx hij) (hq.2.1 x hx hij),
      fun x hx => (hp.2.2 x hx).add (hq.2.2 x hx)⟩
  have huLim := (hU.2.2.2 W hrel).2 p hp φ φ.continuous φ.hasCompactSupport hφV
  have hvLim := (hV.2.2.2 W hrel).2 q hq φ φ.continuous φ.hasCompactSupport hφV
  have hsLim := (hS.2.2.2 W hrel).2 _ hs φ φ.continuous φ.hasCompactSupport hφV
  rw [integral_add_measure (integrable_test_topMeasure hu φ) (integrable_test_topMeasure hv φ)]
  apply le_of_tendsto_of_tendsto' (huLim.add hvLim) hsLim
  intro j
  have hi {a : X → ℝ} (ha : IsSmoothPshOn W a) :
      Integrable (fun x => φ x) (smoothMeasure W a ha) := by
    rw [← topMeasure_eq_smoothMeasure ha]
    exact integrable_test_topMeasure _ ψ
  rw [← integral_add_measure (hi (hp.1 j)) (hi (hq.1 j))]
  exact integral_mono_measure (smooth_measure_add hn (hp.1 j) (hq.1 j))
    (Eventually.of_forall hφ) (hi (hs.1 j))

end PDEWeak.RoughMixed
