import KahlerRigidity.CheegerColding.HolomorphicImageDimension

/-!
# The regular locus of a holomorphic map in equal complex dimensions

In complex coordinates the differential has a holomorphic determinant.
On the closure of the regular set, this determinant cannot vanish
identically on any neighborhood. This identifies all relevant critical
values as images of the strata treated by the dimension estimate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Module MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal Manifold

namespace KahlerRigidity.CheegerColding.HolomorphicImage

variable {n : ℕ}
local notation "E" => Fin n → ℂ

private def jac (F : E → E) (z : E) : ℂ :=
  LinearMap.det (fderiv ℂ F z).toLinearMap

private theorem jac_ne_zero_iff {F : E → E} {z : E} :
    jac F z ≠ 0 ↔ (fderiv ℂ F z).IsInvertible := by
  let L := (fderiv ℂ F z).toLinearMap
  change LinearMap.det L ≠ 0 ↔ _
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
  exact ⟨fun h => ⟨(LinearEquiv.ofBijective L
    ⟨h, LinearMap.injective_iff_surjective.mp h⟩).toContinuousLinearEquiv, rfl⟩,
    fun h => h.injective⟩

private theorem analytic_jac {F : E → E} {z : E} (hF : AnalyticAt ℂ F z) :
    AnalyticAt ℂ (jac F) z := by
  have he : jac F = fun y => ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, fderiv ℂ F y (Pi.single j 1) (σ j) := by
    funext y
    rw [jac, ← LinearMap.det_toMatrix', Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul, LinearMap.toMatrix'_apply]
    rfl
  rw [he]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun j _ => ?_
  let L : E →L[ℂ] ℂ := ContinuousLinearMap.proj (σ j)
  let T : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E (Pi.single j 1)
  exact (L.analyticAt _).comp ((T.analyticAt _).comp hF.fderiv)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {f : X → (Fin n → ℂ)}

/-- The regular locus on the source manifold. -/
def regular (f : X → E) : Set X :=
  {x | (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x).IsInvertible}

theorem analytic_in_chart (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) f) (p : X) :
    AnalyticOnNhd ℂ (f ∘ (chartAt E p).symm) (chartAt E p).target := by
  let e := chartAt E p
  have hd : DifferentiableOn ℂ (f ∘ e.symm) e.target := by
    intro y hy
    exact ((hf _).comp y (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, E))
      (e := e) (chart_mem_atlas _ _) hy)).differentiableAt.differentiableWithinAt
  intro z hz
  refine analyticAt_pi_iff.mpr fun j => ?_
  let L : E →L[ℂ] ℂ := ContinuousLinearMap.proj j
  exact Liu.analytic_of_differentiableOn e.open_target
    (L.differentiable.comp_differentiableOn hd) z hz

private theorem regular_iff (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) f)
    (p : X) {x : X} (hx : x ∈ (chartAt E p).source) :
    x ∈ regular f ↔ jac (f ∘ (chartAt E p).symm) (chartAt E p x) ≠ 0 := by
  let e := chartAt E p
  have hy : e x ∈ e.target := e.map_source hx
  have hm := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, E)) (e := e) (chart_mem_atlas _ _) hy
  have hi : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (e x)).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℂ, E)) (x := p)
      ((extChartAt 𝓘(ℂ, E) p).map_source (show x ∈ (extChartAt 𝓘(ℂ, E) p).source by
        simpa only [extChartAt_source] using hx))
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact h
  rw [jac_ne_zero_iff, ← mfderiv_eq_fderiv, mfderiv_comp _ (hf _) hm]
  obtain ⟨A,hA⟩ := hi
  rw [← hA, ContinuousLinearMap.isInvertible_comp_equiv]
  change _ ↔ (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) f (e.symm (e x))).IsInvertible
  rw [e.left_inv hx]
  rfl

theorem regular_open (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) f) : IsOpen (regular f) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  let e := chartAt E x
  have hxe : x ∈ e.source := mem_chart_source _ _
  have h := (analytic_jac (analytic_in_chart hf x _ (e.map_source hxe))).continuousAt.comp
    (e.continuousAt hxe)
  filter_upwards [e.open_source.mem_nhds hxe,
    h.eventually (eventually_ne_nhds ((regular_iff hf x hxe).mp hx))] with y hy hne
  exact (regular_iff hf x hy).mpr hne

theorem image_mem_nhds (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) f)
    {x : X} (hr : x ∈ regular f) {U : Set X} (hu : U ∈ 𝓝 x) :
    f '' U ∈ 𝓝 (f x) := by
  let e := chartAt E x
  let F := f ∘ e.symm
  have hx : x ∈ e.source := mem_chart_source _ _
  have he : F (e x) = f x := congrArg f (e.left_inv hx)
  have hF : ContDiffAt ℂ 1 F (e x) := (analytic_in_chart hf x _ (e.map_source hx)).contDiffAt
  obtain ⟨A,hA⟩ := jac_ne_zero_iff.mp ((regular_iff hf x hx).mp hr)
  have hder : HasFDerivAt F (A : E →L[ℂ] E) (e x) := by
    rw [hA]
    exact (hF.differentiableAt one_ne_zero).hasFDerivAt
  rw [← he, ← (hF.hasStrictFDerivAt' hder one_ne_zero).map_nhds_eq_of_equiv]
  have hpre : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    (e.symm.continuousAt (e.map_source hx)).preimage_mem_nhds (by rw [e.left_inv hx]; exact hu)
  exact Filter.mem_map.mpr (mem_of_superset hpre fun z hz => ⟨e.symm z, hz, rfl⟩)

/-- The critical values that are limits of regular sheets remain small
even after adjoining all translates along a fixed real line. -/
theorem sweep_critical [SecondCountableTopology X]
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) f) (v : E) :
    dimH (sweep f (closure (regular f) \ regular f) v) ≤ ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
  refine sweep_local fun p _ => ?_
  let e := chartAt E p
  let S := (closure (regular f) \ regular f) ∩ e.source
  let F := f ∘ e.symm
  refine ⟨e.source, e.open_source.mem_nhds (mem_chart_source _ _), ?_⟩
  have hsub : sweep f S v ⊆ sweep F (e '' S) v := by
    rintro z ⟨x,hx,t,rfl⟩
    exact ⟨e x, ⟨x,hx,rfl⟩,t,by simp only [F, Function.comp_apply, e.left_inv hx.2]⟩
  have ha : ∀ z ∈ e '' S, AnalyticAt ℂ F z := by
    rintro _ ⟨x,hx,rfl⟩
    exact analytic_in_chart hf p _ (e.map_source hx.2)
  refine (dimH_mono hsub).trans (sweep_analytic_zero (g := jac F)
    (fun x hx => (ha _ hx).contDiffAt) (fun x hx => analytic_jac (ha _ hx)) ?_ ?_ v)
  · rintro _ ⟨x,hx,rfl⟩
    exact not_ne_iff.mp (mt (regular_iff hf p hx.2).mpr hx.1.2)
  · rintro _ ⟨x,hx,rfl⟩ he
    obtain ⟨y, hy, hy', hy''⟩ := ((mem_closure_iff_frequently.mp hx.1.1).and_eventually
      ((e.open_source.eventually_mem hx.2).and ((e.continuousAt hx.2).eventually he))).exists
    exact ((regular_iff hf p hy').mp hy) hy''

end KahlerRigidity.CheegerColding.HolomorphicImage

