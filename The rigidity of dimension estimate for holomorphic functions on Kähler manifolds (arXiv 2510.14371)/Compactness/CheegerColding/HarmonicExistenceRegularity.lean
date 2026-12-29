/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Heat/Dirichlet/Boundary/Regularity/
{Continuous,Representative}.lean. This version gives a continuous correction for
the scalar Poisson equation with smooth right hand side.
-/
import CheegerColding.HarmonicExistenceBoundary
import PoincareLib.Analysis.Sobolev.Boundary.Embedding.Continuous
import PoincareLib.Analysis.Elliptic.Regularity.Sobolev.Embedding.SmoothRepresentative
import PoincareLib.Geometry.Riemannian.Elliptic.Dirichlet.SmoothRepresentative
import PoincareLib.Geometry.Riemannian.Elliptic.Dirichlet.CoordinateRepresentative

/-!
# Continuous zero boundary values for the harmonic correction

The flattened Sobolev functions have continuous zero extensions in each
chart. Uniqueness of continuous representatives glues them to a global
continuous function, smooth on the open domain.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12

open Set Filter MeasureTheory PoincareMT
open PoincareMT.LeviCivitaData.Dirichlet PoincareMT.LeviCivitaData.Dirichlet.Boundary
open Poincare.Analysis.Sobolev
open scoped Manifold ContDiff Topology InnerProductSpace

namespace CheegerColding

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T3Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : LeviCivitaData g} {Ω : Set M}

local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem correction_local_continuous
    (S : Poincare.Manifold.SmoothDomain n Ω)
    (u : H1Zero D Ω) {q : M → ℝ} (hqs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q)
    (J : Lp ℝ 2 g.volumeMeasure) (haeJ : (J : M → ℝ) =ᵐ[g.volumeMeasure] q)
    (hsol : ∀ w : H1Zero D Ω,
      ⟪u, w⟫_ℝ - ⟪toL2 D Ω u, toL2 D Ω w⟫_ℝ = ⟪J, toL2 D Ω w⟫_ℝ)
    (x : closure Ω) :
    ∃ (e : OpenPartialHomeomorph E M) (χ : M → ℝ) (V : Set E),
      (x : M) ∈ e.target ∧ e.symm x ∈ V ∧ IsOpen V ∧
      IsCompact (closure V) ∧ closure V ⊆ e.source ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ e.target ∧ (∀ z ∈ V, χ (e z) = 1) ∧
      (∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0) ∧
      ∃ F : E → ℝ,
        Continuous F ∧ ContDiffOn ℝ ∞ F (V ∩ {z : E | 0 < z 0}) ∧
        (chartPullback e (fun y => χ y * toL2 D Ω u y)
          =ᵐ[volume.restrict (V ∩ {z : E | 0 < z 0})] F) ∧
        ∀ z : E, z 0 ≤ 0 → F z = 0 := by
  obtain ⟨e, χ, W, hx, hxW, hW, hWc, hWs, he, hei, hχ, hc, hs, hone, hflat, hreg⟩ :=
    correction_local_memWkp S u hqs J haeJ hsol x
  obtain ⟨V, hV, hxV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e.symm x)) hW (singleton_subset_iff.mpr hxW)
  obtain ⟨ψ, hψ, hψc, _, hψone, hψs⟩ :=
    NirenbergEuclidean.SmoothEllipticBilinearForm.exists_cutoff hVc hW hVW
  have hVW' : V ⊆ W := subset_closure.trans hVW
  refine ⟨e, χ, V, hx, hxV (mem_singleton _), hV, hVc,
    hVW.trans (subset_closure.trans hWs), he, hei, hχ, hc, hs,
    fun z hz => hone z (hVW' hz), hflat, ?_⟩
  let U := chartPullback e (fun y => χ y * toL2 D Ω u y)
  let H : Set E := {z | 0 < z 0}
  have hH : IsOpen H := BoundaryTangential.isOpen_halfSpace
  have hVH : IsOpen (V ∩ H) := hV.inter hH
  have hu0 : Weak.MemW01p 2 U H := memW01p_chartPullback_toL2 e he hei χ hχ hc hs hflat u
  have hw0 := BoundaryTangential.memW01p_mul_smooth hH hu0 hψ hψc
  have hwk := BoundaryLocalization.memWkp_mul_smooth_of_tsupport_subset (n + 1)
    hH hW (hreg (n + 1)) hψ hψc hψs
  obtain ⟨F, hF, hUF, hzero⟩ := BoundaryEmbedding.exists_continuous_zero_extension
    hψc.mul_right hw0 hwk
  have hUFV : U =ᵐ[volume.restrict (V ∩ H)] F := by
    filter_upwards [ae_restrict_of_ae hUF, ae_restrict_mem hVH.measurableSet] with z hz hzV
    change H.indicator (ψ * U) z = F z at hz
    simpa only [indicator_of_mem hzV.2, Pi.mul_apply, hψone z (subset_closure hzV.1), one_mul] using hz
  have huV (r : ℕ) : Euclidean.MemWkp r 2 U (V ∩ H) :=
    (hreg r).mono_set (by norm_num) hVH (inter_subset_inter_left _ hVW')
  obtain ⟨G, hG, hUG⟩ := EuclideanIteratedEmbedding.contDiffOn_of_forall_memWkp_two hVH huV
  have hFG : EqOn F G (V ∩ H) :=
    Measure.eqOn_open_of_ae_eq (hUFV.symm.trans hUG) hVH hF.continuousOn hG.continuousOn
  exact ⟨F, hF, hG.congr hFG, hUFV, hzero⟩

omit [NeZero n] in
private theorem exists_zero_extended_representative_of_local
    (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω)) (v : Lp ℝ 2 g.volumeMeasure)
    (hlocal : ∀ x ∈ closure Ω, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∃ F : M → ℝ, ContinuousOn F V ∧
        ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ F (V ∩ Ω) ∧
        F =ᵐ[g.volumeMeasure.restrict (V ∩ Ω)] (v : M → ℝ) ∧
        ∀ y ∈ V, y ∉ Ω → F y = 0) :
    ∃ F : M → ℝ, Continuous F ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ F Ω ∧
      HasCompactSupport F ∧ tsupport F ⊆ closure Ω ∧
      F =ᵐ[g.volumeMeasure.restrict Ω] (v : M → ℝ) ∧
      ∀ x : M, x ∉ Ω → F x = 0 := by
  classical
  let : g.volumeMeasure.IsOpenPosMeasure := volumeMeasure_isOpenPosMeasure
  obtain ⟨U, hUs, hUae⟩ := exists_smooth_representative_of_local hΩ v (by
    intro x hx
    obtain ⟨V, hV, hxV, F, -, hFs, hFae, -⟩ := hlocal x (subset_closure hx)
    exact ⟨V ∩ Ω, hV.inter hΩ, ⟨hxV, hx⟩, inter_subset_right, F, hFs, hFae⟩)
  let F : M → ℝ := Ω.indicator U
  have hzero (x : M) (hx : x ∉ Ω) : F x = 0 := indicator_of_notMem hx U
  have hs : tsupport F ⊆ closure Ω := by
    apply closure_mono
    intro x hx
    by_contra hn
    exact hx (hzero x hn)
  have hcontinuous : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ closure Ω
    · obtain ⟨V, hV, hxV, G, hGc, hGs, hGae, hGzero⟩ := hlocal x hx
      have hUG : EqOn U G (V ∩ Ω) :=
        Measure.eqOn_open_of_ae_eq
          (Filter.EventuallyEq.trans
            (ae_restrict_of_ae_restrict_of_subset inter_subset_right hUae) hGae.symm)
          (hV.inter hΩ) (hUs.continuousOn.mono inter_subset_right) hGs.continuousOn
      have hFG : F =ᶠ[𝓝 x] G := by
        filter_upwards [hV.mem_nhds hxV] with y hy
        by_cases hyΩ : y ∈ Ω
        · exact (indicator_of_mem hyΩ U).trans (hUG ⟨hy, hyΩ⟩)
        · rw [hzero y hyΩ, hGzero y hy hyΩ]
      exact (hGc.continuousAt (hV.mem_nhds hxV)).congr_of_eventuallyEq hFG
    · have hFzero : F =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        exact hzero y (fun hyΩ => hy (subset_closure hyΩ))
      exact continuousAt_const.congr_of_eventuallyEq hFzero
  refine ⟨F, hcontinuous, hUs.congr ?_,
    hc.of_isClosed_subset isClosed_closure hs, hs, ?_, hzero⟩
  · intro x hx
    exact indicator_of_mem hx U
  · filter_upwards [ae_restrict_mem hΩ.measurableSet, hUae] with x hx hxeq
    exact (indicator_of_mem hx U).trans hxeq

/-- A weak zero-boundary solution for smooth forcing on a smooth domain
has a globally continuous zero extension and a smooth interior representative. -/
theorem exists_continuous_correction
    (S : Poincare.Manifold.SmoothDomain n Ω)
    (u : H1Zero D Ω) {q : M → ℝ} (hqs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q)
    (J : Lp ℝ 2 g.volumeMeasure) (haeJ : (J : M → ℝ) =ᵐ[g.volumeMeasure] q)
    (hsol : ∀ w : H1Zero D Ω,
      ⟪u, w⟫_ℝ - ⟪toL2 D Ω u, toL2 D Ω w⟫_ℝ = ⟪J, toL2 D Ω w⟫_ℝ) :
    ∃ F : M → ℝ, Continuous F ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ F Ω ∧
      HasCompactSupport F ∧ tsupport F ⊆ closure Ω ∧
      F =ᵐ[g.volumeMeasure.restrict Ω] (toL2 D Ω u : M → ℝ) ∧
      ∀ x : M, x ∉ Ω → F x = 0 := by
  apply exists_zero_extended_representative_of_local S.isOpen S.isCompact_closure
    (toL2 D Ω u)
  intro x hx
  obtain ⟨e, χ, V, hxT, hxV, hV, -, hVs, he, hei, -, -, -, hone, hflat,
    F, hFc, hFs, hae, hzero⟩ := correction_local_continuous S u hqs J haeJ hsol ⟨x, hx⟩
  let H : Set (EuclideanSpace ℝ (Fin n)) := {z | 0 < z 0}
  have hH : IsOpen H := Poincare.Analysis.Sobolev.BoundaryTangential.isOpen_halfSpace
  have hVs' : V ⊆ e.source := subset_closure.trans hVs
  have hVt : e '' V ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source (hVs' hz)
  have himage : e '' V ∩ Ω = e '' (V ∩ H) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzΩ⟩
      exact ⟨z, ⟨hz, (hflat z (hVs' hz)).mp hzΩ⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzH⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (hflat z (hVs' hz)).mpr hzH⟩
  have hcoordinate : F =ᵐ[volume.restrict (V ∩ H)] fun z => toL2 D Ω u (e z) := by
    filter_upwards [hae, ae_restrict_mem (hV.inter hH).measurableSet] with z hz hzV
    rw [chartPullback_apply e _ (hVs' hzV.1), hone z hzV.1, one_mul] at hz
    exact hz.symm
  refine ⟨e '' V, e.isOpen_image_of_subset_source hV hVs',
    ⟨e.symm x, hxV, e.right_inv hxT⟩, fun y => F (e.symm y),
    hFc.comp_continuousOn (e.symm.continuousOn.mono hVt), ?_, ?_, ?_⟩
  · rw [himage]
    apply hFs.contMDiffOn.comp (hei.mono ((image_mono inter_subset_left).trans hVt))
    rintro y ⟨z, hz, rfl⟩
    simpa only [mem_preimage, e.left_inv (hVs' hz.1)] using hz
  · rw [himage]
    exact g.coordinate_representative_ae e he hei (hV.inter hH)
      (inter_subset_left.trans hVs') hcoordinate
  · rintro y ⟨z, hz, rfl⟩ hyΩ
    dsimp only
    rw [e.left_inv (hVs' hz)]
    apply hzero
    exact not_lt.mp (fun h => hyΩ ((hflat z (hVs' hz)).mpr h))

end CheegerColding
