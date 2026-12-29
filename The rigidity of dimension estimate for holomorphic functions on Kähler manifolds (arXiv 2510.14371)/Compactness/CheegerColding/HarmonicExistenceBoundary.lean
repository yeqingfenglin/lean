/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Heat/Dirichlet/Boundary/Regularity/
{Equation,HeatFlow}.lean. Here the forcing is smooth on the ambient manifold
and need not have zero trace on the boundary.
-/
import PoincareLib.Geometry.Riemannian.Heat.Dirichlet.Boundary.Regularity.Equation
import PoincareLib.Geometry.Riemannian.ScalarOperators.Divergence.Regularity
import PoincareLib.Analysis.Sobolev.Boundary.Regularity.Tangential
import PoincareLib.Analysis.Elliptic.Regularity.Sobolev.Density

/-!
# Sobolev regularity of the Dirichlet correction for smooth boundary data

After flattening the boundary, the right hand side is a smooth function
multiplied by the coordinate volume density. Localizing the right hand side
in the ambient chart gives every Sobolev order up to the flat boundary.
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

private theorem correction_divergence
    (e : OpenPartialHomeomorph E M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (χ : M → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ e.target)
    (hflat : ∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0)
    {W : Set E} (hW : IsOpen W) (hWc : IsCompact (closure W))
    (hWs : closure W ⊆ e.source) (hone : ∀ z ∈ W, χ (e z) = 1)
    (B : NirenbergEuclidean.SmoothEllipticBilinearForm n univ)
    (hBA : EqOn B.a (divergenceCoefficients g e) W)
    (hBρ : EqOn B.c (g.pullbackVolumeDensity e) W)
    (u : H1Zero D Ω) {q : M → ℝ}
    (J : Lp ℝ 2 g.volumeMeasure) (haeJ : (J : M → ℝ) =ᵐ[g.volumeMeasure] q)
    (hsol : ∀ w : H1Zero D Ω,
      ⟪u, w⟫_ℝ - ⟪toL2 D Ω u, toL2 D Ω w⟫_ℝ = ⟪J, toL2 D Ω w⟫_ℝ) :
    let F := chartPullback e (fun y => χ y * toL2 D Ω u y)
    let G := chartPullback e (fun y => χ y * q y)
    let H := {z : E | 0 < z 0}
    Weak.MemW01p 2 F H ∧
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W ∩ H →
        (∫ z in W ∩ H, ∑ i, ∑ j, B.a z i j *
          Euclidean.chosenWeakPartial' 2 j F (W ∩ H) z *
          fderiv ℝ φ z (EuclideanSpace.single i 1)) =
        ∫ z in W ∩ H, (B.c z * G z) * φ z := by
  let F := chartPullback e (fun y => χ y * toL2 D Ω u y)
  let H : Set E := {z | 0 < z 0}
  have hH : IsOpen H := BoundaryTangential.isOpen_halfSpace
  have hWH : IsOpen (W ∩ H) := hW.inter hH
  obtain ⟨hu0, p, hp, hw, _, _, heq⟩ := weakSolution_localized_divergence
    e he hei χ hχ hc hs hflat hW hWc hWs hone u J hsol
  have hu1 := Euclidean.MemW1p.mono_set hWH inter_subset_right hu0.1
  have hchosen (j : Fin n) : Euclidean.chosenWeakPartial' 2 j F (W ∩ H) =ᵐ[volume.restrict (W ∩ H)]
      p j := by
    exact Weak.HasWeakPartialDeriv.ae_eq hWH
      (Euclidean.chosenWeakPartial'_isWeakPartial_of_mem hu1 j)
      ((hw j).restrict hWH inter_subset_right)
      ((Euclidean.chosenWeakPartial'_memLp_of_mem hu1 j).locallyIntegrable (by norm_num))
      (((hp j).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).locallyIntegrable
        (by norm_num))
  refine ⟨hu0, ?_⟩
  intro φ hφ hφc hφs
  calc
    _ = ∫ z in W ∩ H, ∑ i, ∑ j, divergenceCoefficients g e z i j * p j z *
        fderiv ℝ φ z (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hWH.measurableSet, eventually_all.mpr hchosen] with z hz hpz
      dsimp only [F, H] at hpz
      simp only [hBA hz.1, hpz]
    _ = _ := heq φ hφ hφc hφs
    _ = _ := by
      have ha := g.ae_comp_on_compact e he hei hWc hWs haeJ
      have hsub : W ∩ H ⊆ closure W := inter_subset_left.trans subset_closure
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hWH.measurableSet,
        ae_restrict_of_ae_restrict_of_subset hsub ha] with z hz hq
      simp only [hBρ hz.1, chartPullback_apply e _ (hWs (subset_closure hz.1)),
        hone z hz.1, one_mul, hq]

/-- All finite boundary Sobolev orders of a zero-trace correction with
ambient smooth forcing on a relatively compact smooth domain. -/
theorem correction_local_memWkp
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
      ∀ r : ℕ, Euclidean.MemWkp r 2
        (chartPullback e (fun y => χ y * toL2 D Ω u y))
        (V ∩ {z : E | 0 < z 0}) := by
  obtain ⟨e, χ, W, hx, hxW, hW, hWc, hWs, he, hei, hχ, hc, hs, hone, hflat, _⟩ :=
    exists_local_memWkp_two_of_weakSolution D S x
  obtain ⟨U, hU, hxU, hUW, hUc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e.symm x)) hW (singleton_subset_iff.mpr hxW)
  have hUW' : U ⊆ W := subset_closure.trans hUW
  have hUs : closure U ⊆ e.source := hUW.trans (subset_closure.trans hWs)
  obtain ⟨B, hBA, hBρ⟩ := exists_elliptic_form_on_compact (g := g) e he hei hUc hUs
  obtain ⟨V, hV, hxV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e.symm x)) hU hxU
  refine ⟨e, χ, V, hx, hxV (mem_singleton _), hV, hVc,
    hVU.trans (subset_closure.trans hUs), he, hei, hχ, hc, hs,
    fun z hz => hone z (hUW' (hVU (subset_closure hz))), hflat, ?_⟩
  let H : Set E := {z | 0 < z 0}
  have hH : IsOpen H := BoundaryTangential.isOpen_halfSpace
  have hUHc : IsCompact (closure (U ∩ H)) :=
    hUc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  obtain ⟨hu0, heq⟩ := correction_divergence e he hei χ hχ hc hs hflat
    hU hUc hUs (fun z hz => hone z (hUW' hz)) B
    (hBA.mono subset_closure) (hBρ.mono subset_closure) u J haeJ hsol
  let Q := fun y => χ y * q y
  have hQ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ Q := hχ.mul hqs
  have hQc : HasCompactSupport Q := hc.mul_right
  have hQs : tsupport Q ⊆ e.target := tsupport_mul_subset_left.trans hs
  intro r
  have hG : Euclidean.MemWkp r 2 (chartPullback e Q) univ :=
    Euclidean.MemWkp_of_smooth_compactSupport isOpen_univ
      (contDiff_chartPullback e he hQ hQc hQs)
      (hasCompactSupport_chartPullback e hQc hQs) (subset_univ _) (by norm_num) r
  have hf := BoundaryLocalization.memWkp_mul_smooth_of_isCompact_closure r
    (hU.inter hH) hUHc (hG.mono_set (by norm_num) (hU.inter hH) (subset_univ _)) B.smooth_c
  exact (BoundaryTangential.memWkp_add_two_of_local_weakEquation r B hU hV hVc hVU
    hu0 hf heq).le_succ.le_succ

end CheegerColding
