/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
Adapted from PoincareConjecture commit 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/{Toponogov/IndexComparison,
Toponogov/RadialHessian,Hessian/Radial,Hessian/Inverse,Hessian/Distance},
via KahlerRigidity.LiuRadial and KahlerRigidity.LiuDistance.
The covariant product rule adapts the calculation in
PoincareLib/Geometry/Riemannian/MinimalSurface/Sphere/Harmonic/EpsilonRegularity/Flux.
-/
import KahlerRigidity.CoverLift
import KahlerRigidity.LiuContact
import KahlerRigidity.LiuDistance
import PoincareLib.Geometry.Riemannian.Comparison.Volume.Polar.Coverage
import PoincareLib.Geometry.Riemannian.Comparison.Volume.Transverse.Transport

/-!
# Equality in the radial holomorphic Hessian comparison

If an extremal holomorphic function touches the sharp power bound, the
holomorphic sectional curvature along a short minimizing segment from
the pole to the contact point vanishes identically. We retain strictness
in the directional index comparison by integrating the curvature of the
affine comparison field. This works for arbitrary positive degree.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle RealInnerProductSpace

namespace Poincare.ODE.Jacobi

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The parallel translation of the endpoint value suffices in the
curvature test, even when the Jacobi field leaves the radial complex line. -/
theorem IsJacobiSolOn.inner_endpoint_lt_of_directional_index
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F}
    (hsol : IsJacobiSolOn R 0 1 y v)
    (hR : ContinuousOn R (Icc 0 1))
    (hRs : ∀ t, ∀ u w : F, inner ℝ (R t u) w = inner ℝ u (R t w))
    (hRn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ inner ℝ (R t (y 1)) (y 1))
    (hy0 : y 0 = 0)
    (hindex : 0 ≤ indexForm R 0 1
      (y - fun t => t • y 1) (v - fun _ => y 1)
      (y - fun t => t • y 1) (v - fun _ => y 1))
    (hpos : ∃ t ∈ Icc (0 : ℝ) 1, 0 < inner ℝ (R t (y 1)) (y 1)) :
    inner ℝ (v 1) (y 1) < inner ℝ (y 1) (y 1) := by
  let z : ℝ → F := fun t => t • y 1
  let w : ℝ → F := fun _ => y 1
  have hzd (t : ℝ) : HasDerivAt z (w t) t := by
    simpa only [z, w, id_eq, one_smul] using
      (hasDerivAt_id t).smul_const (y 1)
  have hzc : Continuous z := continuous_id.smul continuous_const
  have hwc : Continuous w := continuous_const
  have hint (f f' k k' : ℝ → F)
      (hf : ContinuousOn f (Icc 0 1)) (hf' : ContinuousOn f' (Icc 0 1))
      (hk : ContinuousOn k (Icc 0 1)) (hk' : ContinuousOn k' (Icc 0 1)) :
      IntervalIntegrable (indexIntegrand R f f' k k') volume 0 1 := by
    apply intInt_indexIntegrand <;> rw [uIcc_of_le zero_le_one]
    exacts [hR, hf, hf', hk, hk']
  have hyy := hint y v y v hsol.continuousOn_fst hsol.continuousOn_snd
    hsol.continuousOn_fst hsol.continuousOn_snd
  have hyz := hint y v z w hsol.continuousOn_fst hsol.continuousOn_snd
    hzc.continuousOn hwc.continuousOn
  have hzz := hint z w z w hzc.continuousOn hwc.continuousOn
    hzc.continuousOn hwc.continuousOn
  have hself : indexForm R 0 1 y v y v = inner ℝ (v 1) (y 1) := by
    rw [hsol.indexForm_eq_sub zero_le_one hR hsol.hasDerivWithinAt_fst
      hsol.continuousOn_snd, hy0, inner_zero_right, sub_zero]
  have hcross : indexForm R 0 1 y v z w = inner ℝ (v 1) (y 1) := by
    rw [hsol.indexForm_eq_sub zero_le_one hR
      (fun t _ => (hzd t).hasDerivWithinAt) hwc.continuousOn]
    simp [z]
  have hexpand := indexForm_add_smul hRs hyy hyz hzz (-1)
  have hdiff : y + (-1 : ℝ) • z = y - z := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, neg_smul, one_smul]
    simpa only [Pi.sub_apply] using (sub_eq_add_neg (y t) (z t)).symm
  have hdiff' : v + (-1 : ℝ) • w = v - w := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, neg_smul, one_smul]
    simpa only [Pi.sub_apply] using (sub_eq_add_neg (v t) (w t)).symm
  rw [hdiff, hdiff', hself, hcross] at hexpand
  have hupper : indexForm R 0 1 z w z w < inner ℝ (y 1) (y 1) := by
    obtain ⟨s, hs, hstrict⟩ := hpos
    obtain ⟨r, hr, hr0, hpr⟩ : ∃ r ∈ Icc (0 : ℝ) 1, 0 < r ∧
        0 < inner ℝ (R r (y 1)) (y 1) := by
      rcases hs.1.eq_or_lt with h|h
      · subst s
        have hc : ContinuousOn (fun t => inner ℝ (R t (y 1)) (y 1)) (Icc 0 1) :=
          (hR.clm_apply continuousOn_const).inner continuousOn_const
        have hp := (hc 0 hs).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one)
        have hp' := hp.eventually (lt_mem_nhds hstrict)
        obtain ⟨r, hr, hr'⟩ := (hp'.and (Ioo_mem_nhdsGT zero_lt_one)).exists
        exact ⟨r, Ioo_subset_Icc_self hr', hr'.1, hr⟩
      · exact ⟨s, hs, h, hstrict⟩
    calc
      _ < ∫ _t in (0 : ℝ)..1, inner ℝ (y 1) (y 1) := by
        refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
          zero_lt_one (contOn_indexIntegrand hR hzc.continuousOn hwc.continuousOn
            hzc.continuousOn hwc.continuousOn) continuousOn_const ?_ ⟨r, hr, ?_⟩
        · intro t ht
          apply sub_le_self
          simp only [z, map_smul, real_inner_smul_left, real_inner_smul_right]
          exact mul_nonneg ht.1.le (mul_nonneg ht.1.le (hRn t ⟨ht.1.le, ht.2⟩))
        · apply sub_lt_self
          simp only [z, map_smul, real_inner_smul_left, real_inner_smul_right]
          exact mul_pos hr0 (mul_pos hr0 hpr)
      _ = _ := by simp
  change 0 ≤ indexForm R 0 1 (y - z) (v - w) (y - z) (v - w) at hindex
  linarith

end Poincare.ODE.Jacobi

namespace PoincareMT

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}

/-- The curvature numerator in the plane of the velocity and its image by F. -/
def parallelCurvature (D : LeviCivitaData g)
    (F : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x)
    (q : ℝ → M) (t : ℝ) : ℝ :=
  let u := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1
  g.inner (q t) (D.curvature (q t) (F (q t) u) u u) (F (q t) u)

end PoincareMT

namespace PoincareMT.Conjugate

open ConnectionAlongCurve ConnectionVariation CoordinateExponential ConjugateFrame
open ConjugateVariation Poincare.ODE.Jacobi

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}

set_option maxHeartbeats 1000000 in
/-- A Jacobi field vanishing at the pole and ending at `F γ′(1)` has
terminal pairing strictly below its squared terminal length if the
curvature in the transported direction is positive somewhere. -/
theorem jacobi_inner_lt_of_parallel_positive
    (D : LeviCivitaData g) {q : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → TangentSpace (𝓡 n) (q t)} {a b C : ℝ}
    (ha : a < 0) (hb : 1 < b)
    (hI : IsOpen I) (hgeo : g.IsGeodesicOn q I) (hsub : Icc a b ⊆ I)
    (hJ : ∀ t ∈ I, ContDiffAt ℝ ∞ (chartField q (q t) J) t)
    (hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      manifoldCovDerivAlong g q (manifoldCovDerivAlong g q J 1) 1 t =
        -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
    (hJ0 : J 0 = 0) (hC : 0 < C)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      g.tangentNorm (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = C)
    (hmin : g.edist (q 0) (q 1) = ENNReal.ofReal C)
    {F : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    (hF : RadialParallelNonneg D F)
    (hJF : J 1 = F (q 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 1 1))
    (hpos : ∃ t ∈ Icc (0 : ℝ) 1, 0 < parallelCurvature D F q t) :
    g.inner (q 1) (manifoldCovDerivAlong g q J 1 1) (J 1) <
      g.inner (q 1) (J 1) (J 1) := by
  classical
  have hab : a < b := ha.trans (zero_lt_one.trans hb)
  have h01 : Icc (0 : ℝ) 1 ⊆ Ioo a b :=
    fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have h01' : Icc (0 : ℝ) 1 ⊆ Icc a b := h01.trans Ioo_subset_Icc_self
  have hq : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I :=
    fun t ht => (Conjugate.Realization.contMDiffAt_of_isGeodesicOn hgeo ht).contMDiffWithinAt
  have hqt := fun t ht => hq.contMDiffAt (hI.mem_nhds (show t ∈ I from ht))
  obtain ⟨P, hi, hP, hp⟩ := exists_orthonormal_parallel_transport g hab hI hq hsub
  let A := coefficient g q P
  let R := fun t => if t ∈ Ioo a b then A t else 0
  let y := fun t => (P t).inverse (J t)
  let v := fun t => (P t).inverse (manifoldCovDerivAlong g q J 1 t)
  have hRt (t : ℝ) (ht : t ∈ Ioo a b) : R t = A t := if_pos ht
  have hAt (t : ℝ) (ht : t ∈ Icc a b) (u : EuclideanSpace ℝ (Fin n)) :
      A t u = (P t).inverse (D.curvature (q t) (P t u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) :=
    chartCoefficient_apply D P (mem_extChartAt_source _) (hqt t (hsub ht)) u
  have hRc : ContinuousOn R (Icc 0 1) := by
    intro t ht
    have hs := contDiffAt_coefficient D hI hq (hsub (h01' ht))
      (hi t (h01' ht)) (fun u => (hP t (h01' ht) u).1)
    have heq : R =ᶠ[𝓝 t] A := by
      filter_upwards [isOpen_Ioo.mem_nhds (h01 ht)] with s hs
      exact hRt s hs
    exact (hs.congr_of_eventuallyEq heq).continuousAt.continuousWithinAt
  have hRs : ∀ t, ∀ u w : EuclideanSpace ℝ (Fin n),
      inner ℝ (R t u) w = inner ℝ u (R t w) := by
    intro t u w
    by_cases ht : t ∈ Ioo a b
    · have ht' := Ioo_subset_Icc_self ht
      rw [hRt t ht, ← hp t ht', ← hp t ht', hAt t ht', hAt t ht',
        (hi t ht').self_apply_inverse, (hi t ht').self_apply_inverse]
      exact curvature_jacobi_symm D _ _ _ _
    · simp only [R, if_neg ht, zero_apply, inner_zero_left, inner_zero_right]
  have hpair (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      inner ℝ (R t (y 1)) (y 1) = parallelCurvature D F q t := by
    have hy : P t (y 1) = F (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
      simp only [y, hJF]
      exact hF.transport hab hI hgeo hq hsub hi hP (h01' ⟨zero_le_one, le_rfl⟩) (h01' ht)
    rw [hRt t (h01 ht), ← hp t (h01' ht), hAt t (h01' ht),
      (hi t (h01' ht)).self_apply_inverse, hy]
    rfl
  have hRn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ inner ℝ (R t (y 1)) (y 1) :=
    fun t ht => (hpair t ht).symm ▸ hF.nonneg _ _
  obtain ⟨r, hr, hpr⟩ := hpos
  have hstrict : 0 < inner ℝ (R r (y 1)) (y 1) := by rw [hpair r hr]; exact hpr
  have hyd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt y (v t) t :=
    inverse_manifold_parallel_hasDerivAt g hab ht hi (hqt t (hsub ht))
      (hP t ht) ((hJ t (hsub ht)).differentiableAt (by simp))
  have hys : ContDiffOn ℝ ∞ y (Ioo a b) := by
    intro t ht
    exact (contDiffAt_inverse_frame_field (hi t (Ioo_subset_Icc_self ht))
      (hqt t (hsub (Ioo_subset_Icc_self ht)))
      (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
      (hJ t (hsub (Ioo_subset_Icc_self ht)))).contDiffWithinAt
  have hsol : IsJacobiSolOn R 0 1 y v := by
    constructor
    · exact fun t ht => (hyd t (h01' ht)).hasDerivWithinAt
    · intro t ht
      have hDJ := contDiffAt_chartField_covDeriv g hI hq hJ
        (hsub (h01' ht)) (mem_extChartAt_source _)
      have hd := inverse_manifold_parallel_hasDerivAt g hab (h01' ht) hi
        (hqt t (hsub (h01' ht))) (hP t (h01' ht))
        (hDJ.differentiableAt (by simp))
      rw [hjac t ht, map_neg] at hd
      have heq := hAt t (h01' ht) ((P t).inverse (J t))
      rw [(hi t (h01' ht)).self_apply_inverse] at heq
      rw [← heq, ← hRt t (h01 ht)] at hd
      exact hd.hasDerivWithinAt
  have hy0 : y 0 = 0 := by simp [y, hJ0]
  let W : ℝ → EuclideanSpace ℝ (Fin n) := y - fun t => t • y 1
  let W' : ℝ → EuclideanSpace ℝ (Fin n) := v - fun _ => y 1
  let V : ℝ → EuclideanSpace ℝ (Fin n) := fun t => P t (W t)
  have hWs : ContDiffOn ℝ ∞ W (Ioo a b) :=
    hys.sub ((contDiff_id.smul contDiff_const).contDiffOn)
  have hWd (t : ℝ) (ht : t ∈ Icc a b) : deriv W t = W' t := by
    simpa only [W, W', Pi.sub_apply, id_eq, one_smul] using
      ((hyd t ht).sub ((hasDerivAt_id t).smul_const (y 1))).deriv
  have hVs : ∀ t ∈ Ioo a b, ContDiffAt ℝ ∞ (chartField q (q t) V) t := by
    intro t ht
    exact contDiffAt_frame_field (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
      (hWs.contDiffAt (isOpen_Ioo.mem_nhds ht))
  have hindex := Realization.index_nonneg_of_minimizing g D
    (a := 0) (c := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    isOpen_Ioo h01 (fun t ht => hgeo t (hsub (Ioo_subset_Icc_self ht)))
    hVs hVs rfl (by simp [V, W, hy0]) (by simp [V, W]) hC hspeed
    (by simpa only [sub_zero, one_mul] using hmin)
  have heq (t : ℝ) (ht : t ∈ Icc 0 1) :
      intrinsicIndexIntegrand g D q V t = indexIntegrand R W W' W W' t := by
    rw [indexIntegrand_frame_field D (h01 ht) hi (hqt t (hsub (h01' ht)))
      (hP t (h01' ht)) (hp t (h01' ht))
      (hWs.contDiffAt (isOpen_Ioo.mem_nhds (h01 ht)))]
    simp only [indexIntegrand, hWd t (h01' ht), hRt t (h01 ht), A]
  have hWc : ContinuousOn W (Icc 0 1) := hWs.continuousOn.mono h01
  have hWc' : ContinuousOn W' (Icc 0 1) := hsol.continuousOn_snd.sub continuousOn_const
  have hIc : ContinuousOn (intrinsicIndexIntegrand g D q V) (Icc 0 1) :=
    (contOn_indexIntegrand hRc hWc hWc' hWc hWc').congr
      (fun t ht => heq t ht)
  have hIi : IntervalIntegrable (intrinsicIndexIntegrand g D q V) volume 0 1 :=
    hIc.intervalIntegrable_of_Icc zero_le_one
  have hhalf₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf₁ : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hIi.mono_set (by
      simpa only [uIcc_of_le hhalf₀, uIcc_of_le zero_le_one] using
        Icc_subset_Icc le_rfl hhalf₁))
    (hIi.mono_set (by
      simpa only [uIcc_of_le hhalf₁, uIcc_of_le zero_le_one] using
        Icc_subset_Icc hhalf₀ le_rfl))] at hindex
  have hidx : 0 ≤ indexForm R 0 1 W W' W W' := by
    convert hindex using 1
    exact intervalIntegral.integral_congr fun t ht =>
      (heq t (by simpa only [uIcc_of_le zero_le_one] using ht)).symm
  have hbound := hsol.inner_endpoint_lt_of_directional_index hRc hRs hRn hy0 hidx ⟨r, hr, hstrict⟩
  have ht1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hvP : P 1 (v 1) = manifoldCovDerivAlong g q J 1 1 := by
    simp only [v]
    exact (hi 1 (h01' ht1)).self_apply_inverse _
  have hyP : P 1 (y 1) = J 1 := by
    simp only [y]
    exact (hi 1 (h01' ht1)).self_apply_inverse _
  calc
    g.inner (q 1) (manifoldCovDerivAlong g q J 1 1) (J 1) =
        inner ℝ (v 1) (y 1) := by rw [← hvP, ← hyP, hp 1 (h01' ht1)]
    _ < inner ℝ (y 1) (y 1) := hbound
    _ = g.inner (q 1) (J 1) (J 1) := by rw [← hyP, hp 1 (h01' ht1)]

end PoincareMT.Conjugate

namespace PoincareMT.RiemannianMetric.Hessian

open ConnectionVariation ConnectionAlongCurve CoordinateExponential
open Toponogov

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

set_option maxHeartbeats 1200000 in
/-- The radial Hessian quadratic is strictly below the metric in the
single endpoint direction obtained from `F` and the radial velocity. -/
theorem radial_pairing_lt_of_parallel_positive [T2Space M]
    (g : RiemannianMetric n M) (D : LeviCivitaData g)
    {F : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    (hF : RadialParallelNonneg D F)
    {e : EuclideanSpace ℝ (Fin n) → M} {R : ℝ}
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.pullbackCoefficients e 0 a b = inner ℝ a b)
    (hradial : ∀ v ∈ Metric.ball 0 R,
      g.IsGeodesicOn (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hv0 : v ≠ 0)
    (hi : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e v))
    (hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖)
    (w : EuclideanSpace ℝ (Fin n))
    (hw : mfderiv (𝓡 n) (𝓡 n) e v w = F (e v) (mfderiv (𝓡 n) (𝓡 n) e v v))
    (hpos : ∃ t ∈ Icc (0 : ℝ) 1,
      0 < parallelCurvature D F (fun r : ℝ => e (r • v)) t) :
    g.pullbackCoefficients e v
        (w + coordinateChristoffel (g.pullbackCoefficients e) v v w) w <
      g.pullbackCoefficients e v w w := by
  obtain ⟨S, a, _, h0, ha, _, hdom⟩ := exists_radial_variation_rectangle hv w
  let q : ℝ → M := fun r => e (r • v)
  let J : (r : ℝ) → TangentSpace (𝓡 n) (q r) := fun r =>
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (r • (v + s • w))) 0 1
  have htime (r : ℝ) (hr : r ∈ Ioo (-a) a) : r • v ∈ Metric.ball 0 R := by
    simpa only [zero_smul, add_zero] using hdom 0 h0 r hr
  have hqgeo : g.IsGeodesicOn q (Ioo (-a) a) :=
    fun r hr => hradial v hv r (htime r hr)
  have hJ : ∀ r ∈ Ioo (-a) a, ContDiffAt ℝ ∞ (chartField q (q r) J) r :=
    fun r hr => contDiffAt_chartField_radialVariation_of_ball he v w (htime r hr)
  have hzero : (0 : ℝ) ∈ Ioo (-a) a := by constructor <;> linarith
  have hspeed0 :
      g.tangentNorm (q 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = ‖v‖ := by
    have hvel := radial_velocity_eq_differential v
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds (htime 0 hzero))).mdifferentiableAt
        (by simp))
    change g.tangentNorm (e ((0 : ℝ) • v))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = ‖v‖
    rw [hvel]
    change Real.sqrt (g.pullbackCoefficients e ((0 : ℝ) • v) v v) = ‖v‖
    rw [zero_smul, hnorm, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  have hspeed : ∀ r ∈ Icc (0 : ℝ) 1,
      g.tangentNorm (q r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) = ‖v‖ := by
    intro r hr
    have ht : r ∈ Ioo (-a) a := by constructor <;> linarith [hr.1, hr.2]
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-a) a).isPreconnected
      (fun s hs => (hqgeo.hasDerivAt_tangentNorm_zero hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hqgeo.hasDerivAt_tangentNorm_zero hs).deriv) ht hzero
    exact hconst.trans hspeed0
  have hjac : ∀ r ∈ Icc (0 : ℝ) 1,
      manifoldCovDerivAlong g q (manifoldCovDerivAlong g q J 1) 1 r =
        -D.curvature (q r) (J r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) := by
    intro r hr
    exact eq_neg_of_add_eq_zero_left (g.radialVariation_jacobi D he hradial hv w hr)
  have hsub : Icc (-a / 2) ((a + 1) / 2) ⊆ Ioo (-a) a := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hfield := radialVariation_field_one v w
    ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp))
  change J 1 = mfderiv (𝓡 n) (𝓡 n) e v w at hfield
  have hJF : J 1 = F (q 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 1 1) := by
    have ht : (1 : ℝ) ∈ Ioo (-a) a := by constructor <;> linarith
    have hvel := radial_velocity_eq_differential v
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds (htime 1 ht))).mdifferentiableAt (by simp))
    have heq := congrArg (fun z : EuclideanSpace ℝ (Fin n) =>
      (show EuclideanSpace ℝ (Fin n) from F (e z) (mfderiv (𝓡 n) (𝓡 n) e z v)))
      (one_smul ℝ v)
    rw [hfield, hw]
    exact heq.symm.trans (congrArg (F (q 1)) hvel.symm)
  have hbound := Conjugate.jacobi_inner_lt_of_parallel_positive D
    (by linarith : -a / 2 < 0) (by linarith : 1 < (a + 1) / 2)
    isOpen_Ioo hqgeo hsub hJ hjac
    (radialVariation_field_zero e v w) (norm_pos_iff.mpr hv0) hspeed
    (by simpa only [q, zero_smul, one_smul] using hmin) hF hJF hpos
  rw [radialVariation_endpoint_pairing_eq g he hv hi w, hfield] at hbound
  have hpair := congrArg (fun z : EuclideanSpace ℝ (Fin n) => g.inner (e z)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w))
      (one_smul ℝ v)
  exact hbound.trans_eq hpair

end PoincareMT.RiemannianMetric.Hessian

open PoincareMT
namespace KahlerRigidity.Liu

open PoincareMT.RiemannianMetric PoincareMT.CoordinateExponential
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : LeviCivitaData g}

set_option maxHeartbeats 1200000 in
/-- Keep the differential square which cancels the radial direction. -/
theorem inverse_radius_bound_strict [T2Space M]
    {F : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    (hF : RadialParallelNonneg D F)
    {e : EuclideanSpace ℝ (Fin n) → M} {R : ℝ}
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.pullbackCoefficients e 0 a b = inner ℝ a b)
    (hradial : ∀ v ∈ Metric.ball 0 R,
      g.IsGeodesicOn (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    (B : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (heB : EqOn e B B.source)
    (hB : ContMDiffOn (𝓡 n) (𝓡 n) ∞ B B.source)
    (hBi : ContMDiffOn (𝓡 n) (𝓡 n) ∞ B.symm B.target)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hvB : v ∈ B.source)
    (hv0 : v ≠ 0)
    (hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖)
    (w : TangentSpace (𝓡 n) (e v))
    (hw : w = F (e v) (mfderiv (𝓡 n) (𝓡 n) e v v))
    (hpos : ∃ t ∈ Icc (0 : ℝ) 1,
      0 < parallelCurvature D F (fun r : ℝ => e (r • v)) t) :
    ‖v‖ * D.hessian (fun y => ‖B.symm y‖) (e v) w w +
      (mvfderiv (𝓡 n) (fun y => ‖B.symm y‖) (e v) w)^2 <
      g.inner (e v) w w := by
  have hD : B.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨hB.mdifferentiableOn (by simp), hBi.mdifferentiableOn (by simp)⟩
  have heq : e =ᶠ[𝓝 v] B :=
    Filter.eventuallyEq_of_mem (B.open_source.mem_nhds hvB) heB
  have hiB : (mfderiv (𝓡 n) (𝓡 n) B v).IsInvertible := ⟨hD.mfderiv hvB, rfl⟩
  have hi : (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := by
    rw [heq.mfderiv_eq]
    exact hiB
  have hcoeff : g.pullbackCoefficients e =ᶠ[𝓝 v] g.pullbackCoefficients B := by
    filter_upwards [eventually_eventually_nhds.mpr heq] with y hy
    change e =ᶠ[𝓝 y] B at hy
    unfold pullbackCoefficients
    rw [hy.mfderiv_eq, hy.self_of_nhds]
  have hΓ : coordinateChristoffel (g.pullbackCoefficients e) v =
      coordinateChristoffel (g.pullbackCoefficients B) v := by
    funext a b
    simp only [coordinateChristoffel, hcoeff.self_of_nhds, hcoeff.fderiv_eq]
  have hgauss : ∀ᶠ y in 𝓝 v, ∀ z,
      g.pullbackCoefficients B y y z = inner ℝ y z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv, hcoeff] with y hy hcy z
    rw [← hcy]
    exact g.radial_gauss_identity D he hnorm hradial y hy z
  let z := (mfderiv (𝓡 n) (𝓡 n) e v).inverse w
  have hbound := Hessian.radial_pairing_lt_of_parallel_positive
    g D hF he hnorm hradial hv hv0 hi.bijective hmin z
    ((hi.self_apply_inverse w).trans hw) hpos
  have hsq := g.hessian_inverse_radius_sq D B hB hBi hvB hv0 hgauss z
  rw [← heq.mfderiv_eq, ← heq.self_of_nhds, hi.self_apply_inverse] at hsq
  rw [hcoeff.self_of_nhds, hΓ] at hbound
  have hquad : g.pullbackCoefficients B v z z = g.inner (e v) w w := by
    rw [← hcoeff.self_of_nhds]
    change g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v z)
      (mfderiv (𝓡 n) (𝓡 n) e v z) = _
    rw [hi.self_apply_inverse]
  rw [hquad] at hbound
  have hs := smooth_inverse_branch_radius B hBi (B.map_source hvB)
    (by simpa only [B.left_inv hvB] using hv0)
  rw [← heq.self_of_nhds] at hs
  have hmul := D.hessian_mul_at hs hs w w
  simp only [← sq, show B.symm (e v) = v by rw [heq.self_of_nhds, B.left_inv hvB]] at hmul
  linarith only [hmul, hsq, hbound]

/-- For a tail of length L, take the unnormalized terminal velocity and
its complex rotation. The first second derivative is nonpositive, the
second is strictly below L. The radial differential is exactly L. -/
theorem inverse_radius_pair_strict [T2Space M] (K : ParallelComplexStructure D)
    (hsec : RadialParallelNonneg D K.J)
    {e : EuclideanSpace ℝ (Fin n) → M} {R : ℝ}
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.pullbackCoefficients e 0 a b = inner ℝ a b)
    (hradial : ∀ v ∈ Metric.ball 0 R,
      g.IsGeodesicOn (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    (B : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (heB : EqOn e B B.source)
    (hB : ContMDiffOn (𝓡 n) (𝓡 n) ∞ B B.source)
    (hBi : ContMDiffOn (𝓡 n) (𝓡 n) ∞ B.symm B.target)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hvB : v ∈ B.source)
    (hv0 : v ≠ 0)
    (hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖)
    (c : ℝ)
    (hpos : ∃ t ∈ Icc (0 : ℝ) 1,
      0 < parallelCurvature D K.J (fun r : ℝ => e (r • v)) t) :
    let ρ := fun y => c + ‖B.symm y‖
    ∃ V : TangentSpace (𝓡 n) (e v),
      mvfderiv (𝓡 n) ρ (e v) V = ‖v‖ ∧
      D.hessian ρ (e v) V V ≤ 0 ∧
      D.hessian ρ (e v) (K.J (e v) V) (K.J (e v) V) < ‖v‖ := by
  intro ρ
  let V := mfderiv (𝓡 n) (𝓡 n) e v v
  have heq : e =ᶠ[𝓝 v] B :=
    Filter.eventuallyEq_of_mem (B.open_source.mem_nhds hvB) heB
  have hg := g.radial_gauss_identity D he hnorm hradial v hv
  have hV : g.inner (e v) V V = ‖v‖^2 := (hg v).trans (real_inner_self_eq_norm_sq v)
  have hs := smooth_inverse_branch_radius B hBi (B.map_source hvB)
    (by simpa only [B.left_inv hvB] using hv0)
  rw [← heq.self_of_nhds] at hs
  have hr := norm_pos_iff.mpr hv0
  have hd : mvfderiv (𝓡 n) (fun y => ‖B.symm y‖) (e v) V = ‖v‖ := by
    rw [← D.inner_gradient]
    have hgrad : D.gradient (fun y => ‖B.symm y‖) (e v) = ‖v‖⁻¹ • V := by
      unfold V
      rw [heq.mfderiv_eq, heq.self_of_nhds] at hg ⊢
      rw [D.gradient_radial_coordinate B hB hBi hvB hv0 hg, map_smul]
    rw [hgrad, map_smul, smul_apply, smul_eq_mul, hV]
    field_simp
  refine ⟨V, ?_, ?_, ?_⟩
  · unfold ρ
    rw [mvfderiv_fun_add mdifferentiableAt_const (hs.mdifferentiableAt (by simp)),
      mvfderiv_const, zero_add, hd]
  · have ht := inverse_radius_bound (RadialParallelNonneg.identity D)
      he hnorm hradial B heB hB hBi hv hvB hv0 hmin V rfl
    rw [hd, hV] at ht
    unfold ρ
    rw [D.hessian_const_add_at hs]
    exact nonpos_of_mul_nonpos_right (by linarith only [ht] :
      ‖v‖ * D.hessian (fun y => ‖B.symm y‖) (e v) V V ≤ 0) hr
  · have ht := inverse_radius_bound_strict hsec
      he hnorm hradial B heB hB hBi hv hvB hv0 hmin (K.J (e v) V) rfl hpos
    rw [K.isometry, hV] at ht
    unfold ρ
    rw [D.hessian_const_add_at hs]
    apply (mul_lt_mul_iff_of_pos_left hr).mp
    rw [← sq]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_lt ht

end KahlerRigidity.Liu

namespace KahlerRigidity.Liu.ParallelComplexStructure

open PoincareMT.RiemannianMetric PoincareMT.CoordinateExponential

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p x : X} {f : X → ℂ} {C : ℝ}

omit [ConnectedSpace X] in
private theorem log_contact_of_power_bound
    (hf : Continuous f) (hC : 0 < C) (hpx : 0 < dist p x)
    (hbound : ∀ y, ‖f y‖ ≤ C * dist p y ^ d) (heq : ‖f x‖ = C * dist p x ^ d) :
    IsLocalMax (fun y => Real.log (‖f y‖ ^ 2) +
      (-2 * (d : ℝ)) * Real.log (dist p y - 0)) x := by
  have hfn : 0 < ‖f x‖ := by rw [heq]; positivity
  have hdist : ContinuousAt (fun y => dist p y) x := continuousAt_const.dist continuousAt_id
  filter_upwards [hf.norm.continuousAt.eventually (lt_mem_nhds hfn),
    hdist.eventually (lt_mem_nhds hpx)] with y hy hy'
  have h : 0 < dist p y := hy'
  have hlog := Real.log_le_log hy (hbound y)
  rw [Real.log_mul hC.ne' (pow_pos h d).ne', Real.log_pow] at hlog
  simp only [sub_zero, Real.log_pow, heq, Real.log_mul hC.ne' (pow_pos hpx d).ne',
    Nat.cast_ofNat]
  linarith only [hlog]

set_option maxHeartbeats 1500000 in
/-- Every contact point of a sharp power bound sufficiently near the pole
is reached by a minimizing geodesic of constant nonzero speed. The
holomorphic sectional curvature of its tangent complex line vanishes
on the entire closed segment. The radius depends only on the metric
and pole, independently of the degree and function. -/
theorem vanishing_segments_near_pole
    (hc : MetricComplete g) (hd : ∀ y z, dist y z = (g.edist y z).toReal)
    (hsec : RadialParallelNonneg D K.J) (p : X) :
    ∃ R : ℝ, 0 < R ∧ ∀ (f : X → ℂ) (d : ℕ) (C : ℝ) (x : X),
      ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ f →
      (∀ y w, mvfderiv (𝓡 m) f y (K.J y w) = Complex.I * mvfderiv (𝓡 m) f y w) →
      0 < d → 0 < C → 0 < dist p x → dist p x < R →
      (∀ y, ‖f y‖ ≤ C * dist p y ^ d) → ‖f x‖ = C * dist p x ^ d →
      ∃ γ : ℝ → X, γ 0 = p ∧ γ 1 = x ∧
        (∃ I : Set ℝ, IsOpen I ∧ Icc 0 1 ⊆ I ∧ g.IsGeodesicOn γ I) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          let u := mfderiv 𝓘(ℝ, ℝ) (𝓡 m) γ t 1
          g.tangentNorm (γ t) u = dist p x ∧
            D.sectionalCurvature (γ t) u (K.J (γ t) u) = 0 := by
  obtain ⟨L, e, hL, he, he0, hed, hrad⟩ :=
    g.exists_orthonormal_radial_exponential_of_metricComplete hc p zero_lt_one
  have ho := he.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hn := g.pullbackCoefficients_zero_of_orthonormal p ho he0 hed hL
  have hi := isInvertible_mfderiv_zero_of_chart_derivative
    (ho.mdifferentiableAt (by simp)) he0 hed
  obtain ⟨B, h0, hsub, heB, hB, hBi⟩ := exists_smooth_inverse_branch Metric.isOpen_ball he
    (Metric.mem_ball_self zero_lt_one) hi
  obtain ⟨R, hR, hRB⟩ := Metric.mem_nhds_iff.mp (B.open_source.mem_nhds h0)
  refine ⟨min R 1, lt_min hR zero_lt_one, ?_⟩
  intro f d C x hf hlin hdpos hC hpx hsmall hbound heq
  have hcov := Poincare.VolumeComparison.image_localMinimizingSet_eq_ball g p zero_lt_one
    (g.isCompact_closure_ball_of_metricComplete hc p 1) L e hL he0 hed
    (fun v hv => (hrad v hv).1)
  have hx : x ∈ g.ball p 1 := by
    change g.edist p x < ENNReal.ofReal 1
    rw [ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top p x), ← hd]
    exact hsmall.trans_le (min_le_right _ _)
  rw [← hcov] at hx
  obtain ⟨v, ⟨hv, hvmin⟩, hx⟩ := hx
  have hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖ := by
    rw [he0]; exact hvmin
  have hvnorm : dist p x = ‖v‖ := by
    rw [hd, ← hx, ← he0, hmin, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hv0 : v ≠ 0 := norm_pos_iff.mp (hpx.trans_eq hvnorm)
  have hvB : v ∈ B.source := hRB (by
    rw [Metric.mem_ball, dist_zero_right, ← hvnorm]
    exact hsmall.trans_le (min_le_left _ _))
  let γ : ℝ → X := fun t => e (t • v)
  have hγ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • v ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt
      (by simpa only [one_mul, Metric.mem_ball, dist_zero_right] using hv)
  refine ⟨γ, by simpa [γ] using he0, by simpa [γ] using hx,
    ⟨{t : ℝ | t • v ∈ Metric.ball 0 1},
      Metric.isOpen_ball.preimage (continuous_id.smul continuous_const),
      fun t ht => hγ t ht, (hrad v hv).1⟩, ?_⟩
  intro t ht
  dsimp only
  constructor
  · rw [hvnorm]
    exact ((hrad v hv).2 t ht).1
  rw [K.sectional_J]
  suffices h : parallelCurvature D K.J γ t = 0 by
    change parallelCurvature D K.J γ t / _ = 0
    rw [h, zero_div]
  apply le_antisymm _ (hsec.nonneg _ _)
  by_contra! hpos
  have hpair := inverse_radius_pair_strict K hsec he hn (fun z hz => (hrad z hz).1)
    B heB hB hBi hv hvB hv0 hmin 0 ⟨t, ht, hpos⟩
  dsimp only at hpair
  rw [hx] at hpair
  obtain ⟨V,hV,h₁,h₂⟩ := hpair
  have hBv : B v = x := (heB hvB).symm.trans hx
  have hxB : x ∈ B.target := hBv ▸ B.map_source hvB
  let U := B.target ∩ {p}ᶜ
  have hU : IsOpen U := B.open_target.inter isClosed_singleton.isOpen_compl
  have hxU : x ∈ U := ⟨hxB, (dist_pos.mp hpx).symm⟩
  let ρ := fun y => (0 : ℝ) + ‖B.symm y‖
  have hρ : ContMDiffOn (𝓡 m) 𝓘(ℝ, ℝ) ∞ ρ U := by
    apply contMDiffOn_const.add
    intro y hy
    apply (smooth_inverse_branch_radius B hBi hy.1 ?_).contMDiffWithinAt
    intro hzero
    apply hy.2
    change y = p
    rw [← B.right_inv hy.1, hzero, ← heB h0, he0]
  have hval : ρ x = ‖v‖ := by unfold ρ; rw [← hBv, B.left_inv hvB, zero_add]
  have hne : f x ≠ 0 := norm_pos_iff.mp (by rw [heq]; positivity)
  have hm := log_contact_of_power_bound hf.continuous hC hpx hbound heq
  apply K.no_shifted_max hf hlin hne (Nat.cast_pos.mpr hdpos) hpx hU hxU hρ
    (by rw [sub_zero, hvnorm, hval]) _ (V := V) _ hm
  · intro y hy
    have hh := ((hrad _ (hsub (B.map_target hy.1))).2 1 (by simp)).2
    rw [one_smul, heB (B.map_target hy.1), B.right_inv hy.1,
      ENNReal.ofReal_one, mul_one] at hh
    unfold ρ
    rw [sub_zero, zero_add, hd]
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  have hp : 0 < ρ x := by rw [hval, ← hvnorm]; exact hpx
  have hlog := hessian_log D hU hxU hρ hp
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hp)).mp
  rw [mul_zero, mul_add, hlog V, hlog (K.J x V), hV]
  have hess : D.hessian ρ x V V + D.hessian ρ x (K.J x V) (K.J x V) < ‖v‖ :=
    (add_lt_add_of_le_of_lt h₁ h₂).trans_eq (zero_add _)
  have hprod := mul_lt_mul_of_pos_left hess hp
  rw [hval] at hprod
  rw [hval]
  linarith only [hprod, sq_nonneg (mvfderiv (𝓡 m) ρ x (K.J x V))]

end KahlerRigidity.Liu.ParallelComplexStructure

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/-- For every sufficiently small radius the exact order hypothesis gives
a maximum point and a whole minimizing segment of null complex planes. -/
theorem vanishing_segments_of_extremal
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 m) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    {f : holomorphicAlgebra n (X := X)} (hf : f ≠ 0) (hpos : 1 ≤ d)
    (ho : HasOrder (K.coordinates ha hd p).taylor f d)
    (he : sInf (exponents p f.val) = (d : ℝ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      ∃ (x : X) (γ : ℝ → X), dist p x = r ∧ ‖f.val x‖ = maxModulus p f.val r ∧
        γ 0 = p ∧ γ 1 = x ∧
        (∃ I : Set ℝ, IsOpen I ∧ Icc 0 1 ⊆ I ∧ g.IsGeodesicOn γ I) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          let u := mfderiv 𝓘(ℝ, ℝ) (𝓡 m) γ t 1
          g.tangentNorm (γ t) u = r ∧
            D.sectionalCurvature (γ t) u (K.J (γ t) u) = 0 := by
  have hg : (exponents p f.val).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, Real.sInf_empty] at he
    exact (Nat.cast_pos.mpr hpos : 0 < (d : ℝ)).ne he
  have hz : f.val p = 0 := by
    obtain ⟨M,_,hM⟩ := (K.coordinates ha hd p).vanishing_bound (k := 1) f
      (fun b h => ho.1 b (h.trans_le hpos))
    exact norm_le_zero_iff.mp (by simpa using hM.self_of_nhds)
  have hf' : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f.val := f.property
  let : NoncompactSpace X := by
    apply not_compactSpace_iff.mp
    intro h
    exact hf (Subtype.ext (funext fun y => (hf'.apply_eq_of_compactSpace y p).trans hz))
  let : ProperSpace X := proper_of_complete hc hd
  have hne : f.val ≠ 0 := fun h => hf (Subtype.ext h)
  have ht := K.threeCircle ha hc hd hsec p
  have hom (r : ℝ) (hr : 0 < r) :=
    extremal_maxModulus (K.coordinates ha hd p) ht f hf'.continuous hne ho hg he hr
  have hC := maxModulus_pos ht f.property hf'.continuous hne zero_lt_one
  have hbound (x : X) : ‖f.val x‖ ≤ maxModulus p f.val 1 * dist p x ^ d := by
    rcases eq_or_ne p x with rfl|hx
    · simp [hz,zero_pow (show d ≠ 0 by omega)]
    have hdist := dist_pos.mpr hx
    exact ((maxModulus_spec p hf'.continuous hdist).2 x le_rfl).trans_eq (hom _ hdist)
  obtain ⟨R, hR, hseg⟩ := K.vanishing_segments_near_pole hc hd
    ((K.radialParallelNonneg_iff).mpr hsec) p
  refine ⟨R,hR,?_⟩
  intro r hr hrR
  obtain ⟨x,hx,heq⟩ := maxModulus_sphere p f.property hr
  obtain ⟨hs,hl⟩ := K.smooth_and_linear ha hf'
  have hpx : 0 < dist p x := hx.symm ▸ hr
  obtain ⟨γ,hγ,hγ₁,hgeo,hcurv⟩ := hseg f.val d _ x hs hl hpos hC hpx
    (hx.trans_lt hrR) hbound (by rw [hx]; exact heq.symm.trans (hom _ hr))
  rw [hx] at hcurv
  exact ⟨x,γ,hx,heq.symm,hγ,hγ₁,hgeo,hcurv⟩

/-- The equality of the vanishing order and the infimum of growth
exponents in Theorem 2.5 forces a null holomorphic section through the
base point. Only nonnegative holomorphic sectional curvature is used. -/
theorem null_section_of_extremal
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 m) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    {f : holomorphicAlgebra n (X := X)} (hf : f ≠ 0) (hpos : 1 ≤ d)
    (ho : HasOrder (K.coordinates ha hd p).taylor f d)
    (he : sInf (exponents p f.val) = (d : ℝ)) :
    ∃ u : TangentSpace (𝓡 m) p, u ≠ 0 ∧ D.sectionalCurvature p u (K.J p u) = 0 := by
  obtain ⟨R,hR,hseg⟩ := K.vanishing_segments_of_extremal ha hc hd hsec hf hpos ho he
  obtain ⟨_,γ,_,_,hγ,_,_,hcurv⟩ := hseg _ (half_pos hR) (half_lt_self hR)
  obtain ⟨hspeed, hzero⟩ := hcurv 0 (by simp)
  have h : ∃ u : TangentSpace (𝓡 m) (γ 0), u ≠ 0 ∧
      D.sectionalCurvature (γ 0) u (K.J (γ 0) u) = 0 := by
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 m) γ 0 1, ?_, hzero⟩
    intro hu
    rw [hu] at hspeed
    simp [RiemannianMetric.tangentNorm] at hspeed
    exact (half_pos hR).ne hspeed
  rwa [hγ] at h

/-- Under the dimension hypothesis of Theorem 1.6 a nonzero null
direction exists at every point, even without simple connectivity. -/
theorem null_section_at_every_point
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) (q : X) :
    ∃ u : TangentSpace (𝓡 m) q, u ≠ 0 ∧ D.sectionalCurvature q u (K.J q u) = 0 := by
  obtain ⟨f,hf,_,ho,he⟩ := K.extremal_at_every_point ha hc hd hb hn hpos hsize q
  exact K.null_section_of_extremal ha hc hd (fun x v _ => K.sectional_nonneg hb x v)
    hf hpos ho he

/-- The first rigidity gap at every degree if the holomorphic sectional
curvature is strictly positive in all complex directions at one point. -/
theorem dimension_gap_of_positive_point
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    {q : X} (hq : ∀ u : TangentSpace (𝓡 m) q, u ≠ 0 → 0 < D.sectionalCurvature q u (K.J q u))
    (p : X) : Module.finrank ℂ (O n p d) ≤ N₂ n d := by
  by_contra! h
  obtain ⟨u, hu, he⟩ := K.null_section_at_every_point ha hc hd hb hn hpos (p := p) h q
  exact (hq u hu).ne he.symm

end KahlerRigidity.Liu.ParallelComplexStructure

namespace KahlerRigidity.KahlerFactor

/-- A consequence of the unmodified extremal hypothesis on a residual
factor in the iterative splitting argument. -/
theorem Extremal.null_section {n : ℕ} {Y : KahlerFactor n} (h : Y.Extremal) :
    ∃ u : TangentSpace (𝓡 (2*n)) Y.p, u ≠ 0 ∧
      Y.D.sectionalCurvature Y.p u (Y.K.J Y.p u) = 0 := by
  obtain ⟨f,d,hf,hpos,ho,he⟩ := h
  exact Y.K.null_section_of_extremal Y.compatible Y.complete Y.intrinsic
    (fun x v _ => Y.K.sectional_nonneg Y.nonnegative x v) hf hpos ho he

end KahlerRigidity.KahlerFactor

namespace KahlerRigidity.Liu.ParallelComplexStructure

open PoincareMT.ConnectionVariation PoincareMT.ConnectionAlongCurve

variable {m : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

private theorem affine_slope_zero {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ t*a + b) : a = 0 := by
  by_contra ha
  have h' := h ((-b-1)/a)
  rw [div_mul_cancel₀ _ ha] at h'
  linarith

/-- Polarizing the nonnegative bisectional form in the second complex line
upgrades the vanishing of a scalar curvature to the vector Jacobi equation. -/
theorem radial_curvature_zero (hb : K.NonnegativeBisectional)
    (x : X) (u : TangentSpace (𝓡 m) x)
    (h : D.sectionalCurvature x u (K.J x u) = 0) :
    D.curvature x (K.J x u) u u = 0 := by
  have hs : D.curvatureTensor x u (K.J x u) u (K.J x u) = 0 := by
    by_cases hu : u = 0
    · subst u
      rw [map_zero, D.curvatureTensor_zero_first]
    rw [K.sectional_J] at h
    rw [D.curvatureTensor_swap_first, D.curvatureTensor_swap_last, neg_neg]
    exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 (g.pos x u hu).ne')
  have hcross (w : TangentSpace (𝓡 m) x) :
      D.curvatureTensor x u (K.J x u) w (K.J x u) = 0 := by
    have he : D.curvatureTensor x u (K.J x u) u (K.J x w) =
        D.curvatureTensor x u (K.J x u) w (K.J x u) := by
      rw [D.curvatureTensor_swap_last x u (K.J x u) u]
      unfold LeviCivitaData.curvatureTensor
      rw [K.curvature_J, K.skew]
    have hlin : ∀ t : ℝ, 0 ≤ t * (2 * D.curvatureTensor x u (K.J x u) w (K.J x u)) +
        D.curvatureTensor x u (K.J x u) w (K.J x w) := by
      intro t
      have hh := hb x u (t • u + w)
      simp only [map_add, map_smul, D.curvatureTensor_add_third, D.curvatureTensor_add_last,
        D.curvatureTensor_smul_third, D.curvatureTensor_smul_last, hs, he] at hh
      linarith only [hh]
    linarith only [affine_slope_zero hlin]
  let W := D.curvature x (K.J x u) u u
  have hW := hcross (K.J x W)
  rw [D.curvatureTensor_swap_first] at hW
  unfold LeviCivitaData.curvatureTensor at hW
  rw [K.curvature_J, K.isometry, neg_eq_zero] at hW
  by_contra hne
  exact (g.pos x W hne).ne' hW

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- Product rule for the affine comparison field along a parallel field. -/
private theorem affine_derivative {γ : ℝ → X} {t : ℝ}
    (W : (s : ℝ) → TangentSpace (𝓡 m) (γ s))
    (hs : ContDiffAt ℝ ∞ (chartField γ (γ t) W) t)
    (hp : manifoldCovDerivAlong g γ W 1 t = 0) :
    manifoldCovDerivAlong g γ (fun s => s • W s) 1 t = W t := by
  let E := EuclideanSpace ℝ (Fin m)
  have hprod (Γ : E → E →L[ℝ] E →L[ℝ] E) (u Y : ℝ → E) (hY : DifferentiableAt ℝ Y t) :
      covDerivAlong Γ u (fun s => id s • Y s) 1 t = Y t + t • covDerivAlong Γ u Y 1 t := by
    rw [covDerivAlong, fderiv_fun_smul (differentiableAt_id (𝕜 := ℝ)) hY]
    simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply, one_smul,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_smul,
      covDerivAlong, smul_add]
    abel
  have hxt : γ t ∈ (extChartAt (𝓡 m) (γ t)).source := mem_extChartAt_source _
  simp only [manifoldCovDerivAlong, map_smul] at hp ⊢
  unfold chartField at hs
  erw [hprod _ _ _ (hs.differentiableAt (by simp)), map_add, map_smul,
    (isInvertible_mfderiv_extChartAt hxt).inverse_apply_self, hp, smul_zero, add_zero]

/-- On a geodesic with vanishing holomorphic sectional curvature the
field t Jγ' solves the Jacobi equation with no comparison error. -/
theorem affine_jacobi [T2Space X] (hb : K.NonnegativeBisectional)
    {γ : ℝ → X} {I : Set ℝ} (hI : IsOpen I) (hγ : g.IsGeodesicOn γ I)
    {t : ℝ} (ht : t ∈ I)
    (h : let u := mfderiv 𝓘(ℝ, ℝ) (𝓡 m) γ t 1
         D.sectionalCurvature (γ t) u (K.J (γ t) u) = 0) :
    let u := fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 m) γ s 1
    let A := fun s => s • K.J (γ s) (u s)
    manifoldCovDerivAlong g γ A 1 t = K.J (γ t) (u t) ∧
    manifoldCovDerivAlong g γ (manifoldCovDerivAlong g γ A 1) 1 t =
      -D.curvature (γ t) (A t) (u t) (u t) := by
  intro u A
  let W := fun s => K.J (γ s) (u s)
  have hpar := (K.radialParallelNonneg (K.holomorphic_section_nonneg hb)).parallel γ I hI hγ
  have hder (s : ℝ) (hs : s ∈ I) : manifoldCovDerivAlong g γ A 1 s = W s :=
    affine_derivative W (hpar s hs).1 (hpar s hs).2
  have heq : manifoldCovDerivAlong g γ A 1 =ᶠ[𝓝 t] W :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds ht) (fun s hs => hder s hs)
  have hz := K.radial_curvature_zero hb (γ t) (u t) h
  have hR : D.curvature (γ t) (A t) (u t) (u t) = 0 := by
    by_contra hne
    have hp := g.pos (γ t) _ hne
    change 0 < D.curvatureTensor (γ t) (t • K.J (γ t) (u t)) (u t)
      (D.curvature (γ t) (A t) (u t) (u t)) (u t) at hp
    rw [D.curvatureTensor_smul_first] at hp
    unfold LeviCivitaData.curvatureTensor at hp
    rw [hz, map_zero, zero_apply, mul_zero] at hp
    exact lt_irrefl _ hp
  refine ⟨hder t ht, ?_⟩
  rw [g.manifoldCovDerivAlong_congr_field γ heq, hR, neg_zero]
  exact (hpar t ht).2

end KahlerRigidity.Liu.ParallelComplexStructure

namespace KahlerRigidity.KahlerFactor

open PoincareMT.ConnectionVariation

/-- The original hypotheses of Theorem 2.5 supply holomorphic maximum
segments on which the complex rotation of the velocity generates an exact
affine Jacobi field. No cut-locus or invertibility input is required. -/
theorem Extremal.affine_jacobi_segments {n : ℕ} {Y : KahlerFactor n} (h : Y.Extremal) :
    ∃ (f : holomorphicAlgebra n (X := Y.X)) (d : ℕ), f ≠ 0 ∧ 1 ≤ d ∧
      HasOrder Y.coords.taylor f d ∧ sInf (exponents Y.p f.val) = (d : ℝ) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      ∃ (x : Y.X) (γ : ℝ → Y.X), dist Y.p x = r ∧ ‖f.val x‖ = Liu.maxModulus Y.p f.val r ∧
        γ 0 = Y.p ∧ γ 1 = x ∧ Y.g.IsGeodesicOn γ (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          let u := fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 (2*n)) γ s 1
          let A := fun s => s • Y.K.J (γ s) (u s)
          Y.g.tangentNorm (γ t) (u t) = r ∧
          Y.D.curvature (γ t) (Y.K.J (γ t) (u t)) (u t) (u t) = 0 ∧
          manifoldCovDerivAlong Y.g γ A 1 t = Y.K.J (γ t) (u t) ∧
          manifoldCovDerivAlong Y.g γ (manifoldCovDerivAlong Y.g γ A 1) 1 t =
            -Y.D.curvature (γ t) (A t) (u t) (u t) := by
  obtain ⟨f,d,hf,hpos,ho,he⟩ := h
  obtain ⟨R,hR,hseg⟩ := Y.K.vanishing_segments_of_extremal Y.compatible Y.complete Y.intrinsic
    (fun x v _ => Y.K.sectional_nonneg Y.nonnegative x v) hf hpos ho he
  refine ⟨f,d,hf,hpos,ho,he,R,hR,?_⟩
  intro r hr hrR
  obtain ⟨x,γ,hx,hfmax,hγ₀,hγ₁,⟨I,hI,hsub,hgeo⟩,hcurv⟩ := hseg r hr hrR
  refine ⟨x,γ,hx,hfmax,hγ₀,hγ₁,fun t ht => hgeo t (hsub ht),?_⟩
  intro t ht
  obtain ⟨hs,hz⟩ := hcurv t ht
  exact ⟨hs, Y.K.radial_curvature_zero Y.nonnegative (γ t) _ hz,
    Y.K.affine_jacobi Y.nonnegative hI hgeo (hsub ht) hz⟩

end KahlerRigidity.KahlerFactor
