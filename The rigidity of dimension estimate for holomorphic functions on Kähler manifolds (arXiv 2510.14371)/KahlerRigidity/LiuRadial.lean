/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
Adapted from PoincareConjecture commit 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/{Toponogov/IndexComparison,
Toponogov/RadialHessian,Hessian/Radial}. The adaptation uses curvature only in
the plane of a particular parallel field and proves the requisite transport
statement from its vanishing covariant derivative.
-/
import KahlerRigidity.LiuParallel
import PoincareLib.Geometry.Riemannian.Comparison.Toponogov.Support.Radial

/-!
# Radial comparison in the complex line of a geodesic

The index-form argument tests curvature on one affine comparison field. In
a Kähler manifold the parallel field obtained by rotating the velocity by
the complex structure therefore requires only nonnegative holomorphic
sectional curvature. The identity endomorphism treats the velocity itself.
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
theorem IsJacobiSolOn.inner_endpoint_le_of_directional_index
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F}
    (hsol : IsJacobiSolOn R 0 1 y v)
    (hR : ContinuousOn R (Icc 0 1))
    (hRs : ∀ t, ∀ u w : F, inner ℝ (R t u) w = inner ℝ u (R t w))
    (hRn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ inner ℝ (R t (y 1)) (y 1))
    (hy0 : y 0 = 0)
    (hindex : 0 ≤ indexForm R 0 1
      (y - fun t => t • y 1) (v - fun _ => y 1)
      (y - fun t => t • y 1) (v - fun _ => y 1)) :
    inner ℝ (v 1) (y 1) ≤ inner ℝ (y 1) (y 1) := by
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
  have hupper : indexForm R 0 1 z w z w ≤ inner ℝ (y 1) (y 1) := by
    calc
      _ ≤ ∫ _t in (0 : ℝ)..1, inner ℝ (y 1) (y 1) := by
        apply intervalIntegral.integral_mono_on zero_le_one hzz
          (intervalIntegrable_const)
        intro t ht
        apply sub_le_self
        simp only [z, map_smul, real_inner_smul_left, real_inner_smul_right]
        exact mul_nonneg ht.1 (mul_nonneg ht.1 (hRn t ht))
      _ = _ := by simp
  change 0 ≤ indexForm R 0 1 (y - z) (v - w) (y - z) (v - w) at hindex
  linarith

end Poincare.ODE.Jacobi

namespace PoincareMT

open ConnectionAlongCurve ConnectionVariation

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}

/-- Parallelism of `F γ′` along geodesics and the curvature sign on that
plane. For a parallel orthogonal complex structure this is the unnormalized
holomorphic sectional curvature condition. -/
structure RadialParallelNonneg (D : LeviCivitaData g)
    (F : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x) : Prop where
  parallel : ∀ (q : ℝ → M) (I : Set ℝ), IsOpen I → g.IsGeodesicOn q I →
    ∀ t ∈ I, ContDiffAt ℝ ∞
      (chartField q (q t) (fun s => F (q s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1))) t ∧
      manifoldCovDerivAlong g q
        (fun s => F (q s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1)) 1 t = 0
  nonneg : ∀ x (u : TangentSpace (𝓡 n) x),
    0 ≤ g.inner x (D.curvature x (F x u) u u) (F x u)

/-- The radial direction needs no curvature hypothesis. -/
theorem RadialParallelNonneg.identity [T2Space M] (D : LeviCivitaData g) :
    RadialParallelNonneg D (fun _ => ContinuousLinearMap.id ℝ _) := by
  constructor
  · intro q I hI hgeo t ht
    have hq : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I :=
      fun s hs => (Conjugate.Realization.contMDiffAt_of_isGeodesicOn hgeo hs).contMDiffWithinAt
    exact ⟨RiemannianMetric.contDiffAt_chartField_velocity hI hq ht (mem_extChartAt_source _),
      hgeo.manifoldCovDeriv_velocity_eq_zero hI hq ht⟩
  · intro x u
    exact (D.curvatureTensor_zero_last x u u u).ge

/-- The coordinates of the field `F γ′` are constant in every parallel frame. -/
theorem RadialParallelNonneg.transport
    {D : LeviCivitaData g}
    {F : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    (hF : RadialParallelNonneg D F)
    {q : ℝ → M} {I : Set ℝ} {a b s t : ℝ}
    (hab : a < b) (hI : IsOpen I) (hgeo : g.IsGeodesicOn q I)
    (hq : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I) (hsub : Icc a b ⊆ I)
    {P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hi : ∀ r ∈ Icc a b, (P r).IsInvertible)
    (hP : ∀ r ∈ Icc a b, ∀ u,
      ContDiffAt ℝ ∞ (chartField q (q r) (fun z => P z u)) r ∧
      manifoldCovDerivAlong g q (fun z => P z u) 1 r = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    P t ((P s).inverse (F (q s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1))) =
      F (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
  let W := fun z => F (q z) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q z 1)
  have hd (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivAt (fun z => (P z).inverse (W z)) 0 r := by
    obtain ⟨hw, hw'⟩ := hF.parallel q I hI hgeo r (hsub hr)
    have hd' := inverse_manifold_parallel_hasDerivAt g hab hr hi
      (hq.contMDiffAt (hI.mem_nhds (hsub hr))) (hP r hr) (hw.differentiableAt (by simp))
    rwa [hw', map_zero] at hd'
  have heq := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hd r hr).hasDerivWithinAt)
    (C := 0) (fun _ _ => by simp) (convex_Icc a b) hs ht
  have he : (P t).inverse (W t) = (P s).inverse (W s) := by
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using heq
  change P t ((P s).inverse (W s)) = W t
  rw [← he, (hi t ht).self_apply_inverse]

end PoincareMT

namespace KahlerRigidity.Liu.ParallelComplexStructure

open PoincareMT

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Combining the connection identity with the curvature sign gives
the directional hypothesis used by the index-form comparison. -/
theorem radialParallelNonneg [T2Space X]
    (hsec : ∀ x (u : TangentSpace (𝓡 n) x),
      0 ≤ g.inner x (D.curvature x (K.J x u) u u) (K.J x u)) :
    RadialParallelNonneg D K.J := by
  refine ⟨?_, hsec⟩
  intro q I hI hgeo t ht
  have hq : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I :=
    fun s hs => (Conjugate.Realization.contMDiffAt_of_isGeodesicOn hgeo hs).contMDiffWithinAt
  exact K.parallel_along_curve (hq.contMDiffAt (hI.mem_nhds ht))
    (RiemannianMetric.contDiffAt_chartField_velocity hI hq ht (mem_extChartAt_source _))
    (hgeo.manifoldCovDeriv_velocity_eq_zero hI hq ht)

/-- For a parallel orthogonal complex structure the entire directional
comparison hypothesis is equivalent to nonnegative holomorphic sectional
curvature, with the standard normalization on nonzero vectors. -/
theorem radialParallelNonneg_iff [T2Space X] :
    RadialParallelNonneg D K.J ↔
      ∀ x (u : TangentSpace (𝓡 n) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u) := by
  constructor
  · intro h x u _
    rw [K.sectional_J]
    exact div_nonneg (h.nonneg x u) (sq_nonneg _)
  · intro h
    apply K.radialParallelNonneg
    intro x u
    by_cases hu : u = 0
    · subst u
      simp
    have hs := h x u hu
    rw [K.sectional_J] at hs
    simpa only [zero_mul] using (le_div_iff₀ (pow_pos (g.pos x u hu) 2)).mp hs

end KahlerRigidity.Liu.ParallelComplexStructure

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
terminal pairing bounded by its squared terminal length. -/
theorem jacobi_inner_le_of_parallel_nonneg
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
    (hJF : J 1 = F (q 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 1 1)) :
    g.inner (q 1) (manifoldCovDerivAlong g q J 1 1) (J 1) ≤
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
  have hRn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ inner ℝ (R t (y 1)) (y 1) := by
    intro t ht
    have hy : P t (y 1) = F (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
      simp only [y, hJF]
      exact hF.transport hab hI hgeo hq hsub hi hP (h01' ⟨zero_le_one, le_rfl⟩) (h01' ht)
    rw [hRt t (h01 ht), ← hp t (h01' ht), hAt t (h01' ht),
      (hi t (h01' ht)).self_apply_inverse, hy]
    exact hF.nonneg _ _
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
  have hbound := hsol.inner_endpoint_le_of_directional_index hRc hRs hRn hy0 hidx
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
    _ ≤ inner ℝ (y 1) (y 1) := hbound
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
/-- The radial Hessian quadratic is bounded by the metric in the
single endpoint direction obtained from `F` and the radial velocity. -/
theorem radial_pairing_le_of_parallel_nonneg [T2Space M]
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
    (hw : mfderiv (𝓡 n) (𝓡 n) e v w = F (e v) (mfderiv (𝓡 n) (𝓡 n) e v v)) :
    g.pullbackCoefficients e v
        (w + coordinateChristoffel (g.pullbackCoefficients e) v v w) w ≤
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
  have hbound := Conjugate.jacobi_inner_le_of_parallel_nonneg D
    (by linarith : -a / 2 < 0) (by linarith : 1 < (a + 1) / 2)
    isOpen_Ioo hqgeo hsub hJ hjac
    (radialVariation_field_zero e v w) (norm_pos_iff.mpr hv0) hspeed
    (by simpa only [q, zero_smul, one_smul] using hmin) hF hJF
  rw [radialVariation_endpoint_pairing_eq g he hv hi w, hfield] at hbound
  have hpair := congrArg (fun z : EuclideanSpace ℝ (Fin n) => g.inner (e z)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w))
      (one_smul ℝ v)
  exact hbound.trans_eq hpair

end PoincareMT.RiemannianMetric.Hessian
