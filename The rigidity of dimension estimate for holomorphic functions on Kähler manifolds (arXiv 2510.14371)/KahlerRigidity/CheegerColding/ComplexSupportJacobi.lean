/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
Adapted from PoincareConjecture commit 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/{Toponogov/IndexComparison,
Toponogov/RadialHessian,Hessian/Radial}. Here we estimate a pair of Jacobi
fields whose terminal values span a complex line.
-/
import KahlerRigidity.LiuRadial
import KahlerRigidity.LiuRicci

/-!
# Paired Jacobi comparison

Use a single parallel frame for both fields.  The two affine comparison
fields remain related by the complex structure, so bisectional curvature
controls the sum of the two index forms.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle RealInnerProductSpace

namespace Poincare.ODE.Jacobi

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private def affineIndex (R : ℝ → F →L[ℝ] F) (u : F) : ℝ :=
  indexForm R 0 1 (fun t => t • u) (fun _ => u) (fun t => t • u) (fun _ => u)

private theorem IsJacobiSolOn.inner_endpoint_le_affineIndex
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F}
    (hsol : IsJacobiSolOn R 0 1 y v)
    (hR : ContinuousOn R (Icc 0 1))
    (hRs : ∀ t, ∀ u w : F, inner ℝ (R t u) w = inner ℝ u (R t w))
    (hy0 : y 0 = 0)
    (hindex : 0 ≤ indexForm R 0 1
      (y - fun t => t • y 1) (v - fun _ => y 1)
      (y - fun t => t • y 1) (v - fun _ => y 1)) :
    inner ℝ (v 1) (y 1) ≤ affineIndex R (y 1) := by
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
  change _ ≤ indexForm R 0 1 z w z w
  change 0 ≤ indexForm R 0 1 (y - z) (v - w) (y - z) (v - w) at hindex
  linarith

private theorem affineIndex_add_le {R : ℝ → F →L[ℝ] F} (hR : ContinuousOn R (Icc 0 1))
    {y z : F} (hRn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ inner ℝ (R t y) y + inner ℝ (R t z) z) :
    affineIndex R y + affineIndex R z ≤ inner ℝ y y + inner ℝ z z := by
  have hint (u : F) : IntervalIntegrable
      (indexIntegrand R (fun t => t • u) (fun _ => u) (fun t => t • u) (fun _ => u))
      volume 0 1 := by
    have hc : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
    apply intInt_indexIntegrand <;> rw [uIcc_of_le zero_le_one]
    exacts [hR, hc.continuousOn, continuousOn_const, hc.continuousOn, continuousOn_const]
  unfold affineIndex indexForm
  rw [← intervalIntegral.integral_add (hint y) (hint z)]
  calc
    _ ≤ ∫ _t in (0 : ℝ)..1, inner ℝ y y + inner ℝ z z := by
      apply intervalIntegral.integral_mono_on zero_le_one
        ((hint y).add (hint z)) intervalIntegrable_const
      intro t ht
      simp only [indexIntegrand, map_smul, real_inner_smul_left, real_inner_smul_right]
      nlinarith only [mul_nonneg (sq_nonneg t) (hRn t ht)]
    _ = _ := by simp

end Poincare.ODE.Jacobi

namespace PoincareMT.Conjugate

open ConnectionAlongCurve ConnectionVariation CoordinateExponential ConjugateFrame
open ConjugateVariation Poincare.ODE.Jacobi

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}

open KahlerRigidity.Liu

/-- A Jacobi field based at the initial point of the segment. -/
def BasedJacobi (D : LeviCivitaData g) (q : ℝ → M) (I : Set ℝ)
    (J : (t : ℝ) → TangentSpace (𝓡 n) (q t)) : Prop :=
  (∀ t ∈ I, ContDiffAt ℝ ∞ (chartField q (q t) J) t) ∧
  (∀ t ∈ Icc (0 : ℝ) 1,
    manifoldCovDerivAlong g q (manifoldCovDerivAlong g q J 1) 1 t =
      -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) ∧ J 0 = 0

set_option maxHeartbeats 1500000 in
/-- The terminal trace of a based Jacobi pair in a complex line is at most
the sum of the squared endpoint norms. -/
theorem jacobi_inner_add_le_of_bisectional
    (D : LeviCivitaData g) (K : ParallelComplexStructure D) (hbis : K.NonnegativeBisectional)
    {q : ℝ → M} {I : Set ℝ} {J₁ J₂ : (t : ℝ) → TangentSpace (𝓡 n) (q t)} {a b C : ℝ}
    (ha : a < 0) (hb : 1 < b)
    (hI : IsOpen I) (hgeo : g.IsGeodesicOn q I) (hsub : Icc a b ⊆ I)
    (hJ₁ : BasedJacobi D q I J₁) (hJ₂ : BasedJacobi D q I J₂)
    (hpair : J₂ 1 = K.J (q 1) (J₁ 1))
    (hC : 0 < C)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      g.tangentNorm (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = C)
    (hmin : g.edist (q 0) (q 1) = ENNReal.ofReal C) :
    g.inner (q 1) (manifoldCovDerivAlong g q J₁ 1 1) (J₁ 1) +
      g.inner (q 1) (manifoldCovDerivAlong g q J₂ 1 1) (J₂ 1) ≤
    g.inner (q 1) (J₁ 1) (J₁ 1) + g.inner (q 1) (J₂ 1) (J₂ 1) := by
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
  have bound (J : (t : ℝ) → TangentSpace (𝓡 n) (q t)) (h : BasedJacobi D q I J) :
      g.inner (q 1) (manifoldCovDerivAlong g q J 1 1) (J 1) ≤
        affineIndex R ((P 1).inverse (J 1)) := by
    obtain ⟨hJ, hjac, hJ0⟩ := h
    let y := fun t => (P t).inverse (J t)
    let v := fun t => (P t).inverse (manifoldCovDerivAlong g q J 1 t)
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
    have hbound := hsol.inner_endpoint_le_affineIndex hRc hRs hy0 hidx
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
      _ ≤ affineIndex R (y 1) := hbound
  have ht1 : (1 : ℝ) ∈ Icc a b := h01' ⟨zero_le_one, le_rfl⟩
  let y := (P 1).inverse (J₁ 1)
  let z := (P 1).inverse (J₂ 1)
  have hy : P 1 y = J₁ 1 := (hi 1 ht1).self_apply_inverse _
  have hz : P 1 z = J₂ 1 := (hi 1 ht1).self_apply_inverse _
  have hrotate (t : ℝ) (ht : t ∈ Icc a b) : P t z = K.J (q t) (P t y) := by
    let W := fun s => K.J (q s) (P s y)
    have hd (r : ℝ) (hr : r ∈ Icc a b) :
        HasDerivAt (fun s => (P s).inverse (W s)) 0 r := by
      obtain ⟨hw, hw'⟩ := K.parallel_along_curve (hqt r (hsub hr))
        (hP r hr y).1 (hP r hr y).2
      have hd' := inverse_manifold_parallel_hasDerivAt g hab hr hi
        (hqt r (hsub hr)) (hP r hr) (hw.differentiableAt (by simp))
      rwa [hw', map_zero] at hd'
    have heq := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hd r hr).hasDerivWithinAt)
      (C := 0) (fun _ _ => by simp) (convex_Icc a b) ht1 ht
    have he : (P t).inverse (W t) = (P 1).inverse (W 1) := by
      simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using heq
    have he1 : W 1 = J₂ 1 := by simp only [W, hy, hpair]
    rw [he1] at he
    change P t ((P 1).inverse (J₂ 1)) = W t
    rw [← he, (hi t ht).self_apply_inverse]
  have hRn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ inner ℝ (R t y) y + inner ℝ (R t z) z := by
    intro t ht
    have ht' := h01' ht
    rw [hRt t (h01 ht), ← hp t ht', ← hp t ht', hAt t ht', hAt t ht',
      (hi t ht').self_apply_inverse, (hi t ht').self_apply_inverse, hrotate t ht']
    have h := hbis (q t) (P t y) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
    rw [K.bisectional_eq_sum] at h
    exact h
  refine (add_le_add (bound J₁ hJ₁) (bound J₂ hJ₂)).trans
    ((affineIndex_add_le hRc hRn).trans_eq ?_)
  rw [← hp 1 ht1, ← hp 1 ht1, hy, hz]

end PoincareMT.Conjugate
