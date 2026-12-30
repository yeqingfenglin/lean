/-
Copyright (c) 2026 The PoincareLib contributors.
Adapted from PoincareConjecture 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/Hessian/{Inverse,Distance}.lean.
The new comparison is directional, retains the radial derivative square,
and varies the shift with the logarithmic barrier.
-/
import KahlerRigidity.LiuRadial
import KahlerRigidity.LiuLog
import PoincareLib.Geometry.Riemannian.Comparison.Hessian.Distance

/-! # Distance comparison in the radial complex plane, including the cut locus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu

open PoincareMT.RiemannianMetric PoincareMT.CoordinateExponential
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : LeviCivitaData g}

set_option maxHeartbeats 1200000 in
/-- Keep the differential square which cancels the radial direction. -/
theorem inverse_radius_bound [T2Space M]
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
    (hw : w = F (e v) (mfderiv (𝓡 n) (𝓡 n) e v v)) :
    ‖v‖ * D.hessian (fun y => ‖B.symm y‖) (e v) w w +
      (mvfderiv (𝓡 n) (fun y => ‖B.symm y‖) (e v) w)^2 ≤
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
  have hbound := Hessian.radial_pairing_le_of_parallel_nonneg
    g D hF he hnorm hradial hv hv0 hi.bijective hmin z
    ((hi.self_apply_inverse w).trans hw)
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
second is at most L. The radial differential is exactly L. -/
theorem inverse_radius_gradient_pair [T2Space M] (K : ParallelComplexStructure D)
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
    (c : ℝ) :
    let ρ := fun y => c + ‖B.symm y‖
    ∃ V : TangentSpace (𝓡 n) (e v),
      g.inner (e v) V V = ‖v‖^2 ∧
      D.gradient ρ (e v) = ‖v‖⁻¹ • V ∧
      mvfderiv (𝓡 n) ρ (e v) V = ‖v‖ ∧
      D.hessian ρ (e v) V V ≤ 0 ∧
      D.hessian ρ (e v) (K.J (e v) V) (K.J (e v) V) ≤ ‖v‖ := by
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
  have hgrad : D.gradient (fun y => ‖B.symm y‖) (e v) = ‖v‖⁻¹ • V := by
    unfold V
    rw [heq.mfderiv_eq, heq.self_of_nhds] at hg ⊢
    rw [D.gradient_radial_coordinate B hB hBi hvB hv0 hg, map_smul]
  have hd : mvfderiv (𝓡 n) (fun y => ‖B.symm y‖) (e v) V = ‖v‖ := by
    rw [← D.inner_gradient]
    rw [hgrad, map_smul, smul_apply, smul_eq_mul, hV]
    field_simp
  refine ⟨V, hV, ?_, ?_, ?_, ?_⟩
  · rw [← hgrad]
    apply (g.inner_isInvertible _).injective
    ext w
    unfold ρ
    rw [D.inner_gradient, D.inner_gradient,
      mvfderiv_fun_add mdifferentiableAt_const (hs.mdifferentiableAt (by simp)),
      mvfderiv_const, zero_add]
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
  · have ht := inverse_radius_bound hsec
      he hnorm hradial B heB hB hBi hv hvB hv0 hmin (K.J (e v) V) rfl
    rw [K.isometry, hV] at ht
    unfold ρ
    rw [D.hessian_const_add_at hs]
    apply (mul_le_mul_iff_of_pos_left hr).mp
    rw [← sq]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans ht

theorem inverse_radius_pair [T2Space M] (K : ParallelComplexStructure D)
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
    (c : ℝ) :
    let ρ := fun y => c + ‖B.symm y‖
    ∃ V : TangentSpace (𝓡 n) (e v),
      mvfderiv (𝓡 n) ρ (e v) V = ‖v‖ ∧
      D.hessian ρ (e v) V V ≤ 0 ∧
      D.hessian ρ (e v) (K.J (e v) V) (K.J (e v) V) ≤ ‖v‖ := by
  obtain ⟨V, _, _, h⟩ := inverse_radius_gradient_pair K hsec he hnorm hradial B
    heB hB hBi hv hvB hv0 hmin c
  exact ⟨V, h⟩

set_option maxHeartbeats 1200000 in
/-- Calabi's trick. Shift the pole by half of ε, so the tail is strictly
longer than the value of the perturbed radius at the touching point. -/
theorem log_distance_support [T3Space M] [ConnectedSpace M]
    (K : ParallelComplexStructure D) (hsec : RadialParallelNonneg D K.J)
    (hc : MetricComplete g) (p x : M) (hpx : p ≠ x)
    {ε : ℝ} (heps : 0 < ε) (hlt : ε < (g.edist p x).toReal) :
    ∃ (U : Set M) (ρ : M → ℝ) (V : TangentSpace (𝓡 n) x),
      IsOpen U ∧ x ∈ U ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ U ∧
      ρ x = (g.edist p x).toReal - ε ∧
      (∀ y ∈ U, (g.edist p y).toReal - ε ≤ ρ y) ∧
      D.hessian (Real.log ∘ ρ) x V V +
        D.hessian (Real.log ∘ ρ) x (K.J x V) (K.J x V) < 0 := by
  let δ := ε / (g.edist p x).toReal / 2
  have hd := heps.trans hlt
  have hδ : 0 < δ := by unfold δ; positivity
  have hh : δ ≤ 1 / 2 :=
    div_le_div_of_nonneg_right ((div_le_one hd).mpr hlt.le) (by norm_num)
  have hshift : δ * (g.edist p x).toReal = ε / 2 := by
    unfold δ
    field_simp
  obtain ⟨_, _, _, _, e, v, B, _, _, _, _, _, _, _, _, hn, he, _, _, hrad,
    hv, hv0, hx, hvnorm, _, _, hmin, _, hvB, _, heB, hB, hBi, _, hsm, hmajor⟩ :=
    g.exists_smooth_radial_inverse_branch_of_shift D hc p x hpx hδ hh
  let c := δ * (g.edist p x).toReal - ε
  let ρ := fun y => c + ‖B.symm y‖
  have hpair := inverse_radius_pair K hsec he hn (fun z hz => (hrad z hz).1)
    B heB hB hBi hv hvB hv0 hmin c
  dsimp only at hpair
  rw [hx] at hpair
  obtain ⟨V,hV,h₁,h₂⟩ := hpair
  have hBv : B v = x := (heB hvB).symm.trans hx
  have hxB : x ∈ B.target := hBv ▸ B.map_source hvB
  have hs : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ B.target := contMDiffOn_const.add hsm
  have hval : ρ x = (g.edist p x).toReal - ε := by
    unfold ρ c
    rw [show B.symm x = v by rw [← hBv, B.left_inv hvB], hvnorm]
    ring
  refine ⟨B.target, ρ, V, B.open_target, hxB, hs, hval, ?_, ?_⟩
  · intro y hy
    unfold ρ c
    linarith only [hmajor y hy]
  have hp : 0 < ρ x := hval.symm ▸ sub_pos.mpr hlt
  have hg : ρ x < ‖v‖ := by rw [hval, hvnorm]; linarith only [heps, hshift]
  have ht := hessian_log D B.open_target hxB hs hp
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hp)).mp
  rw [mul_zero, mul_add, ht V, ht (K.J x V), hV]
  have hess : D.hessian ρ x V V + D.hessian ρ x (K.J x V) (K.J x V) ≤ ‖v‖ :=
    (add_le_add h₁ h₂).trans_eq (zero_add _)
  have hprod := (mul_le_mul_of_nonneg_left hess hp.le).trans_lt
    (mul_lt_mul_of_pos_right hg (norm_pos_iff.mpr hv0))
  linarith only [hprod, sq_nonneg (mvfderiv (𝓡 n) ρ x (K.J x V))]

end KahlerRigidity.Liu
