/-
Copyright (c) 2026 The PoincareLib contributors.
Adapted from PoincareConjecture 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/Hessian/{Inverse,Distance}.lean.
The radial comparison below adapts LiuDistance to a weighted maximum.
-/
import KahlerRigidity.LiuApplications

/-! # A radial barrier with strictly positive complex trace

The profile a r - log r is decreasing for a r < 1. At a contact of
radius r shift the pole by the fraction a r / 2 of the segment. This
retains at least half the positive contribution from the linear term.
-/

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

/-- For a tail of length L, take the unnormalized terminal velocity and
its complex rotation. The first second derivative is nonpositive, the
second is at most L. The radial differential is exactly L. -/
private theorem terminal_pair [T2Space M] (K : ParallelComplexStructure D)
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
      g.inner (e v) V V = ‖v‖^2 ∧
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
  have hd : mvfderiv (𝓡 n) (fun y => ‖B.symm y‖) (e v) V = ‖v‖ := by
    rw [← D.inner_gradient]
    have hgrad : D.gradient (fun y => ‖B.symm y‖) (e v) = ‖v‖⁻¹ • V := by
      unfold V
      rw [heq.mfderiv_eq, heq.self_of_nhds] at hg ⊢
      rw [D.gradient_radial_coordinate B hB hBi hvB hv0 hg, map_smul]
    rw [hgrad, map_smul, smul_apply, smul_eq_mul, hV]
    field_simp
  refine ⟨V, ?_, hV, ?_, ?_⟩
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

set_option maxHeartbeats 1200000 in
private theorem trace_bound {r a τ L H t u : ℝ} (hr : 0 < r) (ha : 0 < a)
    (ht : a^2 = 16 * τ) (hsmall : a*r < 1)
    (hL : L = (1 - a*r/2) * r) (hH : H ≤ L)
    (he : r^2 * t = r * H - L^2 - u^2) :
    8 * τ * L^2 < a * H - t := by
  have hpos : 0 < L := by rw [hL]; exact mul_pos (by linarith) hr
  have hlt : a*L < 1 := by
    rw [hL]
    nlinarith [sq_nonneg (a*r)]
  have hstrict : 16*τ*L < a := by
    rw [← ht, sq, mul_assoc]
    exact mul_lt_of_lt_one_right ha hlt
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hr)).mp
  calc
    r^2 * (8 * τ * L^2) < (r^2 * L / 2) * a := by
      linarith only [mul_lt_mul_of_pos_left hstrict (show 0 < r^2 * L / 2 by positivity)]
    _ = (r^2*a-r)*L + L^2 := by rw [hL]; ring
    _ ≤ (r^2*a-r)*H + L^2 := by
      exact add_le_add_left (mul_le_mul_of_nonpos_left hH
        (show r^2*a-r ≤ 0 by linarith only [mul_lt_mul_of_pos_right hsmall hr])) _
    _ ≤ r^2 * (a * H - t) := by linarith only [he, sq_nonneg u]

/-- Smooth upper support of the distance at the specified scale. -/
theorem peak_radial_support [T3Space M] [ConnectedSpace M]
    (K : ParallelComplexStructure D) (hsec : RadialParallelNonneg D K.J)
    (hc : MetricComplete g) (p x : M) (hpx : p ≠ x)
    {a τ : ℝ} (ha : 0 < a) (ht : a^2 = 16 * τ)
    (hr : 0 < (g.edist p x).toReal) (hsmall : a * (g.edist p x).toReal < 1) :
    ∃ (U : Set M) (ρ : M → ℝ) (V : TangentSpace (𝓡 n) x),
      IsOpen U ∧ x ∈ U ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ U ∧
      ρ x = (g.edist p x).toReal ∧
      (∀ y ∈ U, (g.edist p y).toReal ≤ ρ y) ∧
      8 * τ * g.inner x V V <
        a * (D.hessian ρ x V V + D.hessian ρ x (K.J x V) (K.J x V)) -
        (D.hessian (Real.log ∘ ρ) x V V +
          D.hessian (Real.log ∘ ρ) x (K.J x V) (K.J x V)) := by
  let δ := a * (g.edist p x).toReal / 2
  have hδ : 0 < δ := by unfold δ; positivity
  have hh : δ ≤ 1 / 2 := by unfold δ; linarith
  obtain ⟨_, _, _, _, e, v, B, _, _, _, _, _, _, _, _, hn, he, _, _, hrad,
    hv, hv0, hx, hvnorm, _, _, hmin, _, hvB, _, heB, hB, hBi, _, hsm, hmajor⟩ :=
    g.exists_smooth_radial_inverse_branch_of_shift D hc p x hpx hδ hh
  let c := δ * (g.edist p x).toReal
  let ρ := fun y => c + ‖B.symm y‖
  have hpair := terminal_pair K hsec he hn (fun z hz => (hrad z hz).1)
    B heB hB hBi hv hvB hv0 hmin c
  dsimp only at hpair
  rw [hx] at hpair
  obtain ⟨V,hV,hgV,h₁,h₂⟩ := hpair
  have hBv : B v = x := (heB hvB).symm.trans hx
  have hxB : x ∈ B.target := hBv ▸ B.map_source hvB
  have hs : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ B.target := contMDiffOn_const.add hsm
  have hval : ρ x = (g.edist p x).toReal := by
    unfold ρ c
    rw [show B.symm x = v by rw [← hBv, B.left_inv hvB], hvnorm]
    ring
  refine ⟨B.target, ρ, V, B.open_target, hxB, hs, hval, ?_, ?_⟩
  · intro y hy
    unfold ρ c
    linarith only [hmajor y hy]
  have hp : 0 < ρ x := hval.symm ▸ hr
  have ht' := hessian_log D B.open_target hxB hs hp
  rw [hgV]
  apply trace_bound (u := mvfderiv (𝓡 n) ρ x (K.J x V)) hr ha ht hsmall
    (by rw [hvnorm]) ((add_le_add h₁ h₂).trans_eq (zero_add _))
  rw [← hval, mul_add, ht' V, ht' (K.J x V), hV]
  ring

end KahlerRigidity.Liu
