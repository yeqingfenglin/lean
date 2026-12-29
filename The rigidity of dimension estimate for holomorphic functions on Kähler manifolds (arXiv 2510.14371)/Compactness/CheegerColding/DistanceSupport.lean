/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/Laplacian/{TailSupport,Support}.lean.
This version keeps the actual tail length for arbitrary small shifts, then
extends the local upper support smoothly to the whole manifold.
-/
import PoincareLib.Geometry.Riemannian.Comparison.Laplacian.TailSupport
import PoincareLib.Geometry.Riemannian.Comparison.Toponogov.Tail
import PoincareLib.Geometry.Riemannian.ScalarOperators.Locality
import PoincareLib.Geometry.Manifold.ContDiff.Extension

/-!
# Upper supports for distance under a Ricci lower bound

Move the pole a positive fraction of the way along a minimizing segment.
On a regular inverse branch of the exponential at the shifted pole, the
Laplacian comparison involves the exact length of the remaining segment.
Taking the shift sufficiently small recovers the unshifted comparison
up to an arbitrary positive error, including at cut points.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [IsManifold (𝓡 (m + 1)) ∞ X]
  {g : RiemannianMetric (m + 1) X}

set_option maxHeartbeats 1200000 in
/-- Distance has a smooth upper support with the comparison bound evaluated
at the length of the tail obtained by a fractional shift of the pole. -/
theorem distance_support_shift
    (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ y v, -(m : ℝ) * k ^ 2 * g.inner y v v ≤ D.ricci y v v)
    (p x : X) (hpx : p ≠ x) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2) :
    ∃ F : X → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ F ∧
      F x = dist p x ∧ (∀ᶠ y in 𝓝 x, dist p y ≤ F y) ∧
      g.inner x (D.gradient F x) (D.gradient F x) = 1 ∧
      D.laplacian F x ≤ (m : ℝ) / ((1 - δ) * dist p x) + (m : ℝ) * k := by
  obtain ⟨_, _, R, _, e, v, B, _, _, _, _, _, _, _, _, hmetric, he, _, _, hrad,
    hv, hv0, hx, hvnorm, _, _, _, hi, hvB, _, heB, hB, hBi, _, hsm, hmajor⟩ :=
    g.exists_smooth_radial_inverse_branch_of_shift D hc p x hpx hδ hh
  have hgeo := fun w hw => (hrad w hw).1
  let θ := ‖v‖⁻¹ • v
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hθ : ‖θ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hnorm (s : ℝ) (hs : 0 ≤ s) : ‖s • θ‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs, hθ, mul_one]
  have hR : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hsub : ∀ s ∈ Icc 0 ‖v‖, s • θ ∈ Metric.ball 0 R := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right, hnorm s hs.1]
    exact hs.2.trans_lt hR
  have hi' : ∀ s ∈ Icc 0 ‖v‖,
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (s • θ)).IsInvertible := by
    intro s hs
    have hst : s / ‖v‖ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hn.le, (div_le_one hn).mpr hs.2⟩
    rw [show s • θ = (s / ‖v‖) • v by simp only [θ, smul_smul, div_eq_mul_inv]]
    exact hi (s / ‖v‖) hst
  obtain ⟨b, hnb, hbsub, hbi⟩ := exists_regular_radial_extension
    Metric.isOpen_ball he θ hn.le hsub hi'
  have htθ : ‖v‖ • θ = v := by
    dsimp only [θ]
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hgauss := g.radial_gauss_identity D he hmetric hgeo
  have hgaussNear : ∀ᶠ y in 𝓝 (‖v‖ • θ), ∀ w,
      g.inner (e y) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e y y)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e y w) = inner ℝ y w := by
    rw [htθ]
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with y hy
    exact hgauss y hy
  have hlap := g.laplacian_inverse_branch_le_of_ricci D hm Metric.isOpen_ball
    (by simpa using hn.trans hR) he hgeo hmetric θ hθ (hn.trans hnb)
    ⟨hn, hnb⟩ hk hbsub (fun s hs => (hbi s hs).injective)
    (fun s _ w => hRic (e (s • θ)) w) B heB hB hBi
    (by simpa only [htθ] using hvB) hgaussNear
  rw [htθ, hx] at hlap
  have hunit := g.inner_gradient_inverse_branch D B heB hB hBi hvB hv0 (hgauss v hv)
  rw [hx] at hunit
  have hBv : B v = x := (heB hvB).symm.trans hx
  have hxmem : x ∈ B.target := hBv ▸ B.map_source hvB
  let ρ := fun y => δ * (g.edist p x).toReal + ‖B.symm y‖
  have hs : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ ρ B.target := contMDiffOn_const.add hsm
  have hradx := hsm.contMDiffAt (B.open_target.mem_nhds hxmem)
  obtain ⟨F, hF, heq⟩ := Poincare.Manifold.exists_contMDiff_eq_near B.open_target hs hxmem
  refine ⟨F, hF, ?_, ?_, ?_, ?_⟩
  · rw [heq.self_of_nhds, hd]
    unfold ρ
    rw [show B.symm x = v by rw [← hBv, B.left_inv hvB], hvnorm]
    ring
  · filter_upwards [B.open_target.mem_nhds hxmem, heq] with y hy hfy
    rw [hfy, hd]
    exact hmajor y hy
  · have hgrad : D.gradient F x = D.gradient ρ x := by
      apply (g.inner_isInvertible x).injective
      ext w
      rw [D.inner_gradient, D.inner_gradient, Poincare.mvfderiv_eq_of_eventuallyEq heq]
    rw [hgrad]
    unfold ρ
    rw [D.gradient_const_add_at (hradx.mdifferentiableAt (by simp))]
    exact hunit
  · rw [D.laplacian_eq_of_eventuallyEq heq, hd]
    unfold ρ
    rw [D.laplacian_const_add_at hradx, ← hvnorm]
    exact hlap

/-- A smooth upper support for distance with unit gradient and an
arbitrarily small additive error in the Laplacian comparison. -/
theorem distance_support
    (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ y v, -(m : ℝ) * k ^ 2 * g.inner y v v ≤ D.ricci y v v)
    (p x : X) (hpx : p ≠ x) {ε : ℝ} (he : 0 < ε) :
    ∃ F : X → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ F ∧
      F x = dist p x ∧ (∀ᶠ y in 𝓝 x, dist p y ≤ F y) ∧
      g.inner x (D.gradient F x) (D.gradient F x) = 1 ∧
      D.laplacian F x ≤ (m : ℝ) / dist p x + (m : ℝ) * k + ε := by
  have hr := dist_pos.mpr hpx
  have hcont : ContinuousAt (fun δ : ℝ => (m : ℝ) / ((1 - δ) * dist p x)) 0 := by
    apply continuousAt_const.div ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
    simpa using hr.ne'
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (m : ℝ) / ((1 - δ) * dist p x) < (m : ℝ) / dist p x + ε := by
    have hlt : (m : ℝ) / ((1 - 0) * dist p x) < (m : ℝ) / dist p x + ε := by
      simpa using he
    exact (hcont.tendsto.eventually (eventually_lt_nhds hlt)).filter_mono nhdsWithin_le_nhds
  have hhalf : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hh, hbound⟩ := (hpos.and (hhalf.and hsmall)).exists
  obtain ⟨F, hF, hx, hmaj, hu, hl⟩ :=
    distance_support_shift D hm hc hd hk hRic p x hpx hδ hh.le
  exact ⟨F, hF, hx, hmaj, hu, by linarith only [hl, hbound]⟩

end CheegerColding
