/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/Laplacian/Weak/RadialIntegral.lean.
Allows negative Ricci lower bounds and tests nonnegative only before the cut.
-/
import CheegerColding.RadialWeakScalar
import PoincareLib.Geometry.Riemannian.Comparison.Laplacian.Weak.RadialTest

/-!
# Weak radial comparison before the cut

The test is only constrained on minimizing rays. In particular it may
depend smoothly on the radius along the ray, even when the associated
function on the manifold is nonsmooth.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT PoincareMT.RiemannianMetric
open Poincare.VolumeComparison
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  [IsManifold (𝓡 (m + 1)) ∞ M]

theorem radial_integral_of_ricci
    (g : RiemannianMetric (m + 1) M) (D : LeviCivitaData g) (hm : 0 < m)
    {p : M} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    {L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
    {e : EuclideanSpace ℝ (Fin (m + 1)) → M}
    (hL : ∀ v w, g.pullbackCoefficients (extChartAt (𝓡 (m + 1)) p).symm
      (extChartAt (𝓡 (m + 1)) p p) (L v) (L w) = inner ℝ v w)
    (he : ContMDiffOn (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e (Metric.ball 0 R))
    (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 (m + 1)) p (e v)) L.toContinuousLinearMap 0)
    (hgeo : ∀ v ∈ Metric.ball 0 R,
      g.IsGeodesicOn (fun t : ℝ => e (t • v)) {t | t • v ∈ Metric.ball 0 R} ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        g.tangentNorm (e (t • v))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun s : ℝ => e (s • v)) t 1) = ‖v‖ ∧
        g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t)
    {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ x ∈ g.ball p R, ∀ v : TangentSpace (𝓡 (m + 1)) x,
      -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    {f B : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hB : Continuous B)
    (hf' : ∀ t ∈ Ioo 0 r, (g.edist p (e (t • θ.val))).toReal = t →
      0 ≤ f t ∧ (m:ℝ)*(t⁻¹+k)*f t ≤ B t) :
    let S := localMinimizingSet (fun v => g.edist p (e v)) R
    let H := fun t : ℝ => (S \ terminalRadialPoints S R).indicator
      (g.pullbackVolumeDensity e) (t • θ.val);
    0 ≤ ∫ t in Ioo 0 r, (t ^ m * H t) * (deriv f t + B t) := by
  classical
  let S := localMinimizingSet (fun v => g.edist p (e v)) R
  let T := terminalRadialPoints S R
  let H := fun t : ℝ => g.pullbackVolumeDensity e
    (t • (θ : EuclideanSpace ℝ (Fin (m + 1))))
  have hR : 0 < R := hr.trans hrR
  have hθ : ‖(θ : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp θ.property
  have hball (t : ℝ) (ht : t ∈ Icc (0 : ℝ) r) :
      t • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ Metric.ball 0 R := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1, hθ, mul_one]
    exact ht.2.trans_lt hrR
  have h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ S := by
    refine ⟨by simpa using hR, ?_⟩
    change g.edist p (e 0) = ENNReal.ofReal ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖
    simp only [he0, RiemannianMetric.edist, Manifold.riemannianEDist_self, norm_zero, ENNReal.ofReal_zero]
  have hstar : ∀ v ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a • v ∈ S := by
    intro v hv a ha0 ha1
    exact radial_minimizing_star g he hv
      (fun t ht => ((hgeo v hv.1).2 t ht).1)
      (fun t ht => ((hgeo v hv.1).2 t ht).2) a ha0 ha1
  obtain ⟨c, hc0, hcR, hcut⟩ := exists_ray_interval_sdiff_terminal h0
    (fun _ hv => hv.1) hstar hθ
  let d := min c r
  have hd0 : 0 ≤ d := le_min hc0 hr.le
  have hdr : d ≤ r := min_le_right _ _
  have hrestrict (F : ℝ → ℝ) :
      (∫ t in Ioo (0 : ℝ) r, if t • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ S \ T
        then F t else 0) = ∫ t in Ioo (0 : ℝ) d, F t :=
    by simpa only [indicator, mem_preimage] using integral_ray_indicator hcut F
  let G := fun t => deriv f t + B t
  have hleft : (fun t : ℝ => (t ^ m * (S \ T).indicator
      (g.pullbackVolumeDensity e) (t • θ.val)) * G t) =
      fun t => if t • θ.val ∈ S \ T then (t ^ m * H t) * G t else 0 := by
    funext t
    by_cases ht : t • θ.val ∈ S \ T <;> simp [indicator, ht, H]
  dsimp only
  rw [hleft, hrestrict]
  rcases hd0.eq_or_lt with hd | hd
  · simp [← hd]
  have hHcont : ContinuousOn H (Icc (0 : ℝ) d) := by
    intro t ht
    exact ((g.continuousAt_pullbackVolumeDensity_of_contMDiffAt
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hball t ⟨ht.1, ht.2.trans hdr⟩)))).comp
      (f := fun s : ℝ => s • (θ : EuclideanSpace ℝ (Fin (m + 1))))
      (show ContinuousAt (fun s : ℝ => s • (θ : EuclideanSpace ℝ (Fin (m + 1)))) t
        from continuousAt_id.smul continuousAt_const)).continuousWithinAt
  have hHdiff (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) d) : DifferentiableAt ℝ H t := by
    have htS := (hcut t ht.1).mpr (ht.2.trans_le (min_le_left _ _))
    have hi := g.isInvertible_mfderiv_on_nonterminal D he he0 hed
      (fun v hv => (hgeo v hv).1) (fun v hv t ht => ((hgeo v hv).2 t ht).1) _ htS
    have hρ := (g.contDiffAt_pullbackVolumeDensity
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hball t ⟨ht.1.le, ht.2.le.trans hdr⟩)))
      hi.injective).1
    exact (hρ.comp t (show ContDiffAt ℝ ∞
      (fun s : ℝ => s • (θ : EuclideanSpace ℝ (Fin (m + 1)))) t by fun_prop)).differentiableAt
      (by simp)
  have hanti : AntitoneOn (fun t => t ^ m * H t / modelS (k^2) t ^ m) (Ioo 0 d) := by
    have h := g.antitoneOn_radialDensity_div_modelS D (by omega) hR
      (sq_nonneg k) hL he he0 hed hgeo
      (by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, neg_mul] using hRic) θ
    intro t ht s hs hts
    have htS := (hcut t ht.1).mpr (ht.2.trans_le (min_le_left _ _))
    have hsS := (hcut s hs.1).mpr (hs.2.trans_le (min_le_left _ _))
    change t • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ S \ T at htS
    change s • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ S \ T at hsS
    have h' := h ⟨ht.1, ht.2.trans_le hdr |>.trans hrR⟩
      ⟨hs.1, hs.2.trans_le hdr |>.trans hrR⟩ hts
    change s ^ m * (S \ T).indicator (g.pullbackVolumeDensity e) (s • (θ : EuclideanSpace ℝ (Fin (m + 1)))) /
        modelS (k^2) s ^ m ≤ t ^ m * (S \ T).indicator (g.pullbackVolumeDensity e)
          (t • (θ : EuclideanSpace ℝ (Fin (m + 1)))) / modelS (k^2) t ^ m at h'
    simpa only [H, indicator_of_mem htS, indicator_of_mem hsS] using h'
  have htest (t : ℝ) (ht : t ∈ Ioo 0 d) : 0 ≤ f t ∧ (m:ℝ)*(t⁻¹+k)*f t ≤ B t := by
    have htS := (hcut t ht.1).mpr (ht.2.trans_le (min_le_left _ _))
    apply hf' t ⟨ht.1, ht.2.trans_le hdr⟩
    rw [show g.edist p (e (t • θ.val)) = ENNReal.ofReal ‖t • θ.val‖ from htS.1.2,
      ENNReal.toReal_ofReal (norm_nonneg _), norm_smul, hθ, mul_one, Real.norm_of_nonneg ht.1.le]
  exact integral_radial_test_nonneg_of_majorant hm hd hk ((continuousOn_id.pow m).mul hHcont)
    (by simp [zero_pow hm.ne']) (fun t ht => (differentiableAt_id.pow m).mul (hHdiff t ht))
    (fun _ ht => mul_nonneg (pow_nonneg ht.1 m) (Real.sqrt_nonneg _)) hanti hf
    (fun t ht => (htest t ht).1) hB (fun t ht => (htest t ht).2)

end CheegerColding
