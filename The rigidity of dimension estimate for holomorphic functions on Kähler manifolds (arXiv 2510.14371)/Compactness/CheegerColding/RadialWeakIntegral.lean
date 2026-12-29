/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/Laplacian/Weak/Integral.lean.
The polar integral now admits tests that depend on distance and smooth functions.
-/
import CheegerColding.RadialWeakRay
import PoincareLib.Geometry.Riemannian.Comparison.Laplacian.Weak.Integral

/-!
# Radial tests of mixed regularity

Each smooth observable restricts to a smooth function along the ray. On
minimizing subintervals its derivative is the radial differential almost
everywhere. The test can therefore also use the radius as a variable.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Poincare.VolumeComparison

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

/-- The almost-everywhere radial derivative of a smooth function. -/
def radialPair (D : LeviCivitaData g) (p : X) (u : X → ℝ) (x : X) : ℝ :=
  mvfderiv (𝓡 (m+1)) (fun y => (g.edist p y).toReal) x (D.gradient u x)

/-- A test on a parametrized ray can be built using any finite list of
smooth functions and the radius. The set W records regular minimizing
parameters, and is only needed for the derivative identity. -/
def RayTest (D : LeviCivitaData g) (p : X) (A C : ℝ) (F : X → ℝ) : Prop :=
  ∀ (r : ℝ) (γ : ℝ → X) (W : Set ℝ), W ⊆ Ioo 0 r →
    (∀ t ∈ W, (g.edist p (γ t)).toReal = t) →
    (∀ u : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u →
      ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ t ∈ Ioo 0 r, v t = u (γ t)) ∧
        ∀ t ∈ W, HasDerivAt v (radialPair D p u (γ t)) t) →
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧
      (∀ t ∈ Ioo 0 r, (g.edist p (γ t)).toReal = t → 0 ≤ f t ∧ (f t ≠ 0 → A ≤ t)) ∧
      ∀ t ∈ W, F (γ t) = deriv f t + C * f t

/-- The comparison term may be continuous even for tests meeting the center. -/
def RayTestMajorant (D : LeviCivitaData g) (p : X) (k : ℝ) (F : X → ℝ) : Prop :=
  ∀ (r : ℝ) (γ : ℝ → X) (W : Set ℝ), W ⊆ Ioo 0 r →
    (∀ t ∈ W, (g.edist p (γ t)).toReal = t) →
    (∀ u : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u →
      ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ t ∈ Ioo 0 r, v t = u (γ t)) ∧
        ∀ t ∈ W, HasDerivAt v (radialPair D p u (γ t)) t) →
    ∃ f B : ℝ → ℝ, ContDiff ℝ 1 f ∧ Continuous B ∧
      (∀ t ∈ Ioo 0 r, (g.edist p (γ t)).toReal = t → 0 ≤ f t ∧ (m:ℝ)*(t⁻¹+k)*f t ≤ B t) ∧
      ∀ t ∈ W, F (γ t) = deriv f t + B t

set_option maxHeartbeats 900000 in
theorem integral_rayTestMajorant_nonneg (D : LeviCivitaData g) (hm : 0 < m)
    (hc : MetricComplete g) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    (p : X) {F : X → ℝ} (hFint : Integrable F g.volumeMeasure) (hcF : HasCompactSupport F)
    (htest : RayTestMajorant D p k F) :
    0 ≤ ∫ x, F x ∂g.volumeMeasure := by
  classical
  obtain ⟨C, hC⟩ := hcF.exists_bound_of_continuousOn (g.continuous_toReal_edist p).continuousOn
  let r := max C 0 + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_right C 0]
  have hsupport : tsupport F ⊆ g.ball p r := by
    intro x hx
    have hxC : (g.edist p x).toReal ≤ C := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using hC x hx
    change g.edist p x < ENNReal.ofReal r
    apply (ENNReal.toReal_lt_toReal (g.edist_ne_top p x) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hr.le]
    dsimp [r]
    linarith [le_max_left C 0]
  let R := r + 1
  have hrR : r < R := by dsimp [R]; linarith
  have hR : 0 < R := hr.trans hrR
  have hcompact := g.isCompact_closure_ball_of_metricComplete hc p R
  obtain ⟨L, e, hL, he, he0, hed, hgeo, hcut, hinj, _⟩ :=
    exists_precompact_polar_volume g p (by omega) hR hcompact
  have hcover := image_localMinimizingSet_eq_ball g p hR hcompact L e hL he0 hed
    (fun v hv => (hgeo v hv).1)
  let S := localMinimizingSet (fun v => g.edist p (e v)) R
  let T := terminalRadialPoints S R
  let P := fun (f : X → ℝ)
      (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (t : ℝ) =>
    t ^ m * (S \ T).indicator (fun v => f (e v) * g.pullbackVolumeDensity e v)
      (t • (θ : EuclideanSpace ℝ (Fin (m + 1))))
  let Q := fun (f : X → ℝ) θ => ∫ t in Ioo (0 : ℝ) r, P f θ t
  let H := fun (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (t : ℝ) =>
    (S \ T).indicator (g.pullbackVolumeDensity e)
      (t • (θ : EuclideanSpace ℝ (Fin (m + 1))))
  have hP (f : X → ℝ) (θ) (t) :
      P f θ t = (t ^ m * H θ t) * f (e (t • (θ : EuclideanSpace ℝ (Fin (m + 1))))) := by
    dsimp [P, H]
    rw [indicator_mul_right]
    ring
  have hFzero : ∀ x ∉ g.ball p r, F x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun hs => hx (hsupport hs))
  have hpolar (f : X → ℝ) (hi : Integrable f g.volumeMeasure)
      (hz : ∀ x ∉ g.ball p r, f x = 0) :
      (∫ x, f x ∂g.volumeMeasure) = ∫ θ, Q f θ ∂volume.toSphere := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    simpa only [Q, P, S, T, Nat.add_sub_cancel] using
      integral_ball_eq_polar_of_injOn g p (by omega) hr hrR.le he hcover hcut hinj hi.integrableOn
  have hae := ae_ae_polar_of_ae_ball_of_injOn g p hr hrR.le he hcover hcut hinj
    (ae_restrict_of_ae (g.ae_mDifferentiableAt_distance p))
  rw [hpolar F hFint hFzero]
  apply integral_nonneg_of_ae
  filter_upwards [hae] with θ hθ
  let γ (t : ℝ) := e (t • θ.val)
  let W := {t : ℝ | t ∈ Ioo 0 r ∧ t • θ.val ∈ S \ T ∧
    MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ, ℝ) (fun y => (g.edist p y).toReal) (γ t)}
  have hd (t : ℝ) (ht : t ∈ W) : (g.edist p (γ t)).toReal = t := by
    have hdist : g.edist p (γ t) = ENNReal.ofReal ‖t • θ.val‖ := ht.2.1.1.2
    rw [hdist, ENNReal.toReal_ofReal (norm_nonneg _), norm_smul,
      mem_sphere_zero_iff_norm.mp θ.property, mul_one, Real.norm_of_nonneg ht.1.1.le]
  have hjet (u : X → ℝ) (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u) :
      ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ t ∈ Ioo 0 r, v t = u (γ t)) ∧
        ∀ t ∈ W, HasDerivAt v (radialPair D p u (γ t)) t := by
    obtain ⟨v,hv,_,heq⟩ := Poincare.Manifold.exists_contDiff_radial_test hr hrR he hu
      θ.val (mem_sphere_zero_iff_norm.mp θ.property)
    refine ⟨v,hv,fun t ht => (heq t (Ioo_subset_Icc_self ht)).self_of_nhds, ?_⟩
    intro t ht
    have hv' := (hv.differentiable (by simp) t).hasDerivAt
    rw [(heq t (Ioo_subset_Icc_self ht.1)).deriv_eq] at hv'
    unfold radialPair γ
    rw [g.mvfderiv_distance_gradient_eq_radial_deriv D he
      (fun v hv s hs => ((hgeo v hv).2 s hs).1)
      (fun v hv s hs => ((hgeo v hv).2 s hs).2)
      (mem_sphere_zero_iff_norm.mp θ.property) ht.1.1 ht.2.1 ht.2.2
      ((hu _).mdifferentiableAt (by simp))]
    exact hv'
  obtain ⟨f,B,hf,hB,hpos,heq⟩ := htest r γ W (fun _ h => h.1) hd hjet
  have hrad := radial_integral_of_ricci g D hm hr hrR hL he he0 hed hgeo hk
    (fun x _ => hRic x) θ hf hB hpos
  apply hrad.trans_eq
  apply integral_congr_ae
  filter_upwards [hθ, ae_restrict_mem measurableSet_Ioo] with t ht htr
  rw [hP]
  by_cases hh : H θ t = 0
  · change (t ^ m * H θ t) * _ = _
    simp [hh]
  have htS : t • θ.val ∈ S \ T := by
    by_contra hnot
    exact hh (indicator_of_notMem hnot _)
  rw [heq t ⟨htr,htS,ht hh⟩]

theorem integral_rayTest_nonneg (D : LeviCivitaData g) (hm : 0 < m)
    (hc : MetricComplete g) {k A : ℝ} (hk : 0 ≤ k) (hA : 0 < A)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    (p : X) {F : X → ℝ} (hFint : Integrable F g.volumeMeasure) (hcF : HasCompactSupport F)
    (htest : RayTest D p A ((m:ℝ)*(A⁻¹+k)) F) :
    0 ≤ ∫ x, F x ∂g.volumeMeasure := by
  apply integral_rayTestMajorant_nonneg D hm hc hk hRic p hFint hcF
  intro r γ W hW hd hjet
  obtain ⟨f,hf,hpos,heq⟩ := htest r γ W hW hd hjet
  refine ⟨f,fun t => (m:ℝ)*(A⁻¹+k)*f t,hf,continuous_const.mul hf.continuous,?_,heq⟩
  intro t ht hdist
  obtain ⟨hn,hs⟩ := hpos t ht hdist
  refine ⟨hn,?_⟩
  by_cases hz : f t = 0
  · simp [hz]
  have hle : t⁻¹ ≤ A⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hA (hs hz)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hle le_rfl) (Nat.cast_nonneg _)) hn

end CheegerColding
