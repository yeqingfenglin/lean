import CheegerColding.FluxCut
import CheegerColding.RadialWeakGreen

/-!
# Green's identity for truncated radial fields

The adjoint test is locally Lipschitz in every chart, including the
center and the cut locus. The derivative calculation uses two null
spheres and almost everywhere differentiability of distance.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped NNReal

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

theorem green_lipschitz_radial (D : LeviCivitaData g) (p : X) {φ u : X → ℝ}
    (hφ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u) {χ : ℝ → ℝ} (hχ : LocallyLipschitz χ) :
    let f := fun x => χ (g.edist p x).toReal * u x
    Integrable (fun x => mvfderiv (𝓡 (m+1)) f x (D.gradient φ x)) g.volumeMeasure ∧
      (∫ x, f x * D.laplacian φ x ∂g.volumeMeasure) =
        -∫ x, mvfderiv (𝓡 (m+1)) f x (D.gradient φ x) ∂g.volumeMeasure := by
  obtain ⟨K⟩ := g.nonempty_compactExhaustion
  let : SigmaCompactSpace X :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨K, K.isCompact, K.iUnion_eq⟩
  have hf := (hχ.continuous.comp (g.continuous_toReal_edist p)).mul hu.continuous
  apply D.integral_mul_laplacian_of_locally_lipschitz hf _ hφ hc
  intro a
  let e := chartAt (EuclideanSpace ℝ (Fin (m+1))) a
  let d := fun z => (g.edist p (e.symm z)).toReal
  obtain ⟨U,hU,ha,hs,L,hl⟩ := g.exists_lipschitz_coordinate_nhds_of_distance_lipschitz
    (g.abs_toReal_edist_sub_le p) a
  obtain ⟨J,T,hT,hJ⟩ := hχ (d (e a))
  have hA : U ∩ d ⁻¹' T ∈ 𝓝 (e a) :=
    inter_mem (hU.mem_nhds ha) ((hl.continuousOn.continuousAt (hU.mem_nhds ha)) hT)
  let i := fun z => (z, χ (d z))
  have hi : LipschitzOnWith (max 1 (J*L)) i (U ∩ d ⁻¹' T) :=
    LipschitzWith.id.lipschitzOnWith.prodMk
      (hJ.comp (hl.mono inter_subset_left) (fun _ hx => hx.2))
  have hsm : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin (m+1)) × ℝ =>
      z.2 * u (e.symm z.1)) (i (e a)) :=
    by
      have h₁ : ContDiffAt ℝ 1 (u ∘ e.symm) (e a) := smooth_in_chart hu a
      have h₂ : ContDiffAt ℝ 1 Prod.fst (i (e a)) := contDiffAt_fst
      have h₃ := h₁.comp (i (e a)) h₂
      exact contDiffAt_snd.mul h₃
  obtain ⟨B,W,hW,hB⟩ := hsm.exists_lipschitzOnWith
  have hn : (U ∩ d ⁻¹' T) ∩ i ⁻¹' W ∈ 𝓝 (e a) :=
    inter_mem hA ((hi.continuousOn.continuousAt hA) hW)
  obtain ⟨V,hV,ho,hmem⟩ := _root_.mem_nhds_iff.mp hn
  refine ⟨V,ho,hmem,fun _ hx => hs (hV hx).1.1, B * max 1 (J*L), ?_⟩
  exact hB.comp (hi.mono (fun _ hx => (hV hx).1)) (fun _ hx => (hV hx).2)

def fluxForm (D : LeviCivitaData g) (p : X) (u : X → ℝ) (s : ℝ) (x : X) : ℝ :=
  fluxCut (m+1) s (dist p x) * energy D u x +
    deriv (fluxCut (m+1) s) (dist p x) * ((u x - u p) * radialPair D p u x)

theorem harmonic_flux (D : LeviCivitaData g) (p : X) {s : ℝ} (hs : 0 < s)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hn : ∀ r : ℝ, 0 < r → g.volumeMeasure (sphere p r) = 0)
    {u : X → ℝ} (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u) (hc : HasCompactSupport u)
    (hh : ∀ x ∈ ball p s, D.laplacian u x = 0) :
    IntegrableOn (fluxForm D p u s) (ball p s) g.volumeMeasure ∧
      (∫ x in ball p s, fluxForm D p u s x ∂g.volumeMeasure) = 0 := by
  let d (x : X) := (g.edist p x).toReal
  let χ := fluxCut (m+1) s
  let f := fun x => χ (d x) * (u x - u p)
  obtain ⟨hi,he⟩ := green_lipschitz_radial D p hu hc
    (hu.sub (contMDiff_const (c := u p))) (locallyLipschitz_fluxCut (m+1) hs)
  have hz : (fun x => f x * D.laplacian u x) = fun _ => (0:ℝ) := by
    ext x
    by_cases hx : x ∈ ball p s
    · simp [hh x hx]
    · have h : s ≤ d x := by rw [show d x = dist x p by rw [dist_comm,hd]]; exact not_lt.mp hx
      simp [f,χ,fluxCut_zero _ hs h]
  rw [hz,integral_zero,eq_neg_iff_add_eq_zero,zero_add] at he
  have ha : (fun x => mvfderiv (𝓡 (m+1)) f x (D.gradient u x)) =ᵐ[g.volumeMeasure]
      (ball p s).indicator (fluxForm D p u s) := by
    have hae (r : ℝ) (hr : 0 < r) : ∀ᵐ x ∂g.volumeMeasure, d x ≠ r := by
      rw [ae_iff]
      apply measure_mono_null _ (hn r hr)
      intro x hx
      rw [mem_sphere,dist_comm,hd]
      exact not_not.mp hx
    filter_upwards [g.ae_mDifferentiableAt_distance p,hae s hs,hae _ (half_pos hs)]
      with x hx hr hr'
    have hd' : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) d x := hx
    have hχ : DifferentiableAt ℝ χ (d x) := (fluxCut_deriv (m+1) hs hr hr').1
    have hc' := hχ.mdifferentiableAt.comp x hd'
    have hdu := (hu x).mdifferentiableAt (by simp)
    have hdv : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) (fun z => u z - u p) x := hdu.sub (mdifferentiableAt_const (c := u p))
    have hpair : mvfderiv (𝓡 (m+1)) (χ ∘ d) x (D.gradient u x) =
        deriv χ (d x) * radialPair D p u x := by
      rw [← D.inner_gradient,D.gradient_comp hd' hχ]
      simp only [map_smul,smul_apply,smul_eq_mul,D.inner_gradient]
      rfl
    change mvfderiv (𝓡 (m+1)) (fun z => (χ ∘ d) z * (u z - u p)) x (D.gradient u x) = _
    rw [mvfderiv_fun_mul hc' hdv,mvfderiv_fun_sub hdu (mdifferentiableAt_const (c := u p)),
      mvfderiv_const]
    simp only [sub_zero,add_apply,smul_apply,smul_eq_mul,hpair,Function.comp_apply]
    have heq : dist p x = d x := hd _ _
    by_cases hm : x ∈ ball p s
    · rw [indicator_of_mem hm,fluxForm,energy,heq,D.inner_gradient]
      unfold χ
      ring
    · have ht : s < d x := lt_of_le_of_ne (by rw [← heq,dist_comm]; exact not_lt.mp hm) (Ne.symm hr)
      have hz' : deriv χ (d x) = 0 := by
        have hh' : HasDerivAt χ 0 (d x) := by
          apply (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
          filter_upwards [lt_mem_nhds ht] with r hr using fluxCut_zero _ hs hr.le
        exact hh'.deriv
      rw [indicator_of_notMem hm,hz',show χ (d x) = 0 from fluxCut_zero _ hs ht.le]
      ring
  exact ⟨(integrable_indicator_iff measurableSet_ball).mp (hi.congr ha),
    (integral_indicator measurableSet_ball).symm.trans ((integral_congr_ae ha.symm).trans he)⟩

end CheegerColding
