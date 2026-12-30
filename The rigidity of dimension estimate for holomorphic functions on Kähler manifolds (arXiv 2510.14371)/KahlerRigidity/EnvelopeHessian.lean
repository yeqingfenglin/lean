/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/Synge/Isometry.lean.
-/
import KahlerRigidity.EnvelopeEnergy
import KahlerRigidity.EnvelopeBasic
import PoincareLib.Geometry.Riemannian.Comparison.Hessian.Geodesic
import PoincareLib.Geometry.Riemannian.Comparison.Synge.Variation.Realization

/-!
# Hessian comparison at a two-point maximum

The smooth upper support for half the squared distance can be used even
when the endpoints are cut points. Along the endpoint geodesics the
second derivatives of the two test functions are their scalar Hessians.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter PoincareMT
open scoped Topology ContDiff Manifold Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure.Envelope

open Synge CoordinateExponential ConnectionVariation ConnectionAlongCurve ConjugateVariation

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {M : Type*} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {γ η₀ η₁ : ℝ → M}
  {V : ℝ → EuclideanSpace ℝ (Fin n)}

theorem deriv_chart_eq_velocity {q : ℝ → M} {t : ℝ} {p : M}
    (hq : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) q t) (hp : q t = p) :
    deriv (fun s => extChartAt (𝓡 n) p (q s)) t =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1 := by
  have hc : MDifferentiableAt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (q t) := by
    rw [hp]
    exact mdifferentiableAt_extChartAt (mem_chart_source _ p)
  have hchain := mfderiv_comp t hc hq
  rw [mfderiv_eq_fderiv] at hchain
  have hv := congrArg (fun L => L (1 : ℝ)) hchain
  change (fderiv ℝ (fun s => extChartAt (𝓡 n) p (q s)) t) 1 =
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (q t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) at hv
  rw [fderiv_eq_smul_deriv, one_smul] at hv
  have hid : ∀ v : TangentSpace (𝓡 n) (q t),
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (q t) v = v := by
    rw [hp]
    intro v
    rw [mfderiv_extChartAt_self]
    rfl
  rw [hid] at hv
  exact hv

private theorem endpoint_derivatives (D : LeviCivitaData g)
    {f : M → ℝ} {x : M} {v : EuclideanSpace ℝ (Fin n)}
    (hf : SmoothGerm n f x) {η : ℝ → M} {δ : ℝ} (hδ : 0 < δ)
    (hη : g.IsGeodesicOn η (Ioo (-δ) δ)) (hη0 : η 0 = x)
    (hηv : HasDerivAt (fun s => extChartAt (𝓡 n) x (η s)) v 0) :
    (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (f ∘ η) s) ∧
      HasDerivAt (deriv (f ∘ η)) (D.hessian f x v v) 0 := by
  obtain ⟨U,hs,ho,hx⟩ := mem_nhds_iff.mp hf
  have hU : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U := fun z hz =>
    (show ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f z from hs hz).contMDiffWithinAt
  have ht : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ,hδ⟩
  have h0 : η 0 ∈ U := by rwa [hη0]
  have hcurve := hη.contMDiffAt ht
  constructor
  · filter_upwards [isOpen_Ioo.mem_nhds ht,
      hcurve.continuousAt.preimage_mem_nhds (ho.mem_nhds h0)] with s hs hu
    have ht' : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 f (η s) :=
      (hU.contMDiffAt (ho.mem_nhds hu)).of_le (by simp)
    exact (contMDiffAt_iff_contDiffAt.mp
      (ht'.comp s
        (hη.contMDiffAt hs))).differentiableAt (by simp)
  · have h := D.hasDerivAt_deriv_comp_geodesic_of_contMDiffOn ho hU hη ht h0
    have hd := hcurve.mdifferentiableAt (by simp)
    have hvel : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η 0 1 = v :=
      (deriv_chart_eq_velocity hd hη0).symm.trans hηv.deriv
    rw [hvel,hη0] at h
    exact h

private theorem derivative_bound {a E b : ℝ → ℝ} {A Q B : ℝ}
    (ha : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ a s)
    (hE : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ E s)
    (hb : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ b s)
    (ha' : HasDerivAt (deriv a) A 0) (hE' : HasDerivAt (deriv E) Q 0)
    (hb' : HasDerivAt (deriv b) B 0)
    (hm : IsLocalMin (fun s => a s + 2 * E s - b s) 0) :
    B ≤ A + 2 * Q := by
  have h' : HasDerivAt (deriv (fun s => a s + 2 * E s - b s)) (A + 2 * Q - B) 0 := by
    apply ((ha'.add (hE'.const_mul 2)).sub hb').congr_of_eventuallyEq
    filter_upwards [ha,hE,hb] with s hs ht hu
    exact ((hs.hasDerivAt.add (ht.hasDerivAt.const_mul 2)).sub hu.hasDerivAt).deriv
  have hn := deriv_deriv_nonneg_of_isLocalMin hm
    ((ha.self_of_nhds.continuousAt.add
      (continuousAt_const.mul hE.self_of_nhds.continuousAt)).sub hb.self_of_nhds.continuousAt)
  rw [h'.deriv] at hn
  exact sub_nonneg.mp hn

/-- A local maximum of the two-point expression with quadratic penalty. -/
def UpperPair (φ f : M → ℝ) (x y : M) : Prop :=
  ∀ᶠ z : M × M in 𝓝 (x,y),
    f z.2 - (dist z.1 z.2)^2 - φ z.1 ≤ f y - (dist x y)^2 - φ x

theorem hessian_index (D : LeviCivitaData g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {I : Set ℝ} (hI : IsOpen I) (hsub : Icc 0 1 ⊆ I) (hgeo : g.IsGeodesicOn γ I)
    (hV : ∀ t ∈ I, ContDiffAt ℝ ∞ (chartField γ (γ t) V) t)
    (hC : 0 < dist (γ 0) (γ 1))
    (hspeed : ∀ t ∈ Icc (0:ℝ) 1, g.tangentNorm (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = dist (γ 0) (γ 1))
    {φ f : M → ℝ} (hφ : SmoothGerm n φ (γ 0)) (hf : SmoothGerm n f (γ 1))
    (hpair : UpperPair φ f (γ 0) (γ 1)) :
    IntervalIntegrable (intrinsicIndexIntegrand g D γ V) MeasureTheory.volume 0 1 ∧
      D.hessian f (γ 1) (V 1) (V 1) ≤ D.hessian φ (γ 0) (V 0) (V 0) +
        2 * (∫ t in (0:ℝ)..1, intrinsicIndexIntegrand g D γ V t) := by
  obtain ⟨δ₀,hδ₀,_,η₀,hη₀,hη₀0,hη₀v⟩ := g.exists_geodesic_initial_data (γ 0) (V 0)
  obtain ⟨δ₁,hδ₁,_,η₁,hη₁,hη₁0,hη₁v⟩ := g.exists_geodesic_initial_data (γ 1) (V 1)
  obtain ⟨R⟩ := exists_geodesicVariation g zero_lt_one hI hsub hgeo hV
    hδ₀ hδ₁ hη₀ hη₁ hη₀0 hη₁0 hη₀v hη₁v
  obtain ⟨hint,E,hE0,hE,hdE,hddE⟩ := energy_support R D hd hsub hgeo hV hC hspeed
    (by rw [hη₀0,hη₁0])
  obtain ⟨hdφ,hddφ⟩ := endpoint_derivatives D hφ hδ₀ hη₀ hη₀0 hη₀v
  obtain ⟨hdf,hddf⟩ := endpoint_derivatives D hf hδ₁ hη₁ hη₁0 hη₁v
  refine ⟨hint,derivative_bound hdφ hdE hdf hddφ hddE hddf ?_⟩
  have hc₀ : ContinuousAt η₀ 0 := (hη₀.contMDiffAt ⟨neg_neg_of_pos hδ₀,hδ₀⟩).continuousAt
  have hc₁ : ContinuousAt η₁ 0 := (hη₁.contMDiffAt ⟨neg_neg_of_pos hδ₁,hδ₁⟩).continuousAt
  have hcurves : Tendsto (fun s => (η₀ s,η₁ s)) (𝓝 0) (𝓝 (γ 0,γ 1)) := by
    rw [← hη₀0,← hη₁0]
    exact hc₀.tendsto.prodMk_nhds hc₁.tendsto
  filter_upwards [hcurves.eventually hpair,hE] with s hs he
  simp only [Function.comp_apply,hη₀0,hη₁0,hE0]
  linarith only [hs,he]

end KahlerRigidity.Liu.ParallelComplexStructure.Envelope
