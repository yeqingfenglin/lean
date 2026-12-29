import CheegerColding.RadialWeakGreen

/-!
# Testing the distance Laplacian with the height error

The nonnegative test is the cutoff times the gap between the uniform
error bound and the signed approximation error. It is smooth along
admissible rays, with a derivative containing the radial pairing.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

open GradientEstimate

def heightTest (D : LeviCivitaData g) (p : X) (c ε C : ℝ) (u χ : X → ℝ) (x : X) : ℝ :=
  radialPair D p χ x * (ε - (u x + (g.edist p x).toReal - c)) -
    (radialPair D p u x + 1) * χ x +
    C * (χ x * (ε - (u x + (g.edist p x).toReal - c)))

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem radialPair_zero (D : LeviCivitaData g) (p : X) {χ : X → ℝ}
    {x : X} (hx : x ∉ tsupport χ) : radialPair D p χ x = 0 := by
  simp only [radialPair, D.gradient_eq_zero_of_notMem_tsupport hx, map_zero]

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem heightTest_zero (D : LeviCivitaData g) (p : X) (c ε C : ℝ) (u : X → ℝ)
    {χ : X → ℝ} {x : X} (hx : x ∉ tsupport χ) : heightTest D p c ε C u χ x = 0 := by
  simp [heightTest,radialPair_zero D p hx,image_eq_zero_of_notMem_tsupport hx]

theorem heightTest_integrable (D : LeviCivitaData g) (p : X) (c ε C : ℝ)
    {u χ : X → ℝ}
    (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u) (hc : HasCompactSupport u)
    (hχ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ χ) (hs : HasCompactSupport χ) :
    Integrable (heightTest D p c ε C u χ) g.volumeMeasure := by
  let V := tsupport χ
  let w (x : X) := ε - (u x + (g.edist p x).toReal - c)
  have hw : Continuous w :=
    continuous_const.sub ((hu.continuous.add (g.continuous_toReal_edist p)).sub continuous_const)
  have hU : IntegrableOn (radialPair D p u) V g.volumeMeasure :=
    (D.integral_distance_mul_laplacian p hu hc).1.integrableOn
  have hX : IntegrableOn (radialPair D p χ) V g.volumeMeasure :=
    (D.integral_distance_mul_laplacian p hχ hs).1.integrableOn
  have hs' : IsCompact V := hs
  have h1 : IntegrableOn (fun _ : X => (1:ℝ)) V g.volumeMeasure :=
    continuousOn_const.integrableOn_compact hs'
  have h2 : IntegrableOn (fun x => χ x * w x) V g.volumeMeasure :=
    (hχ.continuous.mul hw).continuousOn.integrableOn_compact hs'
  have hsub : Function.support (heightTest D p c ε C u χ) ⊆ V :=
    fun _ h => Classical.byContradiction fun hx => h (heightTest_zero D p c ε C u hx)
  rw [← integrableOn_iff_integrable_of_support_subset hsub]
  exact ((hX.mul_continuousOn hw.continuousOn hs').sub
    ((hU.add h1).mul_continuousOn hχ.continuous.continuousOn hs')).add (h2.const_mul C)

theorem heightTest_nonneg (D : LeviCivitaData g) (hm : 0 < m)
    (hcomp : MetricComplete g) {k A : ℝ} (hk : 0 ≤ k) (hA : 0 < A)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    (p : X) (c ε : ℝ) {u χ : X → ℝ}
    (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u) (hc : HasCompactSupport u)
    (hχ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ χ) (hs : HasCompactSupport χ)
    (hn : ∀ x, 0 ≤ χ x)
    (ha : ∀ x ∈ tsupport χ, A ≤ (g.edist p x).toReal)
    (he : ∀ x ∈ tsupport χ, u x + (g.edist p x).toReal - c ≤ ε) :
    0 ≤ ∫ x, heightTest D p c ε ((m:ℝ)*(A⁻¹+k)) u χ x ∂g.volumeMeasure := by
  have hcs : HasCompactSupport (heightTest D p c ε ((m:ℝ)*(A⁻¹+k)) u χ) := by
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport χ) from hs)
    intro x hx
    by_contra h
    exact hx (heightTest_zero D p c ε _ u h)
  apply integral_rayTest_nonneg D hm hcomp hk hA hRic p
    (heightTest_integrable D p c ε _ hu hc hχ hs) hcs
  intro r γ W hW hd hjet
  obtain ⟨a,has,hae,had⟩ := hjet χ hχ
  obtain ⟨b,hbs,hbe,hbd⟩ := hjet u hu
  refine ⟨fun t => a t * (ε - (b t + t - c)), ?_, ?_, ?_⟩
  · exact (has.mul (contDiff_const.sub ((hbs.add contDiff_id).sub contDiff_const))).of_le
      (by norm_num)
  · intro t ht ht'
    dsimp only
    rw [hae t ht,hbe t ht]
    by_cases hx : γ t ∈ tsupport χ
    · have h := he _ hx
      rw [ht'] at h
      exact ⟨mul_nonneg (hn _) (sub_nonneg.mpr h), fun _ => (ha _ hx).trans_eq ht'⟩
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · intro t ht
    have hder := (had t ht).mul ((((hbd t ht).add (hasDerivAt_id' t)).sub_const c).const_sub ε)
    change HasDerivAt (fun t => a t * (ε - (b t + t - c))) _ t at hder
    simp only [Pi.add_apply] at hder
    dsimp only [heightTest]
    rw [hder.deriv,hae t (hW ht),hbe t (hW ht),hd t ht]
    ring

end CheegerColding
