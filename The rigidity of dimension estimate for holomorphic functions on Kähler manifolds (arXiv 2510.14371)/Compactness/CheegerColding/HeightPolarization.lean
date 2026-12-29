import CheegerColding.UnitHeight
import CheegerColding.PolarizedError
import CheegerColding.FrameLinear

/-!
# Polarizing harmonic approximations

A nearly linear relation of three heights on the outer ball is a
gradient relation on the inner ball by the harmonic gradient estimate.
Polarization then controls each entry of the Gram matrix.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {o : X} {δ k c b : ℝ} {u v w f h j : X → ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem small_harmonic_gradient (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ y v, -(m:ℝ)*k^2*g.inner y v v ≤ D.ricci y v v)
    (hδ : 0 < δ) (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u)
    (hh : ∀ x ∈ ball o 10, D.laplacian u x = 0) (hb : ∀ x ∈ ball o 10, |u x| ≤ 4*δ)
    {x : X} (hx : x ∈ ball o 5) :
    g.tangentNorm x (D.gradient u x) ≤ 2*harmonicLip m*δ := by
  have hx' : x ∈ closedBall o (10/2) := by
    rw [show (10:ℝ)/2 = 5 by norm_num]
    exact ball_subset_closedBall hx
  let _ : ProperSpace X := proper_of_complete hc hd
  have ht := harmonic_gradient_estimate D hm hc hd hk hRic
    (by norm_num : (0:ℝ) < 10) hu.contMDiffOn hh hb hx'
  have hl := harmonicLip_pos m
  apply le_of_sq_le_sq _ (by positivity)
  rw [gradNorm_sq]
  have hk₂ : 1 / (10:ℝ)^2 + k^2 ≤ 2 := by nlinarith
  apply ht.trans
  calc
    _ ≤ 16 * (4*(m:ℝ)+24) * 2 * (4*δ)^2 := by gcongr
    _ = _ := by
      rw [mul_pow,mul_pow,mul_pow,harmonicLip,Real.sq_sqrt (by positivity)]
      ring

theorem UnitHeight.relation (hu : UnitHeight D o δ f u) (hv : UnitHeight D o δ h v)
    (hw : UnitHeight D o δ j w) (hm : 0 < m)
    (hcomp : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ y v, -(m:ℝ)*k^2*g.inner y v v ≤ D.ricci y v v)
    (hδ : 0 < δ) (hc : 0 ≤ c) (hc' : c ≤ 2) (he : ∀ x, c*j x = f x + h x)
    {x : X} (hx : x ∈ ball o 5) :
    g.tangentNorm x (D.gradient u x + D.gradient v x - c • D.gradient w x) ≤
      2*harmonicLip m*δ := by
  let U := fun y => u y + v y
  let W := fun y => (-c) * w y
  have hU : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ U := hu.smooth.add hv.smooth
  have hW : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ W := contMDiff_const.mul hw.smooth
  have hh : ∀ y ∈ ball o 10, D.laplacian (fun z => U z + W z) y = 0 := by
    intro y hy
    rw [D.laplacian_add hU hW]
    unfold U W
    rw [D.laplacian_add hu.smooth hv.smooth,D.laplacian_const_mul,hu.harmonic y hy,
      hv.harmonic y hy,hw.harmonic y hy,mul_zero,add_zero,add_zero]
  have hb : ∀ y ∈ ball o 10, |U y + W y| ≤ 4*δ := fun y hy =>
    approximate_linear_relation hc hc' (he y) (hu.close y hy) (hv.close y hy) (hw.close y hy)
  have ht := small_harmonic_gradient D hm hcomp hd hk hk' hRic hδ
    (show ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (fun y => U y + W y) from hU.add hW) hh hb hx
  rw [D.gradient_add ((hU x).mdifferentiableAt (by simp)) ((hW x).mdifferentiableAt (by simp))] at ht
  unfold U W at ht
  rw [D.gradient_add ((hu.smooth x).mdifferentiableAt (by simp))
    ((hv.smooth x).mdifferentiableAt (by simp)),gradient_scalar_mul,neg_smul,← sub_eq_add_neg] at ht
  exact ht

theorem UnitHeight.gram_pair (hu : UnitHeight D o δ f u) (hv : UnitHeight D o δ h v)
    (hw : UnitHeight D o δ j w) (hm : 0 < m)
    (hcomp : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ y v, -(m:ℝ)*k^2*g.inner y v v ≤ D.ricci y v v)
    (hδ : 0 < δ) (hc : 0 ≤ c) (hc' : c ≤ 2) (hc₂ : c^2 = 2 + 2*b)
    (he : ∀ x, c*j x = f x + h x) {x : X} (hx : x ∈ ball o 5) :
    |g.inner x (D.gradient u x) (D.gradient v x) - b| ≤
      4*(harmonicLip m)^2*δ + |energy D u x - 1| + |energy D v x - 1| +
        2*|energy D w x - 1| := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hx' : x ∈ ball o 10 := ball_subset_ball (by norm_num : (5:ℝ) ≤ 10) hx
  have h₁ := hu.relation hv hw hm hcomp hd hk hk' hRic hδ hc hc' he hx
  rw [← gradNorm_sq,← gradNorm_sq,← gradNorm_sq]
  exact polarized_error (x := D.gradient u x) (y := D.gradient v x) (z := D.gradient w x)
    (harmonicLip_pos m).le (hu.lip _ hx') (hv.lip _ hx') (hw.lip _ hx') hc hc' hc₂ h₁

end CheegerColding
