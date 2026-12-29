import CheegerColding.DistanceCorrection
import CheegerColding.PoleRelation

/-!
# Small upper slopes for three-pole Euclidean relations
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {o : X} {δ k c b : ℝ} {u v w f h j : X → ℝ}
  {ε t : ℝ}

theorem UnitHeight.relation_lip (hu : UnitHeight D o δ f u) (hv : UnitHeight D o δ h v)
    (hw : UnitHeight D o δ j w) (hm : 0 < m)
    (hcomp : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ y v, -(m:ℝ)*k^2*g.inner y v v ≤ D.ricci y v v)
    (hδ : 0 < δ) (hc : 0 ≤ c) (hc' : c ≤ 2) (he : ∀ x, c*j x = f x + h x)
    (hε : 2*harmonicLip m*δ ≤ ε)
    {x : X} (hx : x ∈ ball o (1/32)) (y : X) (hy : dist x y < 1/16) :
    |(u x + v x - c*w x) - (u y + v y - c*w y)| ≤ ε * dist x y := by
  let U := fun y => u y + v y
  let W := fun y => (-c) * w y
  have hU : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ U := hu.smooth.add hv.smooth
  have hW : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ W := contMDiff_const.mul hw.smooth
  let F := fun y => U y + W y
  have hF : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ F := hU.add hW
  have hl (z : X) (hz : z ∈ ball o 5) : g.tangentNorm z (D.gradient F z) ≤ ε := by
    unfold F
    rw [D.gradient_add ((hU z).mdifferentiableAt (by simp)) ((hW z).mdifferentiableAt (by simp))]
    unfold U W
    rw [D.gradient_add ((hu.smooth z).mdifferentiableAt (by simp))
      ((hv.smooth z).mdifferentiableAt (by simp)),gradient_scalar_mul,neg_smul,← sub_eq_add_neg]
    exact (hu.relation hv hw hm hcomp hd hk hk' hRic hδ hc hc' he hz).trans hε
  have hL := harmonicLip_pos m
  have h₁ : x ∈ ball o (1/4) := ball_subset_ball (by norm_num : (1/32:ℝ) ≤ 1/4) hx
  have h₂ : y ∈ ball x 1 := mem_ball.mpr (by linarith [dist_comm x y])
  simpa only [F,U,W,neg_mul,sub_eq_add_neg] using
    lipschitz_of_gradient hcomp hd hF hl (le_trans (by positivity) hε) h₁ h₂

theorem UnitHeight.pole_measure (hu : UnitHeight D o δ f u) (hv : UnitHeight D o δ h v)
    (hw : UnitHeight D o δ j w) (hm : 0 < m)
    (hcomp : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ y v, -(m:ℝ)*k^2*g.inner y v v ≤ D.ricci y v v)
    (hδ : 0 < δ) (hc : 0 ≤ c) (hc' : c ≤ 2) (he : ∀ x, c*j x = f x + h x)
    (hδ' : δ ≤ 1) (hp : 0 < ε) (hε : 2*harmonicLip m*δ ≤ ε)
    {a b d : X}
    (ha : ∀ x ∈ ball o 5, |t - dist x a - f x| ≤ δ/2)
    (hb : ∀ x ∈ ball o 5, |t - dist x b - h x| ≤ δ/2)
    (hd' : ∀ x ∈ ball o 5, |t - dist x d - j x| ≤ δ/2) :
    g.volumeMeasure (slopeBad o (1/32) (1/16) (5*ε) 0 (poleRelation a b d c)) ≤
      3 * correctionCost m ε * ENNReal.ofReal δ * g.volumeMeasure (ball o 5) := by
  have hsub := slopeBad_subset_three (a := a) (b := b) (d := d) hc hc'
    (fun _ hx => hu.relation_lip hv hw hm hcomp hd hk hk' hRic hδ hc hc' he hε hx)
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
  have h₁ := hu.distance_correction hcomp hd hk hk' hRic hδ hδ' hp ha
  have h₂ := hv.distance_correction hcomp hd hk hk' hRic hδ hδ' hp hb
  have h₃ := hw.distance_correction hcomp hd hk hk' hRic hδ hδ' hp hd'
  exact (add_le_add ((measure_union_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring)

end CheegerColding
