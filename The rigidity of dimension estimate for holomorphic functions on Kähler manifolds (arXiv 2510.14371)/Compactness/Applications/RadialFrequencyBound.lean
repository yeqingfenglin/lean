import Applications.RadialFrequencyErrors
import Applications.RadialFrequencyHeight
import Applications.RadialFrequencySlab

/-!
# Euler defect estimate from sharp potential data

Only three radii are used in the growth assumption. Two bound the
height at the ends of the scale interval. The last gives a rough
gradient bound throughout the region of integration.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace CheegerColding.RadialFrequency

open PoincareMT PoincareMT.LeviCivitaData KahlerRigidity.ExtremalSplit
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

local notation "Iᵣ" => (𝓡 (m+1))
local notation "I₀" => 𝓘(ℝ,ℝ)
local notation "TX" => TangentSpace (𝓡 (m+1))


open KahlerRigidity.Liu
open ConePotential (Sharp hessianError hessianError_nonneg)

variable {p : X} {u f : X → ℝ} {K : ParallelComplexStructure D}
  {V R L δ ε : ℝ}

variable {a b C Q M α η : ℝ}

theorem integral_error (hv : VolumeControl g p V) (hR : 0 < R) (hL : 0 < L)
    {F : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (hη : c*(V*L^(m+1)) ≤ η)
    (h : MeanBound g.volumeMeasure (ball p (L*R)) (fun x => |F x|) (c*M^2)) :
    |∫ x in ball p (L*R), F x ∂g.volumeMeasure| ≤
      η * (M^2*g.volumeMeasure.real (ball p R)) := by
  apply (abs_integral_le_integral_abs.trans h.le).trans
  apply (mul_le_mul_of_nonneg_left (hv.bound R L hR hL) (mul_nonneg hc (sq_nonneg M))).trans
  rw [show c*M^2*(V*L^(m+1)*g.volumeMeasure.real (ball p R)) =
    c*(V*L^(m+1))*(M^2*g.volumeMeasure.real (ball p R)) by ring]
  exact mul_le_mul_of_nonneg_right hη (mul_nonneg (sq_nonneg _) measureReal_nonneg)

variable [ProperSpace X]

theorem scalar_bound (hv : VolumeControl g p V)
    (S : Slab (((m+1:ℕ):ℝ)+2*α) (heightCost (m+1) V α) ε)
    (hu : Sharp K p (L*R) δ u) (hR : 0 < R) (hL : 3*S.b < L)
    (hδ : 0 < δ) (hs : δ*L^2 ≤ S.a^2) (hs' : δ*L^2 ≤ 1/2)
    (hC : 0 < C) (hw : ∀ z, -1 ≤ z → |deriv weight z| ≤ C ∧ |kernel z| ≤ C)
    (hQ : 0 < Q) (he : firstCost S.a L C Q δ * (V*L^(m+1)) ≤ S.η)
    (he' : fluxCost S.a S.b L C Q α δ * (V*L^(m+1)) ≤ S.η)
    (hf : ContMDiff Iᵣ I₀ ∞ f) (hh : ∀ x, D.laplacian f x = 0)
    (h₁ : ∀ x ∈ ball p (3*S.a*R), |f x| ≤ 2*(3*S.a)^α*M)
    (h₂ : ∀ x ∈ ball p (3*S.b*R), |f x| ≤ 2*(3*S.b)^α*M)
    (hb : ∀ x ∈ ball p (L*R), f x^2 ≤ Q*M^2)
    (hg : ∀ x ∈ ball p (L*R), energy D f x ≤ Q*M^2/R^2) :
    MeanBound g.volumeMeasure (ball p R) (defect D u f α) (ε*M^2) := by
  let _ := g.volumeMeasure_isLocallyFinite
  have hL' : 1 ≤ L := by linarith only [hL,S.right]
  have hL₀ := one_pos.trans_le hL'
  have hab : S.a ≤ S.b := by linarith only [S.left,S.right]
  refine ⟨integrable_ball_of_continuous (defect_continuous D hu.smooth hf α) p R,?_⟩
  rw [mul_assoc]
  refine S.bound (A g p u f (L*R) R α) (B D p u f (L*R) R α) _ _
    (mul_nonneg (sq_nonneg _) measureReal_nonneg) ?_
    (height_bound hv hu hf.continuous hR S.positive le_rfl hs
      (by linarith only [hab,hL]) h₁)
    (height_bound hv hu hf.continuous hR S.positive hab hs hL.le h₂) ?_
  · intro t ht
    have ht' := S.positive.trans_le ht.1
    exact integral_nonneg fun x => mul_nonneg (by positivity)
      (mul_nonneg (weight_bound _).1 (sq_nonneg _))
  intro t ht
  have ht' := S.positive.trans_le ht.1
  have hlo := fun x hx => lower_scale S.positive ht.1 hR hs (hu.value x hx)
  have hout (x : X) (hx : x ∈ ball p (L*R)) (hy : x ∉ closedBall p (3*S.b*R)) :
      2 ≤ u x/(t*R)^2 := by
    apply (hlo x hx).2
    rw [dist_comm]
    exact (show 3*t*R ≤ 3*S.b*R by gcongr; exact ht.2).trans
      (not_le.mp (mt mem_closedBall.mpr hy)).le
  obtain ⟨dA,dB⟩ := moment_derivatives D hu.smooth hf hh
    (p:=p) (r:=L*R) (by simpa only [Nat.cast_add,Nat.cast_one] using hu.laplacian)
    (mul_lt_mul_of_pos_right hL hR) ht' hR α hout
  refine ⟨_,_,_,dA,dB,?_,?_,?_,fun h => ?_⟩
  · exact integral_error hv hR hL₀ (by unfold firstCost; positivity) he
      (first_error_mean hu hf hR S.positive ht.1 hC hQ
        (fun x hx => (hw _ (hlo x hx).1).1) hb)
  · exact integral_error hv hR hL₀
      (by unfold fluxCost firstCost secondCost; positivity) he'
      (flux_error_mean hu hf α
        (first_error_mean hu hf hR S.positive ht.1 hC hQ
          (fun x hx => (hw _ (hlo x hx).1).1) hb)
        (second_error_mean hu hδ hf hR ht' ht.2 hC hQ
          (fun x hx => (hw _ (hlo x hx).1).2) hg))
  · exact integral_nonneg fun x => mul_nonneg (mul_nonneg (by norm_num)
      (weight_bound _).1) (sq_nonneg _)
  · exact dissipation_bound D hu.smooth hf h.1 hR hL' hs' hu.value α

end CheegerColding.RadialFrequency
