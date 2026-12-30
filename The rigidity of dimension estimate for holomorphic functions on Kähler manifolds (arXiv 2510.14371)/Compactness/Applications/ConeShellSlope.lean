import Applications.ConeShellBasic
import KahlerRigidity.DomainSupport
import KahlerRigidity.JetGerm

/-!
# Interior Lipschitz control for functions holomorphic on a ball

Only the real and imaginary parts are extended before applying the
local version of the Cheng–Yau estimate on a smaller ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {q x : X} {R δ ε s a c : ℝ} {u : X → ℝ} {b : Fin k → X → ℝ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))



variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X]

local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "Iℂ" => 𝓘(ℂ, ℂ)

open KahlerRigidity UniformWeight

variable [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

def shellSlope (m : ℕ) (B : ℝ) := 40 * ChengYau.realConstant m * B

theorem shellSlope_pos (m : ℕ) {B : ℝ} (hB : 0 < B) : 0 < shellSlope m B := by
  have := ChengYau.realConstant_pos m
  unfold shellSlope
  positivity

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
theorem extend_parts [ProperSpace X] (ha : K.AtlasCompatible n)
    {f : X → ℂ} {r : ℝ} (hr : r < R)
    (hf : MDifferentiableOn Iₙ Iℂ f (ball q R)) :
    ∃ u v : X → ℝ, ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u ∧ ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ v ∧
      ∀ y, dist q y ≤ r →
        u y = (f y).re ∧ v y = (f y).im ∧ D.laplacian u y = 0 ∧ D.laplacian v y = 0 := by
  have hs : closedBall q r ⊆ ball q R := closedBall_subset_ball hr
  obtain ⟨hu,hv⟩ := smooth_parts_on (K.smooth_and_linear_on ha isOpen_ball hf).1
  obtain ⟨u,hu',_,eu⟩ := weight_extension isOpen_ball hu (isCompact_closedBall _ _) hs
  obtain ⟨v,hv',_,ev⟩ := weight_extension isOpen_ball hv (isCompact_closedBall _ _) hs
  refine ⟨u,v,hu',hv',fun y hy => ?_⟩
  have h : y ∈ closedBall q r := mem_closedBall.mpr ((dist_comm _ _).trans_le hy)
  refine ⟨(eu y h).self_of_nhds,(ev y h).self_of_nhds,?_⟩
  rw [D.laplacian_eq_of_eventuallyEq (eu y h),D.laplacian_eq_of_eventuallyEq (ev y h)]
  exact harmonic_on K ha isOpen_ball hf (hs h)

omit [MeasurableSpace X] [BorelSpace X] in
theorem shell_lipschitz (ha : K.AtlasCompatible n) (hm : 0 < m)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hR : 0 < R) {B : ℝ} (hB : 0 < B)
    {f : X → ℂ} (hf : MDifferentiableOn Iₙ Iℂ f (ball q (R/2)))
    (hbound : ∀ y ∈ ball q (R/2), ‖f y‖ ≤ B) {y : X}
    (hx : dist q x ≤ R/3) (hy : dist x y ≤ R/20) :
    dist (f x) (f y) ≤ shellSlope m B * (dist x y/R) := by
  let _ := proper_of_complete hc hd
  obtain ⟨u,v,hu,hv,he⟩ := extend_parts K ha (show 9*R/20 < R/2 by linarith) hf
  have hz (z : X) (h : dist x z ≤ 2*(R/20)) : dist q z ≤ 9*R/20 := by
    linarith [dist_triangle q x z]
  have hz' (z : X) (h : dist x z ≤ 2*(R/20)) : z ∈ ball q (R/2) := by
    rw [mem_ball,dist_comm]
    linarith [hz z h]
  have h₁ := ChengYau.abs_sub_le_on D hm hc hd (K.ricci_nonneg hb) hu
    (fun z h => (he z (hz z h.le)).2.2.1) (by positivity : 0 < R/20) hB
    (fun z h => by
      rw [(he z (hz z h)).1]
      exact (Complex.abs_re_le_norm _).trans (hbound z (hz' z h)))
    (x := x) (by rw [dist_self]; positivity) hy
  have h₂ := ChengYau.abs_sub_le_on D hm hc hd (K.ricci_nonneg hb) hv
    (fun z h => (he z (hz z h.le)).2.2.2) (by positivity : 0 < R/20) hB
    (fun z h => by
      rw [(he z (hz z h)).2.1]
      exact (Complex.abs_im_le_norm _).trans (hbound z (hz' z h)))
    (x := x) (by rw [dist_self]; positivity) hy
  have h₃ := he x (by linarith)
  have h₄ := he y (hz _ (by linarith))
  rw [h₃.1,h₄.1] at h₁
  rw [h₃.2.1,h₄.2.1] at h₂
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  exact (add_le_add h₁ h₂).trans_eq (by unfold shellSlope; ring)

end CheegerColding.ConePotential
