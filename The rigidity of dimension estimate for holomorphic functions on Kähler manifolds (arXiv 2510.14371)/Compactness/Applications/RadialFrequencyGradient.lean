import Applications.RadialFrequencyPotential
import KahlerRigidity.ChengYau

/-!
# A rough size bound on the outer ball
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

def sizeFactor (m : ℕ) (L α : ℝ) :=
  (2*(2*L)^α)^2 + (KahlerRigidity.ChengYau.C m * (2*(2*L)^α) / L)^2

theorem sizeFactor_pos (m : ℕ) (hL : 0 < L) (α : ℝ) : 0 < sizeFactor m L α := by
  unfold sizeFactor
  positivity

variable [ConnectedSpace X] {M α : ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem outer_bound (K : ParallelComplexStructure D) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hR : 0 < R) (hL : 0 < L) (hM : 0 ≤ M)
    (hf : ContMDiff Iᵣ I₀ ∞ f) (hh : ∀ x, D.laplacian f x = 0)
    (h : ∀ x ∈ ball p (2*L*R), |f x| ≤ 2*(2*L)^α*M) :
    (∀ x ∈ ball p (L*R), f x^2 ≤ sizeFactor m L α * M^2) ∧
    (∀ x ∈ ball p (L*R), energy D f x ≤ sizeFactor m L α * M^2 / R^2) := by
  have hLR := mul_pos hL hR
  have hsub := ball_subset_ball (x:=p) (by linarith : L*R ≤ 2*L*R)
  have hval (x : X) (hx : x ∈ ball p (L*R)) :
      f x^2 ≤ (2*(2*L)^α)^2*M^2 := by
    simpa only [sq_abs,mul_pow] using
      pow_le_pow_left₀ (abs_nonneg (f x)) (h x (hsub hx)) 2
  constructor
  · intro x hx
    exact (hval x hx).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  intro x hx
  rcases hM.eq_or_lt with he|hM'
  · have hzero : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      apply abs_nonpos_iff.mp
      simpa only [←he,mul_zero] using h y (hsub hy)
    have hg : D.gradient f x = 0 := by
      rw [LeviCivitaData.gradient,Poincare.mvfderiv_eq_of_eventuallyEq hzero,mvfderiv_const,map_zero]
    simp [energy,hg,←he]
  have hbound := KahlerRigidity.ChengYau.gradient_le_of_abs_le D hm hc (K.ricci_nonneg hb)
    (p:=p) (x:=x) hLR (show 0 < 2*(2*L)^α*M by positivity) hf.contMDiffOn
    (fun y _ => hh y) (fun y hy => h y (by rwa [mem_ball,dist_comm,hd,mul_assoc]))
    (by rw [←hd,dist_comm]; exact (mem_ball.mp hx).le)
  have hg := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound 2
  rw [Real.sq_sqrt (inner_nonneg _ _ _)] at hg
  apply hg.trans
  rw [show (KahlerRigidity.ChengYau.C m * (2*(2*L)^α*M)/(L*R))^2 =
    (KahlerRigidity.ChengYau.C m * (2*(2*L)^α)/L)^2*M^2/R^2 by ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))
    (sq_nonneg _)

end CheegerColding.RadialFrequency
