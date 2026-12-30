import Applications.ConeVectorGradient
import Applications.ConeProperOuter

/-!
# A shifted quadratic weight for the radial vector

The weight is nonpositive on the comparison ball. Its value on the
cutoff annulus is large enough to make the cutoff error exponentially
small independently of the scale.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "TX" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)


set_option quotPrecheck false
local notation "TM" => (∀ x : X, TangentSpace (𝓡 (m+1)) x)
local notation "IT" => ((𝓡 (m+1)).prod (𝓡 (m+1)))

namespace RadialField

open VectorWeight ConePole

variable {p x y : X} {R δ a ε : ℝ} {u θ χ : X → ℝ}


structure Adapted (K : ParallelComplexStructure D) (p : X) (R a : ℝ) (θ : X → ℝ) :
    Prop where
  smooth : ContMDiff Iᵣ IR ∞ θ
  strict : ∀ x v, v ≠ 0 → 0 < K.planeTrace θ x v
  levi : ∀ x ∈ ball p (R/3), ∀ v, (1/(R/3)^2)*g.inner x v v ≤ K.planeTrace θ x v
  low : ∀ x ∈ ball p (R/3), -a ≤ θ x
  core : ∀ x ∈ ball p (R/16), θ x ≤ 0
  shell : ∀ x ∈ ball p (R/3), (R/2)/4 ≤ dist p x → a/512 ≤ θ x

variable {K}

private theorem levi_scale (hu : Sharp K p R δ u) (hR : 0 < R)
    (hδ : δ ≤ 1/1024) (ha : 9 ≤ a) (hx : x ∈ ball p R) (v : TX x) :
    (1/(R/3)^2)*g.inner x v v ≤ K.planeTrace (fun y => -a/256 + a/R^2*u y) x v := by
  have hf : ContMDiffAt Iᵣ IR ∞ (fun y => a/R^2*u y) x :=
    contMDiffAt_const.mul (hu.smooth x)
  rw [planeTrace,D.hessian_const_add_at hf,D.hessian_const_add_at hf,
    D.hessian_const_mul,D.hessian_const_mul,← mul_add]
  have h₁ : 1/(R/3)^2 ≤ a/R^2 := by field_simp; linarith
  have hv : 0 ≤ g.inner x v v := UniformWeight.inner_nonneg g x v
  exact (mul_le_mul_of_nonneg_right h₁ hv).trans
    (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hv
      (by linarith only [hδ] : 1 ≤ 2 - δ)).trans (hu.levi x hx v))
      (div_nonneg (by linarith only [ha]) (sq_nonneg _)))

theorem adapted_eventually [ConnectedSpace X] [ProperSpace X] (hout : K.OuterPotentials p)
    (ha : 9 ≤ a) (hδ : δ ≤ 1/1024) :
    ∀ᶠ R : ℝ in atTop, ∀ u, Sharp K p R δ u → ∃ θ, Adapted K p R a θ := by
  have ht : Tendsto (fun R : ℝ => R/3) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (hout.extend K)] with R hR hext
  intro u hu
  let f := fun y => -a/256 + a/R^2*u y
  have hf : ContMDiff Iᵣ IR ∞ f := contMDiff_const.add (contMDiff_const.mul hu.smooth)
  have hsub : closedBall p (2*(R/3)) ⊆ ball p R := closedBall_subset_ball (by linarith)
  have hsub' : ball p (R/3) ⊆ ball p R := ball_subset_ball (by linarith)
  obtain ⟨θ,he,hθ,hpos,_⟩ := hext f hf (fun x hx v hv =>
    lt_of_lt_of_le (mul_pos (by positivity) (g.pos x v hv))
      (levi_scale hu hR hδ ha (hsub hx) v))
  have ha' : 0 < a := by linarith only [ha]
  have hn := mul_le_mul_of_nonneg_right hδ (sq_nonneg R)
  refine ⟨θ,hθ,hpos,?_,?_,?_,?_⟩
  · intro x hx v
    have h : θ =ᶠ[𝓝 x] f := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using he (ball_subset_closedBall hy)
    rw [K.planeTrace_local h]
    exact levi_scale hu hR hδ ha (hsub' hx) v
  · intro x hx
    rw [he (ball_subset_closedBall hx)]
    have hlow : -(R^2)/1024 ≤ u x := by
      linarith only [(abs_le.mp (hu.value x (hsub' hx))).1,hn,sq_nonneg (dist p x)]
    unfold f
    have hl := mul_le_mul_of_nonneg_left hlow (show 0 ≤ a/R^2 by positivity)
    have heq : a/R^2 * (-(R^2)/1024) = -a/1024 := by field_simp
    linarith only [hl,heq,ha']
  · intro x hx
    have hx' : x ∈ ball p (R/3) := ball_subset_ball (by linarith) hx
    rw [he (ball_subset_closedBall hx')]
    rw [mem_ball,dist_comm] at hx
    have hc : u x ≤ R^2/256 := by
      linarith only [(abs_le.mp (hu.value x (hsub' hx'))).2,hn,
        pow_le_pow_left₀ dist_nonneg hx.le 2,sq_nonneg R]
    unfold f
    have hl := mul_le_mul_of_nonneg_left hc (show 0 ≤ a/R^2 by positivity)
    have heq : a/R^2 * (R^2/256) = a/256 := by field_simp
    linarith only [hl,heq]
  · intro x hx hd
    rw [he (ball_subset_closedBall hx)]
    have hc : 3*R^2/512 ≤ u x := by
      linarith only [(abs_le.mp (hu.value x (hsub' hx))).1,hn,
        pow_le_pow_left₀ (by positivity) hd 2,sq_nonneg R]
    unfold f
    have hl := mul_le_mul_of_nonneg_left hc (show 0 ≤ a/R^2 by positivity)
    have heq : a/R^2 * (3*R^2/512) = 3*a/512 := by field_simp
    linarith only [hl,heq]


end RadialField
end CheegerColding.ConePotential
