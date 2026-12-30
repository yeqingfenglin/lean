import Applications.ConePotentialBasic
import Applications.ConePotentialDecay
import Applications.ConePotentialBounds

/-!
# Improving a radial potential on a concentric smaller ball

The Hermitian Hessian error and the positive part of the radial
gradient excess are subharmonic. Their mean bounds therefore control
the two errors pointwise at the smaller scale.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "E" => EuclideanSpace ℝ (Fin (m+1))


open GradientEstimate

private theorem tolerance (m : ℕ) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a^2 ≤ 1 ∧
      a^2 * 48^2 ≤ δ ∧
      pointFactor m C * (5*a^2) ≤ δ^2 ∧
      pointFactor m C * ((8*(C+1)^2+34)*a^2*48^4) ≤ δ^2 ∧
      volumeFactor m * a^2 ≤ δ ∧
      volumeFactor m * (((C+1)^2+1)*a*48^2) ≤ δ := by
  have hs {f : ℝ → ℝ} {b : ℝ} (h : Continuous f) (he : f 0 = 0) (hb : 0 < b) :
      ∀ᶠ a in 𝓝[>] (0:ℝ), f a ≤ b :=
    (h.continuousWithinAt.eventually (gt_mem_nhds (he.trans_lt hb))).mono fun _ h => h.le
  have h : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ a^2 ≤ 1 ∧
      a^2 * 48^2 ≤ δ ∧
      pointFactor m C * (5*a^2) ≤ δ^2 ∧
      pointFactor m C * ((8*(C+1)^2+34)*a^2*48^4) ≤ δ^2 ∧
      volumeFactor m * a^2 ≤ δ ∧
      volumeFactor m * (((C+1)^2+1)*a*48^2) ≤ δ := by
    refine (show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and ?_
    repeat' first
      | apply Eventually.and
      | exact hs (by fun_prop) (by simp) (by positivity)
  exact h.exists

variable (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
  (hb : K.NonnegativeBisectional)

def coneModel (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) : RicciModel m 0 X :=
  { g := g
    D := D
    complete := hc
    intrinsic := hd
    nonneg := le_rfl
    ricci := fun x v => by simpa using K.ricci_nonneg hb x v }

theorem sharp_of_radial (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (p : X) (R : ℝ), 0 < R →
      Radial (coneModel K hc hd hb) p (48*R) η → ∃ u, Sharp K p R δ u := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let C := gradBound m
  obtain ⟨a,ha,ha',hv',hL,hG,hH,hE⟩ := tolerance m C hδ
  have ha₂ : 0 < a^2 := by positivity
  refine ⟨a^2,ha₂,?_⟩
  intro p R hR h
  obtain ⟨u,hu,hΔ,hg,hv,hh,he⟩ := h
  have hRic := K.ricci_nonneg hb
  have hS : 0 < 48*R := by positivity
  have hsmall : ball p R ⊆ ball p (48*R) := ball_subset_ball (by linarith)
  have hsub : ball p (48*R) ⊆ ball p (2*(48*R)) := ball_subset_ball (by linarith)
  have hl (x : X) (hx : x ∈ ball p (48*R)) : D.laplacian u x = (m:ℝ)+1 := hΔ x (hsub hx)
  have hl' (x : X) (hx : x ∈ ball p (48*R)) :
      D.laplacian u =ᶠ[𝓝 x] fun _ => (m:ℝ)+1 := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hl y hy
  have hgrad (x : X) (hx : x ∈ ball p (48*R)) :
      g.tangentNorm x (D.gradient u x) ≤ C*(48*R) := hg x (hsub hx)
  have hv₀ (x : X) (hx : x ∈ ball p (48*R)) :
      |u x - dist p x ^ 2/2| ≤ a^2 * (48*R)^2 := hv x (ball_subset_closedBall hx)
  have hmE := energy_mean D hu hgrad (ε:=a^2) he
  refine ⟨u,hu,fun x hx => hl x (hsmall hx),?_,?_,?_,?_,?_⟩
  · intro x hx
    refine (hv₀ x (hsmall hx)).trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hv' (sq_nonneg _)
  · intro x hx v
    have hmL := regularizedError_mean K hu ha₂ (p:=p) (S:=48*R) hh
    have hp := point_of_mean D hc hd hRic hm hR hu hl hgrad
      (regularizedError_smooth K hu ha₂)
      (fun y hy => regularizedError_subharmonic K hb hu ha₂ (hl' y hy))
      (regularizedError_pos K ha₂ u) (by positivity : 0 ≤ 5*a^2) hmL hx
    exact planeTrace_lower K hu ha₂ (le_of_sq_le_sq (hp.trans hL) hδ.le) v
  · intro x hx
    have hpos : 0 < a^2 * (48*R)^2 := by positivity
    have hmG := positive_excess_mean D hu hS ha₂ ha' hv₀ hmE
    have hp := point_of_mean D hc hd hRic hm hR hu hl hgrad
      ((positivePart_smooth hpos).contMDiff.comp (excess_smooth D hu))
      (fun y hy => positive_excess_subharmonic D hRic hu (hl' y hy) hpos)
      (fun y => positivePart_pos hpos (excess D u y))
      (by positivity : 0 ≤ (8*(C+1)^2+34)*a^2*(48*R)^4) hmG hx
    have hbound : excess D u x ≤ δ * R^2 := by
      refine (le_positivePart (a^2*(48*R)^2) _).trans
        (le_of_sq_le_sq (hp.trans ?_) (by positivity))
      exact (show pointFactor m C * ((8*(C+1)^2+34)*a^2*(48*R)^4) =
          pointFactor m C * ((8*(C+1)^2+34)*a^2*48^4) * R^4 by ring).trans_le
        ((mul_le_mul_of_nonneg_right hG (by positivity : 0 ≤ R^4)).trans_eq (by ring))
    unfold excess energy at hbound
    linarith only [hbound]
  · exact (restrict_mean D hc hd hRic hR ha₂.le (hessianError_nonneg D u) hh).weaken hH
  · have h := energy_abs_mean D hu hS ha hmE
    refine (restrict_mean D hc hd hRic hR
      (by positivity : 0 ≤ ((C+1)^2 + 1)*a*(48*R)^2)
      (fun x => abs_nonneg _) h).weaken ?_
    exact (show volumeFactor m * (((C+1)^2 + 1)*a*(48*R)^2) =
        volumeFactor m * (((C+1)^2+1)*a*48^2)*R^2 by ring).trans_le
      (mul_le_mul_of_nonneg_right hE (sq_nonneg _))

end CheegerColding.ConePotential
