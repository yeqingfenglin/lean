import CheegerColding.PreimageBound
import CheegerColding.SlopeEstimate

/-!
# Volume cost of a finite ball covering under a harmonic coordinate map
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
  {D : LeviCivitaData g} {j : ℕ} {o : X} {u : Fin j → X → ℝ} {L η R C : ℝ}
  {χ : X → ℝ} {v : Fin j → ℝ}
  {I : Finset ℕ} {r : ℕ → ℝ} {z : ℕ → X}

def ballUnion {Y : Type*} [MetricSpace Y] (I : Finset ℕ) (z : ℕ → Y) (r : ℕ → ℝ) : Set Y :=
  ⋃ i ∈ I, ball (z i) (r i)

theorem isOpen_ballUnion {Y : Type*} [MetricSpace Y] (I : Finset ℕ) (z : ℕ → Y) (r : ℕ → ℝ) :
    IsOpen (ballUnion I z r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem target_ballUnion_bound (I : Finset ℕ) (b : ℕ → Fin j → ℝ)
    (hr : ∀ i ∈ I, 0 < r i) (hL : 0 < L) :
    volume.real (ballUnion I b (fun i => L*r i)) ≤
      L^j * targetBall j 1 * ∑ i ∈ I, (r i)^j := by
  apply (measureReal_biUnion_finset_le I _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hp := mul_pos hL (hr i hi)
  rw [measureReal_def,Measure.addHaar_ball_of_pos _ _ hp,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rw [Module.finrank_pi, Fintype.card_fin,mul_pow,targetBall,measureReal_def]
  exact le_of_eq (by ring)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem valueVector_lip (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i))
    (hl : ∀ i, ∀ y ∈ ball o 5, g.tangentNorm y (D.gradient (u i) y) ≤ L)
    (hL : 0 ≤ L) {x y : X} (hx : x ∈ ball o (1/4)) (hy : y ∈ ball x 1) :
    dist (valueVector u x) (valueVector u y) ≤ L * dist x y := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ L * dist x y)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact lipschitz_of_gradient hc hd (hu i) (hl i) hL hx hy

theorem HarmonicCoordinates.small_image (h : HarmonicCoordinates D o L η u)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hL : 0 < L)
    (hr : ∀ i ∈ I, 0 < r i ∧ r i ≤ 1) (z : ℕ → X) :
    ∃ F Ω : Set (Fin j → ℝ), IsClosed F ∧ IsOpen Ω ∧ F ⊆ Ω ∧ volume Ω ≠ ⊤ ∧
      volume.real Ω ≤ (2*L)^j * targetBall j 1 * (∑ i ∈ I, (r i)^j) ∧
      MapsTo (valueVector u) (ball o (1/4) ∩ ballUnion I z r) F := by
  let b (i) := valueVector u (z i)
  let F := ⋃ i ∈ I, closedBall (b i) (L*r i)
  let Ω := ballUnion I b (fun i => 2*L*r i)
  refine ⟨F,Ω,isClosed_biUnion_finset (fun _ _ => isClosed_closedBall),
    isOpen_ballUnion _ _ _,?_,?_,target_ballUnion_bound I b
      (fun i hi => (hr i hi).1) (by positivity),?_⟩
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,hi,closedBall_subset_ball
      (by linarith only [mul_pos hL (hr i hi).1]) hx⟩
  · exact measure_biUnion_ne_top I.finite_toSet (fun _ _ => measure_ball_lt_top.ne)
  · rintro x ⟨hx,hy⟩
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
    have hh : z i ∈ ball x 1 := by
      rw [mem_ball,dist_comm]
      exact (mem_ball.mp hy).trans_le (hr i hi).2
    exact mem_iUnion₂.mpr ⟨i,hi,mem_closedBall.mpr
      ((valueVector_lip hc hd h.smooth h.lip hL.le hx hh).trans
        (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le hL.le))⟩

end CheegerColding