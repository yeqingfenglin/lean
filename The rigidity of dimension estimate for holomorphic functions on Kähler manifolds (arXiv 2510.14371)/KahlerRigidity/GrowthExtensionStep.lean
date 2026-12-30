import KahlerRigidity.GrowthAnnulus

/-!
# One extension step on concentric balls
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter Metric PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.Richberg

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {f u : X → ℝ} {r : ℝ} {p : X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace Iᵣ

def OuterPotentials (p : X) : Prop :=
  ∀ᶠ r : ℝ in atTop, ∃ u : X → ℝ, ContMDiff Iᵣ R ∞ u ∧
    ∀ x ∈ closedBall p (4*r), |u x - dist p x ^ 2 / 2| ≤ r^2/8 ∧
      ∀ v, v ≠ 0 → 0 < K.planeTrace u x v

variable [ProperSpace X]

theorem extend_strict_step (hr : 0 < r)
    (hu : ContMDiff Iᵣ R ∞ u)
    (ht : ∀ x ∈ closedBall p (4*r), |u x - dist p x ^ 2 / 2| ≤ r^2/8 ∧
      ∀ v, v ≠ 0 → 0 < K.planeTrace u x v)
    (hf : ContMDiff Iᵣ R ∞ f)
    (hs : ∀ x ∈ closedBall p (2*r), ∀ v, v ≠ 0 → 0 < K.planeTrace f x v) :
    ∃ F : X → ℝ, ContMDiff Iᵣ R ∞ F ∧ EqOn F f (closedBall p r) ∧
      (∀ x, f x ≤ F x) ∧
      (∀ x ∈ closedBall p (4*r), ∀ v, v ≠ 0 → 0 < K.planeTrace F x v) ∧
      ∀ x ∈ closedBall p (4*r) \ ball p (2*r), dist p x ≤ F x := by
  let w := fun x => ramp (u x - r^2)
  have hw : ContMDiff Iᵣ R ∞ w := ramp_smooth.contMDiff.comp (hu.sub contMDiff_const)
  let S := closedBall p (4*r) \ ball p (2*r)
  have hc : IsCompact S := (isCompact_closedBall p _).diff isOpen_ball
  have hb : ∀ x ∈ S, r^2 < u x := by
    intro x hx
    have hdx : 2*r ≤ dist p x := by
      rw [dist_comm]; exact not_lt.mp hx.2
    nlinarith only [(abs_le.mp (ht x hx.1).1).1,sq_pos_of_pos hr,
      pow_le_pow_left₀ (by positivity) hdx 2]
  obtain ⟨C,hC,hbnd⟩ := K.boost_on_compact hc hf hw
    (fun x hx => ramp_pos (sub_pos.mpr (hb x hx)))
    (fun x hx v hv => K.ramp_preserves_strict hu ((ht x hx.1).2 v hv) (hb x hx)) (4*r)
  have hcw : ContMDiff Iᵣ R ∞ (fun y => C * w y) := contMDiff_const.mul hw
  refine ⟨fun y => f y + C * w y,hf.add hcw,?_,?_,?_,fun x hx => ?_⟩
  · intro x hx
    have hdx : dist p x ≤ r := by rw [dist_comm]; exact hx
    have hx₄ : x ∈ closedBall p (4*r) := closedBall_subset_closedBall (by linarith : r ≤ 4*r) hx
    have hu' : u x - r^2 ≤ 0 := by
      nlinarith only [(abs_le.mp (ht x hx₄).1).2,sq_nonneg r,
        pow_le_pow_left₀ dist_nonneg hdx 2]
    simp [w,ramp_of_nonpos hu']
  · exact fun x => le_add_of_nonneg_right (mul_nonneg hC.le (ramp_nonneg _))
  · intro x hx v hv
    by_cases hi : x ∈ ball p (2*r)
    · rw [K.planeTrace_add (Eventually.of_forall hf) (Eventually.of_forall hcw),planeTrace_scale]
      exact add_pos_of_pos_of_nonneg (hs x (ball_subset_closedBall hi) v hv)
        (mul_nonneg hC.le (K.ramp_preserves_nonneg hu ((ht x hx).2 v hv).le _))
    exact (hbnd x ⟨hx,hi⟩).2 v hv
  · exact le_trans (by rw [dist_comm]; exact hx.1) (hbnd x hx).1

end KahlerRigidity.Liu.ParallelComplexStructure
