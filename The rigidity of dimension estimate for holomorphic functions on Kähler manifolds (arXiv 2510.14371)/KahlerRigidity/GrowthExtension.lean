import KahlerRigidity.GrowthExtensionSequence

/-!
# Global extension without a prescribed growth bound

An exhaustion by approximately quadratic strictly plurisubharmonic
potentials suffices. At every fixed point the sequence stabilizes on
a neighborhood, so no loss of smoothness occurs in the limit.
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

theorem stabilize_balls (hr : 0 < r) {F : ℕ → X → ℝ}
    (h : ∀ j : ℕ, EqOn (F (j+1)) (F j) (closedBall p (r*2^j))) :
    ∃ w : X → ℝ, ∀ j : ℕ, EqOn w (F j) (closedBall p (r*2^j)) := by
  have he : ∀ i j : ℕ, i ≤ j → EqOn (F j) (F i) (closedBall p (r*2^i)) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ j hj ih =>
      intro x hx
      exact (h j (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) hj) hr.le) hx)).trans (ih hx)
  choose N hN using fun x : X =>
    pow_unbounded_of_one_lt (dist x p/r) (show (1:ℝ) < 2 by norm_num)
  refine ⟨fun x => F (N x) x,fun j x hx => ?_⟩
  rcases le_total j (N x) with hl|hl
  · exact he _ _ hl hx
  exact (he _ _ hl (show x ∈ closedBall p (r*2^N x) by
    rw [mem_closedBall,mul_comm]; exact ((div_lt_iff₀ hr).mp (hN x)).le)).symm

variable [ProperSpace X]

theorem OuterPotentials.extend (h : K.OuterPotentials p) :
    ∀ᶠ r : ℝ in atTop, ∀ f : X → ℝ, ContMDiff Iᵣ R ∞ f →
      (∀ x ∈ closedBall p (2*r), ∀ v, v ≠ 0 → 0 < K.planeTrace f x v) →
      ∃ w : X → ℝ, EqOn w f (closedBall p r) ∧ ContMDiff Iᵣ R ∞ w ∧
        (∀ x v, v ≠ 0 → 0 < K.planeTrace w x v) ∧
        ∀ x, 2*r < dist p x → dist p x ≤ w x := by
  filter_upwards [h.sequence K, eventually_gt_atTop (0:ℝ)] with r hseq hr
  intro f hf hs
  obtain ⟨F,hF,hstep⟩ := hseq f hf hs
  obtain ⟨w,hw⟩ := stabilize_balls hr (fun j => (hstep j).2.2.2)
  have hlocal (x : X) : ∃ j, x ∈ closedBall p (2*(r*2^j)) ∧ w =ᶠ[𝓝 x] F j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (dist x p / r) (show (1:ℝ) < 2 by norm_num)
    have hx : x ∈ ball p (r*2^j) := by
      rw [mem_ball,mul_comm]; exact (div_lt_iff₀ hr).mp hj
    refine ⟨j,closedBall_subset_closedBall (by linarith [show 0 < r*2^j by positivity])
      (ball_subset_closedBall hx),?_⟩
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hw j (ball_subset_closedBall hy)
  refine ⟨w,by simpa [hF] using hw 0,fun x => ?_,fun x v hv => ?_,fun x hx => ?_⟩
  · obtain ⟨j,_,he⟩ := hlocal x
    exact ((hstep j).1 x).congr_of_eventuallyEq he
  · obtain ⟨j,hx,he⟩ := hlocal x
    rw [K.planeTrace_local he]
    exact (hstep j).2.1 x hx v hv
  · obtain ⟨j,hx',he⟩ := hlocal x
    rw [he.self_of_nhds]
    exact (hstep j).2.2.1 x hx' hx

end KahlerRigidity.Liu.ParallelComplexStructure
