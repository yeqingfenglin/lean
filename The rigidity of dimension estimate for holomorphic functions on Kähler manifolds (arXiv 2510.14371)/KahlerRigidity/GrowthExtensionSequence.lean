import KahlerRigidity.GrowthExtensionStep

/-!
# A compatible sequence of strictly plurisubharmonic potentials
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

variable [ProperSpace X]

theorem OuterPotentials.sequence (h : K.OuterPotentials p) :
    ∀ᶠ r : ℝ in atTop, ∀ f : X → ℝ, ContMDiff Iᵣ R ∞ f →
      (∀ x ∈ closedBall p (2*r), ∀ v, v ≠ 0 → 0 < K.planeTrace f x v) →
      ∃ F : ℕ → X → ℝ, F 0 = f ∧ ∀ j : ℕ,
        ContMDiff Iᵣ R ∞ (F j) ∧
        (∀ x ∈ closedBall p (2*(r*2^j)), ∀ v, v ≠ 0 → 0 < K.planeTrace (F j) x v) ∧
        (∀ x ∈ closedBall p (2*(r*2^j)), 2*r < dist p x → dist p x ≤ F j x) ∧
        EqOn (F (j+1)) (F j) (closedBall p (r*2^j)) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop a, eventually_gt_atTop (0:ℝ)] with r hra hr
  intro f hf hs
  let P := fun (j : ℕ) (w : X → ℝ) => ContMDiff Iᵣ R ∞ w ∧
    (∀ x ∈ closedBall p (2*(r*2^j)), ∀ v, v ≠ 0 → 0 < K.planeTrace w x v) ∧
    (∀ x ∈ closedBall p (2*(r*2^j)), 2*r < dist p x → dist p x ≤ w x)
  have hzero : P 0 f := by
    simp only [P,pow_zero,mul_one]
    refine ⟨hf,hs,fun x hx hx' => ?_⟩
    rw [mem_closedBall,dist_comm] at hx
    exact (hx'.not_ge hx).elim
  have step : ∀ (j : ℕ) (w : {w // P j w}), ∃ v : {v // P (j+1) v},
      EqOn v.val w.val (closedBall p (r*2^j)) := by
    rintro j ⟨w, hw,hps,hfar⟩
    have hr' : r ≤ r * 2^j := le_mul_of_one_le_right hr.le (one_le_pow₀ (by norm_num))
    obtain ⟨u,hu,ht⟩ := ha _ (hra.trans hr')
    obtain ⟨v,hv,he,hle,hvpos,hvfar⟩ :=
      K.extend_strict_step (hr.trans_le hr') hu ht hw hps
    refine ⟨⟨v,?_,?_,?_⟩, he⟩
    · exact hv
    · rwa [show 2 * (r * 2^(j+1)) = 4 * (r * 2^j) by ring]
    · rw [show 2 * (r * 2^(j+1)) = 4 * (r * 2^j) by ring]
      intro x hx hx'
      by_cases hmem : x ∈ ball p (2*(r*2^j))
      · exact (hfar x (ball_subset_closedBall hmem) hx').trans (hle x)
      exact hvfar x ⟨hx,hmem⟩
  choose G hG using step
  let F : ∀ j, {w // P j w} := Nat.rec ⟨f,hzero⟩ G
  refine ⟨fun j => (F j).val,rfl,fun j => ?_⟩
  exact ⟨(F j).2.1,(F j).2.2.1,(F j).2.2.2,hG j (F j)⟩

end KahlerRigidity.Liu.ParallelComplexStructure
