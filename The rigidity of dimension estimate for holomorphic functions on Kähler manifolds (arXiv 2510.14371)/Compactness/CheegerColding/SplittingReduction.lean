import CheegerColding.VanishingExcess
import CheegerColding.LimitTranslations

/-!
# Reduction of splitting to a finite-scale distance estimate

The last input is a translation estimate on smooth sources at finite
radii and tolerances. The theorem uniform_translations in Splitting
supplies this estimate.
-/

noncomputable section
set_option autoImplicit false
open Filter Metric Set
open scoped Topology
namespace CheegerColding

theorem height_lipschitz {X : Type*} [MetricSpace X] (a : X) (s : ℝ) :
    LipschitzWith 1 (fun x => s - dist x a) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_left]
  exact (abs_dist_sub_le y x a).trans (dist_comm y x).le

/-- Changing the origin of the real coordinate has no effect. -/
theorem HasApproxTranslations.shift {X : Type*} [MetricSpace X] {o : X}
    {b : X → ℝ} {R ε : ℝ} (h : HasApproxTranslations b o R ε) (c : ℝ) :
    HasApproxTranslations (fun x => c + b x) o R ε := by
  intro x hx t ht
  obtain ⟨u,hu,hd⟩ := h x hx t ht
  refine ⟨u,?_,?_⟩
  · simp only [add_assoc, add_sub_add_left_eq_sub]; exact hu
  · intro y hy
    simpa only [add_sub_add_left_eq_sub] using hd y hy

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
  {m : ℕ} {k : ℕ → ℝ}

/-- Conditional product decomposition, with the specified Busemann coordinate
and an identification of the zero level. No rate of convergence, choice
of approximating endpoints or volume lower bound is assumed. -/
theorem PointedLimit.splitting_of_distance_estimate (L : PointedLimit o X p)
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    {γ : ℝ → Y} (hγ : Isometry γ)
    (h : ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧
      ∀ i, k i ≤ δ → ∀ a b : X i, T ≤ dist a (p i) → T ≤ dist b (p i) →
        excess a b (p i) < δ →
          HasApproxTranslations (fun z => dist (p i) a - dist z a) (p i) R ε) :
    ∃ e : Y ≃ᵢ WithLp 2 (ℝ × ZeroLevel (busemann γ)),
      (∀ y, (e y).fst = busemann γ y) ∧
      ∀ z : ZeroLevel (busemann γ), e z.val = WithLp.toLp 2 (0,z) := by
  obtain ⟨t,a,b,_,ha,hb,he,h₁,_⟩ := L.ricci_line_poles hm M hk hγ
  refine L.pointed_splitting_of_eventually (B := fun i z => t i - dist z (a i))
    ?_ (fun i => height_lipschitz _ _) h₁
  intro R hR ε hε
  obtain ⟨δ,T,hδ,_,H⟩ := h R ε hR hε
  filter_upwards [hk.eventually (gt_mem_nhds hδ),ha.eventually (eventually_ge_atTop T),
    hb.eventually (eventually_ge_atTop T),he R δ hR hδ] with i hi hai hbi hei
  have ht := H i hi.le _ _ hai hbi (hei _ (mem_closedBall_self hR.le))
  simpa only [← add_sub_assoc, sub_add_cancel] using ht.shift (t i - dist (p i) (a i))

end CheegerColding
