import CheegerColding.BlowDownBasic

/-!
# From approximations at fixed tolerance to pointed limits
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding.BlowDown

variable {X Z Y : Type*} [MetricSpace X] [MetricSpace Z] [MetricSpace Y]
    {p : X} {o q : Z} {y : Y}

/-- A sequence meets every bounded-radius, positive-error test eventually. -/
def Approximates (y : Y) (r : ℕ → Ioi (0 : ℝ)) (f : ℕ → Y → X) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, BallApprox y (f i) (r i) R ε

variable {r : ℕ → Ioi (0 : ℝ)} {f : ℕ → Y → X}

theorem Approximates.of_diagonal
    (h : ∀ i, BallApprox y (f i) (r i) (i+1 : ℝ) (1 / (i+1 : ℝ))) :
    Approximates y r f := by
  intro R _ ε hε
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop R),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with i hi hi'
  exact (h i).mono (hi.trans (lt_add_one _).le) hi'.le

/-- Changing the scaled copies by distance-preserving equivalences
allows the rescaled metric to be supplied by a Riemannian model. -/
def Approximates.pointed (h : Approximates y r f)
    {W : ℕ → Type*} [∀ i, MetricSpace (W i)]
    (e : ∀ i, X ≃ W i) (he : ∀ i a b, dist (e i a) (e i b) = dist a b / (r i).val) :
    PointedLimit y W (fun i => e i (f i y)) where
  sample i z := e i (f i z)
  base _ := rfl
  distortion R hR ε hε := by
    filter_upwards [h R hR ε hε] with i hi a ha b hb
    rw [he]
    exact hi.distortion a b (mem_closedBall.mp ha) (mem_closedBall.mp hb)
  dense R hR ε hε := by
    filter_upwards [h R hR ε hε] with i hi z hz
    obtain ⟨x,rfl⟩ := (e i).surjective z
    rw [mem_closedBall,he] at hz
    obtain ⟨a,ha,hx⟩ := hi.dense x hz
    refine ⟨a,mem_closedBall.mpr (ha.trans (add_le_add hz le_rfl)),?_⟩
    rw [he,dist_comm]
    exact hx

def Approximates.rescaled (h : Approximates y r f) :
    PointedLimit y (fun i => Rescaling X (r i)) (fun i => ⟨f i y⟩) :=
  h.pointed (fun _ => ⟨Rescaling.mk,Rescaling.val,fun _ => rfl,fun _ => rfl⟩)
    (fun _ _ _ => rfl)

theorem MovingLimit.approximates (h : MovingLimit p y) :
    ∃ (r : ℕ → Ioi (0 : ℝ)) (f : ℕ → Y → X),
      Tendsto (fun i => (r i).val) atTop atTop ∧ Approximates y r f := by
  have hi (i : ℕ) : ∃ (s : Ioi (0 : ℝ)) (g : Y → X), (i : ℝ) < s.val ∧
      BallApprox y g s.val (i+1 : ℝ) (1 / (i+1 : ℝ)) := by
    obtain ⟨_,_,H⟩ := h (i+1) (by positivity) (1 / (i+1)) (by positivity)
    obtain ⟨s,g,hs,hg,_,he⟩ := H i
    exact ⟨⟨s,hs⟩,g,hg,he⟩
  choose s g hs hg using hi
  exact ⟨s,g,tendsto_atTop_mono (fun i => (hs i).le) tendsto_natCast_atTop_atTop,
    Approximates.of_diagonal hg⟩

theorem AtInfinity.approximates (h : AtInfinity p o) :
    ∃ (r : ℕ → Ioi (0 : ℝ)) (f : ℕ → Z → X),
      Tendsto (fun i => (r i).val) atTop atTop ∧ (∀ i, f i o = p) ∧ Approximates o r f := by
  choose s g hs h' hp hg using fun i : ℕ => h (i+1) (by positivity)
    (1 / (i+1)) (by positivity) i
  exact ⟨fun i => ⟨s i,hs i⟩,g,tendsto_atTop_mono (fun i => (h' i).le)
    tendsto_natCast_atTop_atTop,hp,Approximates.of_diagonal hg⟩

theorem TangentAt.pointed (h : TangentAt q y) :
    Nonempty (CheegerColding.TangentAt q y) := by
  choose s g hs h' hp hg using fun i : ℕ => h (i+1) (by positivity)
    (1 / (i+1)) (by positivity) (1 / (i+1)) (by positivity)
  let ρ := fun i => (⟨s i,hs i⟩ : Ioi (0 : ℝ))
  have ha : Approximates y ρ g := Approximates.of_diagonal hg
  have ht : Tendsto s atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (hs i).le) (fun i => (h' i).le)
  have hb : (fun i => (⟨g i y⟩ : Rescaling Z (ρ i))) = (fun i => (⟨q⟩ : Rescaling Z (ρ i))) := by
    funext i
    rw [hp]
  exact ⟨ρ,ht,hb ▸ ha.rescaled⟩

end CheegerColding.BlowDown
