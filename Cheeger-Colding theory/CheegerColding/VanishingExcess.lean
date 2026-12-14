import CheegerColding.RicciLimit
import CheegerColding.LinePoles

/-! # Distant endpoints and uniform excess decay on bounded sets -/

noncomputable section
set_option autoImplicit false
open PoincareMT Filter Set Metric
open scoped Topology Manifold ContDiff
namespace CheegerColding

variable {m : ℕ} {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
  {k : ℕ → ℝ} {a b c p : ∀ i, X i}

/-- One almost minimizing point suffices, provided its distance from
the observation center stays bounded. The sources can collapse. -/
theorem uniform_excess_decay (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i))
    (hk : Tendsto k atTop (𝓝 0))
    (ha : Tendsto (fun i => dist (a i) (p i)) atTop atTop)
    (hb : Tendsto (fun i => dist (b i) (p i)) atTop atTop)
    (hpc : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, dist (p i) (c i) ≤ C)
    (he : Tendsto (fun i => excess (a i) (b i) (c i)) atTop (𝓝 0))
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ closedBall (p i) R, excess (a i) (b i) x < ε := by
  obtain ⟨C,hC,hd⟩ := hpc
  obtain ⟨δ,T,hδ,_,H⟩ := small_excess m hm (R+C) ε (by positivity) hε
  filter_upwards [hd,hk.eventually (gt_mem_nhds hδ),he.eventually (gt_mem_nhds hδ),
    ha.eventually (eventually_ge_atTop (T+C)),hb.eventually (eventually_ge_atTop (T+C))]
    with i hi hki hei hai hbi x hx
  let _ := (M i).connected
  let _ := (M i).charts
  let _ := (M i).smooth
  have hle (z : X i) (hz : T+C ≤ dist z (p i)) : T ≤ dist z (c i) := by
    linarith only [hz,hi,dist_triangle z (c i) (p i),dist_comm (p i) (c i)]
  exact H (M i).D (M i).complete (M i).intrinsic (M i).nonneg hki.le (M i).ricci
    (hle _ hai) (hle _ hbi) hei x (mem_closedBall.mpr ((dist_triangle _ (p i) _).trans
      (add_le_add (mem_closedBall.mp hx) hi)))

/-- The metric content of lifting an entire line to a sequence of
spaces. The same pair works on all fixed balls. -/
theorem PointedLimit.ricci_line_poles {Y : Type*} [MetricSpace Y] {o : Y}
    (L : PointedLimit o X p) (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i))
    (hk : Tendsto k atTop (𝓝 0)) {γ : ℝ → Y} (hγ : Isometry γ) :
    ∃ (t : ℕ → ℝ) (a b : (i : ℕ) → X i),
      Tendsto t atTop atTop ∧
      Tendsto (fun i => dist (a i) (p i)) atTop atTop ∧
      Tendsto (fun i => dist (b i) (p i)) atTop atTop ∧
      (∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ i in atTop,
        ∀ x ∈ closedBall (p i) R, excess (a i) (b i) x < ε) ∧
      (∀ x, Tendsto (fun i => t i - dist (L.sample i x) (a i)) atTop (𝓝 (busemann γ x))) ∧
      (∀ x, Tendsto (fun i => t i - dist (L.sample i x) (b i)) atTop
        (𝓝 (busemann (reverseLine γ) x))) := by
  obtain ⟨t,a,b,ht,ha,hb,he,h₁,h₂⟩ := L.line_poles hγ
  refine ⟨t,a,b,ht,ha,hb,fun R ε hR hε =>
    uniform_excess_decay hm M hk ha hb ?_ he hR hε,h₁,h₂⟩
  refine ⟨dist o (γ 0)+1,by positivity,?_⟩
  filter_upwards [(L.dist_tendsto o (γ 0)).eventually (gt_mem_nhds (lt_add_one _))] with i hi
  rw [← L.base i]
  exact hi.le

end CheegerColding
