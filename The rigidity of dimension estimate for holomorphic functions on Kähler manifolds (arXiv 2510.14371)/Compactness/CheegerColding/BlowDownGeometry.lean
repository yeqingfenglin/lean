import CheegerColding.BlowDownConverse
import CheegerColding.ScaledRicci
import CheegerColding.MetricCompactness

/-!
# Ricci models at arbitrarily large scales
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding.BlowDown

universe u
variable {m : ℕ} {X : Type u} [MetricSpace X] {p : X}
    {Z : Type*} [MetricSpace Z] {o : Z}

/-- Nonnegative Ricci curvature is preserved under each metric rescaling. -/
theorem scaled_models (M : RicciModel m 0 X) (r : ℕ → Ioi (0 : ℝ)) :
    ∃ (W : ℕ → Type u) (_ : ∀ i, MetricSpace (W i)) (_ : ∀ i, RicciModel m 0 (W i))
      (e : ∀ i, X ≃ W i), ∀ i a b, dist (e i a) (e i b) = dist a b / (r i).val := by
  choose W d N e he using fun i => M.exists_rescaling (r i)
  let _ : ∀ i, MetricSpace (W i) := d
  exact ⟨W,d,fun i => by simpa only [zero_mul] using N i,e,he⟩

/-- The center may move with the precision. The splitting and regularity
theorems for the resulting limit only use the recentered sequence. -/
theorem MovingLimit.ricci_limit (h : MovingLimit p o) (M : RicciModel m 0 X) :
    ∃ (W : ℕ → Type u) (_ : ∀ i, MetricSpace (W i)) (_ : ∀ i, RicciModel m 0 (W i))
      (c : ∀ i, W i), Nonempty (PointedLimit o W c) := by
  obtain ⟨r,f,_,hf⟩ := h.approximates
  obtain ⟨W,d,N,e,he⟩ := scaled_models M r
  let _ : ∀ i, MetricSpace (W i) := d
  exact ⟨W,d,N,_,⟨hf.pointed e he⟩⟩

/-- Any prescribed sequence of scales tending to infinity has a
subsequence converging to a proper geodesic model at infinity. -/
theorem subsequence_atInfinity (M : RicciModel m 0 X) (p : X)
    {r : ℕ → Ioi (0 : ℝ)} (hr : Tendsto (fun i => (r i).val) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (Z : Type) (_ : MetricSpace Z) (o : Z), StrictMono φ ∧
      ProperSpace Z ∧ HasSegments Z ∧ AtInfinity p o ∧
      ∃ f : ℕ → Z → X, (∀ i, f i o = p) ∧ Approximates o (r ∘ φ) f := by
  obtain ⟨W,d,N,e,he⟩ := scaled_models M r
  let _ : ∀ i, MetricSpace (W i) := d
  obtain ⟨φ,Z,dZ,o,hφ,hZ,hs,⟨L⟩⟩ :=
    ricci_compactness (fun i => e i p) N (K := 0) (fun _ => le_rfl)
  let _ : MetricSpace Z := dZ
  have h₁ := AtInfinity.of_pointed (r := r ∘ φ) (fun i => e (φ i))
    (fun i => he (φ i)) (hr.comp hφ.tendsto_atTop) L
  have h₂ := approximates_of_pointed (r := r ∘ φ) (fun i => e (φ i))
    (fun i => he (φ i)) (fun _ => p) L
  refine ⟨φ,Z,dZ,o,hφ,hZ,hs,h₁,_,?_,h₂⟩
  exact fun i => (congrArg (e (φ i)).symm (L.base i)).trans ((e (φ i)).symm_apply_apply p)

theorem exists_atInfinity (M : RicciModel m 0 X) (p : X) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : ProperSpace Z) (o : Z), AtInfinity p o := by
  let r : ℕ → Ioi (0 : ℝ) := fun i => ⟨i+1,show (0 : ℝ) < i+1 by positivity⟩
  have hr : Tendsto (fun i => (r i).val) atTop atTop :=
    tendsto_atTop_mono (fun i => (lt_add_one (i : ℝ)).le) tendsto_natCast_atTop_atTop
  obtain ⟨_,Z,dZ,o,_,hZ,_,h,_⟩ := subsequence_atInfinity M p hr
  exact ⟨Z,dZ,hZ,o,h⟩

end CheegerColding.BlowDown
