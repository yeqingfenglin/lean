import CheegerColding.LimitLine
import CheegerColding.MetricCompactness

/-!
# Almost splitting from splitting of limits

This file isolates the compactness argument. The limit splitting
hypothesis in the last theorem is still open. The witness for a product
ball has a marked center and controls the whole closed ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Metric Filter Set
open scoped Topology
namespace CheegerColding

universe u

/-- A pointed comparison with a ball of the same radius in a proper
Euclidean product. The real coordinate of the center is unrestricted. -/
def HasProductBall {X : Type*} [MetricSpace X] (p : X) (R ε : ℝ) : Prop :=
  ∃ (Z : Type) (_ : MetricSpace Z) (q : WithLp 2 (ℝ × Z)) (C : X → WithLp 2 (ℝ × Z) → Prop),
    ProperSpace (WithLp 2 (ℝ × Z)) ∧ BallCorrespondence p q R ε C

/-- Transport a ball correspondence across a global splitting. -/
theorem BallCorrespondence.product {X : Type*} [MetricSpace X] {p : X}
    {Y : Type} [MetricSpace Y] [ProperSpace Y] {o : Y} {R ε : ℝ} {C : X → Y → Prop}
    (H : BallCorrespondence p o R ε C)
    {Z : Type} [d : MetricSpace Z] (e : Y ≃ᵢ WithLp 2 (ℝ × Z)) :
    HasProductBall p R ε := by
  refine ⟨Z,d,e o,(fun x y => C x (e.symm y)),?_,?_⟩
  · constructor
    intro x r
    have h := (isCompact_closedBall (e.symm x) r).image e.continuous
    rwa [e.image_closedBall,e.apply_symm_apply] at h
  constructor
  · simpa using H.center
  · intro x hx
    obtain ⟨y,hy,h⟩ := H.left x hx
    exact ⟨e y,mem_closedBall.mpr (by rw [e.dist_eq]; exact mem_closedBall.mp hy),by simpa using h⟩
  · intro y hy
    exact H.right _ (mem_closedBall.mpr (by
      simpa only [e.symm.dist_eq,e.symm_apply_apply] using
        (show dist (e.symm y) (e.symm (e o)) ≤ R by rw [e.symm.dist_eq]; exact mem_closedBall.mp hy)))
  · intro x x' y y' h h'
    simpa only [e.symm.dist_eq] using H.distortion h h'

/-- A counterexample sequence would limit to a proper geodesic Ricci
limit with a marked line and no splitting. The curvature and excess
thresholds must work uniformly across all source manifolds. -/
theorem almost_splitting_of_limit_splitting {m : ℕ}
    (hsplit : ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
      {k : ℕ → ℝ}, (∀ i, RicciModel m (k i) (X i)) → Tendsto k atTop (𝓝 0) →
      ∀ {Y : Type} [MetricSpace Y] [ProperSpace Y] {o : Y},
      PointedLimit o X p → ∀ γ : ℝ → Y, Isometry γ → γ 0 = o →
        ∃ (Z : Type) (_ : MetricSpace Z), Nonempty (Y ≃ᵢ WithLp 2 (ℝ × Z)))
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧
      ∀ {Y : Type u} [MetricSpace Y] {k : ℝ}, RicciModel m k Y → k ≤ δ →
      ∀ p a b : Y, T ≤ dist a p → T ≤ dist b p → excess a b p < δ →
      HasProductBall p R ε := by
  classical
  by_contra! hbad
  let r (i : ℕ) := (i:ℝ)+1
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  choose X d k M hk p a b ha hb he hfail using
    fun i => hbad (1/r i) (r i) (one_div_pos.mpr (hr i)) (hr i)
  let _ : ∀ i, MetricSpace (X i) := d
  have hsmall : Tendsto (fun i => 1/r i) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlarge : Tendsto r atTop atTop := tendsto_atTop.2 fun c =>
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)).mono
      fun i hi => hi.trans (le_add_of_nonneg_right zero_le_one)
  have hK (i : ℕ) : k i ≤ 1 := (hk i).trans ((div_le_one (hr i)).mpr (by simp [r]))
  obtain ⟨φ,Y,dY,o,hφ,hY,hs,⟨L⟩⟩ := ricci_compactness p M hK
  let _ : ProperSpace Y := hY
  have hlim := hφ.tendsto_atTop
  obtain ⟨γ,hγ,h₀⟩ := L.line_of_distant_poles (a := fun j => a (φ j)) (b := fun j => b (φ j))
    (fun j => (M (φ j)).hasSegments)
    ((tendsto_atTop_mono ha hlarge).comp hlim)
    ((tendsto_atTop_mono hb hlarge).comp hlim)
    ((squeeze_zero (fun i => excess_nonneg (a i) (b i) (p i)) (fun i => (he i).le) hsmall).comp hlim)
  have hk₀ : Tendsto k atTop (𝓝 0) := squeeze_zero (fun i => (M i).nonneg) hk hsmall
  obtain ⟨Z,dZ,⟨e⟩⟩ := hsplit (fun j => M (φ j)) (hk₀.comp hlim) L γ hγ h₀
  obtain ⟨i,_,hi⟩ := (L.ballCorrespondence hs hR hε).exists
  exact hfail (φ i) (hi.product e)

end CheegerColding
