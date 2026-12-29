import CheegerColding.CalibratedTriangle
import CheegerColding.TwoDirections
import CheegerColding.AlmostSplittingReduction
import CheegerColding.ProductGH

/-!
# Splitting and almost splitting

For real dimension m+1 at least two, the hypotheses on smooth sources
are completeness, the signed Ricci lower bound, distant endpoints and
small excess at the center. Both results allow collapse. In the limit
the prescribed line selects the Busemann coordinate and its zero level.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

universe u
open Metric

/-- Signed translations on a bounded ball. Each image works for all
test points at once. -/
theorem uniform_translations (m : ℕ) (hm : 0 < m) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧
      ∀ {X : Type*} [MetricSpace X] {k : ℝ}, RicciModel m k X → k ≤ δ →
      ∀ a b o : X, T ≤ dist a o → T ≤ dist b o → excess a b o < δ →
        HasApproxTranslations (fun z => dist o a - dist z a) o R ε := by
  let η := ε / (4*(R+1))
  have hη : 0 < η := by unfold η; positivity
  have hη₀ : η * (4*(R+1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hη₁ : η ≤ ε := by nlinarith
  have hη₂ : 2*R*η ≤ ε/2 := by linarith
  obtain ⟨δ₁,T₁,hd₁,_,H₁⟩ := uniform_calibrated_triangle m hm (2*R) (ε/2)
    (by positivity) (by positivity)
  obtain ⟨δ₂,T₂,hd₂,_,H₂⟩ := small_excess m hm (2*R) η (by positivity) hη
  refine ⟨min δ₁ δ₂,max (2*R) (max T₁ T₂),lt_min hd₁ hd₂,
    lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro X _ k M hk a b o ha hb he
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  obtain ⟨ha₀,ha'⟩ := max_le_iff.mp ha
  obtain ⟨hb₀,hb'⟩ := max_le_iff.mp hb
  obtain ⟨ha₁,ha₂⟩ := max_le_iff.mp ha'
  obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp hb'
  obtain ⟨hk₁,hk₂⟩ := le_min_iff.mp hk
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  refine translations_of_calibrated_triangles M.hasSegments hR hε hη₁ hη₂ ha₀ hb₀
    (H₂ M.D M.complete M.intrinsic M.nonneg hk₂ M.ricci ha₂ hb₂ he₂) ?_
  intro p hp
  rcases hp with rfl | hp
  · exact H₁ M hk₁ p b o ha₁ hb₁ he₁
  · rw [Set.mem_singleton_iff.mp hp]
    exact H₁ M hk₁ b a o hb₁ ha₁ ((excess_swap b a o).trans_lt he₁)

/-- Cheeger–Colding splitting for a proper pointed limit of complete
smooth manifolds with asymptotically nonnegative Ricci curvature. The
line need not meet the chosen origin of the pointed convergence. -/
theorem PointedLimit.splitting {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}
    {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i} {m : ℕ} {k : ℕ → ℝ}
    (L : PointedLimit o X p) (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i))
    (hk : Tendsto k atTop (𝓝 0)) {γ : ℝ → Y} (hγ : Isometry γ) :
    ∃ e : Y ≃ᵢ WithLp 2 (ℝ × ZeroLevel (busemann γ)),
      (∀ y, (e y).fst = busemann γ y) ∧
      ∀ z : ZeroLevel (busemann γ), e z.val = WithLp.toLp 2 (0,z) := by
  apply L.splitting_of_distance_estimate hm M hk hγ
  intro R ε hR hε
  obtain ⟨δ,T,hd,ht,H⟩ := uniform_translations m hm R ε hR hε
  exact ⟨δ,T,hd,ht,fun i hi a b => H (M i) hi a b (p i)⟩

/-- The pointed almost splitting theorem with a factor in the lowest
universe and a marked closed-ball correspondence of distortion ≤ ε. -/
theorem almost_splitting {m : ℕ} (hm : 0 < m) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧
      ∀ {Y : Type u} [MetricSpace Y] {k : ℝ}, RicciModel m k Y → k ≤ δ →
      ∀ p a b : Y, T ≤ dist a p → T ≤ dist b p → excess a b p < δ →
      HasProductBall p R ε := by
  apply almost_splitting_of_limit_splitting (m := m) _ hR hε
  intro X _ p k M hk Y _ _ o L γ hγ _
  obtain ⟨e,_⟩ := L.splitting hm M hk hγ
  exact ⟨ZeroLevel (busemann γ),inferInstance,⟨e⟩⟩

end CheegerColding
