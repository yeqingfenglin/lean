import Applications.MixedLimitApproximation
import KahlerRigidity.CheegerColding.WeakVolume

/-!
# Uniform convergence on every moving source ball

An arbitrary compact limit of sampled functions has the same limit
along the inverse coordinates on the source. A finite bound on the
sampled values gives a uniform Lipschitz constant at each fixed scale,
even for linear combinations that no longer have unit normalization.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open PoincareMT Filter MeasureTheory Metric MvPolynomial
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.CheegerColding.BlowDown

variable {k d : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

local notation "E" => EuclideanSpace ℝ (Fin k)

variable (B : BlowDown X (0 : EuclideanSpace ℝ (Fin k))) {φ : ℕ → ℕ} {f : ℕ → X → ℂ}
    {F : EuclideanSpace ℝ (Fin k) → ℂ}

/-- Both ways of comparing functions, with respect to one isometric chart. -/
structure ChartConvergence {Y : Type*} [MetricSpace Y] (e : Y ≃ᵢ E) (φ : ℕ → ℕ)
    (f : ℕ → X → ℂ) (F : Y → ℂ) : Prop where
  compact : ∀ S : Set Y, IsCompact S →
    TendstoUniformlyOn (fun i z => f i (B.sample (φ i) (e z))) F atTop S
  moving : ∀ z : Y, ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∀ y ∈ B.sourceBall (φ i) (e z) r,
      dist (f i y) (F (e.symm (B.coordinates (φ i) y))) < ε

open private KahlerRigidity.CheegerColding.MixedLimit.gradient_from_net from Applications.MixedLimitApproximation

theorem chart_convergence [ProperSpace X]
    {A : Subalgebra ℂ (X → ℂ)} {p : X}
    (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A) (hφ : StrictMono φ)
    (hf : ∀ i, f i ∈ growthSpace A p d) (hc : ∀ i, Continuous (f i))
    (hF : Continuous F)
    (ha : TendstoLocallyUniformly (fun i z => f i (B.sample (φ i) z)) F atTop) :
    B.ChartConvergence (IsometryEquiv.refl E) φ f F := by
  refine ⟨tendstoLocallyUniformly_iff_forall_isCompact.mp ha,?_⟩
  intro x r hr ε hε
  change ∀ᶠ i in atTop, ∀ y ∈ B.sourceBall (φ i) x r,
    dist (f i y) (F (B.coordinates (φ i) y)) < ε
  let R := 2 + ‖x‖ + r
  have hR : 1 ≤ R := by unfold R; linarith [norm_nonneg x]
  have hR' := zero_lt_one.trans_le hR
  let K := closedBall (0 : E) (R+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨z₀,_,hz₀⟩ := hK.exists_isMaxOn (nonempty_closedBall.mpr (by positivity))
    hF.norm.continuousOn
  let N := ‖F z₀‖ + 1
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨δ,C,hδ,hδ',hC,hg'⟩ :=
    KahlerRigidity.CheegerColding.MixedLimit.gradient_from_net hg ht p d hN
  let t := min δ ((ε/2)/C)
  have ht₀ : 0 < t := by unfold t; positivity
  have ht₁ : t ≤ δ := min_le_left _ _
  have ht₂ : C*t ≤ ε/2 := (le_div_iff₀' hC).mp (min_le_right _ _)
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp ha K hK
  filter_upwards [hφ.tendsto_atTop.eventually (B.bounds x),
    hφ.tendsto_atTop.eventually (B.coordinates_close R hR' t ht₀),
    Metric.tendstoUniformlyOn_iff.mp hu (min 1 (ε/2)) (by positivity)] with i hx hi he
  let s := B.scale (φ i) * R
  have hscale := B.pos (φ i)
  have hs : 0 < s := mul_pos hscale hR'
  have near (w : X) (hw : dist (B.center (φ i)) w ≤ s) :
      B.coordinates (φ i) w ∈ K ∧ dist w (B.sample (φ i) (B.coordinates (φ i) w)) / s ≤ t := by
    obtain ⟨h₁,h₂⟩ := hi w hw
    refine ⟨by simpa [K,mem_closedBall] using h₁,(div_le_iff₀' hs).mpr ?_⟩
    exact h₂.le.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hscale.le hR) ht₀.le)
  have net (w : X) (hw : dist (B.center (φ i)) w ≤ s) :
      ∃ z, dist w z / s ≤ δ ∧ ‖f i z‖ ≤ N := by
    obtain ⟨h₁,h₂⟩ := near w hw
    refine ⟨_,h₂.trans ht₁,?_⟩
    have h := (he _ h₁).le.trans (min_le_left _ _)
    rw [dist_comm] at h
    exact (norm_le_norm_add_const_of_dist_le h).trans (add_le_add (hz₀ h₁) le_rfl)
  intro y hy
  have hy' : dist y (B.sample (φ i) x) < B.scale (φ i) * r := hy
  rw [dist_comm] at hy'
  have hy₀ : dist (B.center (φ i)) y ≤ s := by
    unfold s R
    rw [mul_add]
    exact (dist_triangle _ _ _).trans (add_le_add hx hy'.le)
  obtain ⟨h₁,h₂⟩ := near y hy₀
  have hy₁ : dist y (B.center (φ i)) / s ≤ 3 := by
    rw [dist_comm]
    exact ((div_le_one hs).mpr hy₀).trans (by norm_num)
  have hd := hg' _ s hs (f i) (hf i) (hc i) net _ _ hy₁ (h₂.trans (ht₁.trans hδ'))
  have h := (he _ h₁).trans_le (min_le_right _ _)
  rw [dist_comm] at h
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt
    (hd.trans ((mul_le_mul_of_nonneg_left h₂ hC.le).trans ht₂)) h).trans_eq (add_halves _))

theorem ChartConvergence.reindex {Y : Type*} [MetricSpace Y]
    (h : B.ChartConvergence (IsometryEquiv.refl E) φ f F)
    (e : Y ≃ᵢ E) {G : Y → ℂ} (he : ∀ w, G w = F (e w)) :
    B.ChartConvergence e φ f G := by
  constructor
  · intro S hS
    have hu := h.compact (e '' S) (hS.image e.continuous)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with i hi
    intro z hz
    rw [he]
    exact hi (e z) (Set.mem_image_of_mem _ hz)
  intro z r hr ε hε
  filter_upwards [h.moving (e z) r hr ε hε] with i hi
  intro y hy
  rw [he,e.apply_symm_apply]
  exact hi y hy

end KahlerRigidity.CheegerColding.BlowDown
