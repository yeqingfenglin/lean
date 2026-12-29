import CheegerColding.LimitLine
import CheegerColding.Rescaling

/-! # Lines in metric tangents at interior points of minimizing segments -/

noncomputable section
set_option autoImplicit false
open Filter Metric Set
open scoped Topology
namespace CheegerColding

variable {Y T : Type*} [MetricSpace Y] [MetricSpace T] [ProperSpace T]
  {z : Y} {v : T}

/-- A line segment through z on any two-sided interval produces a line
through the vertex of every proper tangent, without a curvature hypothesis. -/
theorem TangentAt.line_of_segment (H : TangentAt z v)
    {σ : ℝ → Y} {R : ℝ} (hR : 0 < R) (hz : σ 0 = z)
    (hσ : ∀ s ∈ Ioo (-R) R, ∀ t ∈ Ioo (-R) R, dist (σ s) (σ t) = dist s t) :
    ∃ γ : ℝ → T, Isometry γ ∧ γ 0 = v := by
  let r (i : ℕ) := (H.scale i).val
  let u (i : ℕ) (s : ℝ) : Rescaling Y (H.scale i) := ⟨σ (s * r i)⟩
  have h (s : ℝ) : ∀ᶠ i in atTop, s * r i ∈ Ioo (-R) R := by
    have ht : Tendsto (fun i => s * r i) atTop (𝓝 0) := by simpa [r] using H.vanishes.const_mul s
    exact ht.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hR) hR)
  refine H.limit.isometry_of_configurations 0 u (fun i => by simp [u,hz]) ?_
  intro s t
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h s,h t] with i hs ht
  change dist s t = dist (σ (s*r i)) (σ (t*r i)) / r i
  have hr : 0 < r i := (H.scale i).property
  rw [hσ _ hs _ ht,Real.dist_eq,Real.dist_eq,← sub_mul,abs_mul,abs_of_pos hr,mul_div_cancel_right₀ _ hr.ne']

/-- The betweenness formulation does not require a supplied parametrization. -/
theorem TangentAt.line_of_between (H : TangentAt z v) (hs : HasSegments Y)
    {a b : Y} (ha : a ≠ z) (hb : b ≠ z) (hz : dist a z + dist z b = dist a b) :
    ∃ γ : ℝ → T, Isometry γ ∧ γ 0 = v := by
  obtain ⟨σ,h₀,hσ⟩ := two_legs hs z a b
  let R := min (dist z a) (dist z b)
  have hR : 0 < R := lt_min (dist_pos.mpr (Ne.symm ha)) (dist_pos.mpr (Ne.symm hb))
  have hsub : Ioo (-R) R ⊆ Icc (-dist z a) (dist z b) := fun t ht =>
    ⟨(neg_le_neg (min_le_left _ _)).trans ht.1.le, ht.2.le.trans (min_le_right _ _)⟩
  refine H.line_of_segment hR h₀ ?_
  intro s hs t ht
  have he := hσ s (hsub hs) t (hsub ht)
  rw [excess_eq_zero_iff.mpr hz] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

end CheegerColding
