import KahlerRigidity.LiuAnnulus
import KahlerRigidity.LiuMaximum

/-! # The classical logarithmic formulation and sharp growth ratios -/

noncomputable section
namespace KahlerRigidity.Liu
open Real Set
open scoped Manifold

variable {X : Type*} [MetricSpace X] {p : X} {f : X → ℂ}
  {A : Subalgebra ℂ (X → ℂ)}

/-- Maximum modulus on a closed ball. -/
def maxModulus (p : X) (f : X → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun y => ‖f y‖) '' Metric.closedBall p r)

variable [ProperSpace X]

theorem maxModulus_spec_on (p : X) {r : ℝ}
    (hf : ContinuousOn f (Metric.closedBall p r)) (hr : 0 < r) :
    (∃ x, dist p x ≤ r ∧ maxModulus p f r = ‖f x‖) ∧
    ∀ x, dist p x ≤ r → ‖f x‖ ≤ maxModulus p f r := by
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall p r).exists_isMaxOn
    ⟨p,Metric.mem_closedBall_self hr.le⟩ hf.norm
  have hmax : IsGreatest ((fun y => ‖f y‖) '' Metric.closedBall p r) ‖f x‖ :=
    ⟨⟨x,hx,rfl⟩, by rintro _ ⟨z,hz,rfl⟩; exact hm hz⟩
  have he : maxModulus p f r = ‖f x‖ := hmax.csSup_eq
  refine ⟨⟨x, (dist_comm _ _).trans_le (Metric.mem_closedBall.mp hx), he⟩, ?_⟩
  intro z hz
  rw [he]
  exact hm (Metric.mem_closedBall.mpr ((dist_comm z p).trans_le hz))

theorem maxModulus_spec (p : X) (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    (∃ x, dist p x ≤ r ∧ maxModulus p f r = ‖f x‖) ∧
    ∀ x, dist p x ≤ r → ‖f x‖ ≤ maxModulus p f r :=
  maxModulus_spec_on p hf.continuousOn hr

/-- No unique continuation assumption is needed. A zero inner maximum
permits annular barriers with arbitrarily large positive slope. -/
theorem maxModulus_pos_on {r R : ℝ} (ht : IncreasingComparison p f R)
    (hc : ContinuousOn f (Metric.closedBall p R)) (hn : ∃ x, dist p x < R ∧ f x ≠ 0)
    (hr : 0 < r) (hrR : r ≤ R) : 0 < maxModulus p f r := by
  by_contra! h
  obtain ⟨x,hR,hx⟩ := hn
  have hp : 0 < ‖f x‖ := norm_pos_iff.mpr hx
  have hi := (maxModulus_spec_on p (hc.mono (Metric.closedBall_subset_closedBall hrR)) hr).2
  have hx' : r < dist p x := lt_of_not_ge (fun he => hp.not_ge ((hi x he).trans h))
  have hR₀ := (hr.trans hx').trans hR
  let M := maxModulus p f R
  have ho := (maxModulus_spec_on p hc hR₀).2
  have hM : 0 < M := hp.trans_le (ho x hR.le)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hp hM) ((div_lt_one hR₀).mpr hR)
  let a := M / R ^ (k : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hkpos : 0 < (k : ℝ) := by
    have hle : ‖f x‖ / M ≤ 1 := (div_le_one hM).mpr (ho x hR.le)
    have hn : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hk
      exact hle.not_gt hk
    positivity
  have hl := ht a k r ha hkpos hr (hx'.trans hR)
    (fun z hz => (hi z hz.le).trans (h.trans (by positivity)))
    (fun z hz => (ho z hz.le).trans_eq (div_mul_cancel₀ M (rpow_pos_of_pos hR₀ k).ne').symm)
    x hx'.le hR.le
  apply (not_lt_of_ge hl)
  unfold a
  rw [rpow_natCast, rpow_natCast, div_mul_eq_mul_div, mul_div_assoc, ← div_pow, mul_comm]
  exact (lt_div_iff₀ hM).mp hk

theorem maxModulus_pos (ht : ThreeCircle p A) (hf : f ∈ A) (hc : Continuous f)
    (hn : f ≠ 0) {r : ℝ} (hr : 0 < r) : 0 < maxModulus p f r := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  obtain ⟨R,hR⟩ := exists_gt (max r (dist p x))
  exact maxModulus_pos_on (increasing_of_threeCircle ht hf R) hc.continuousOn
    ⟨x,(max_lt_iff.mp hR).2,hx⟩
    hr (max_lt_iff.mp hR).1.le

/-- The usual three-circle inequality for the actual maximum modulus.
All three logarithms have positive arguments. -/
theorem log_maxModulus_on {r s R : ℝ} (ht : IncreasingComparison p f R)
    (hc : ContinuousOn f (Metric.closedBall p R)) (hp : 0 < maxModulus p f r)
    (hr : 0 < r) (hs : r ≤ s) (hS : s ≤ R) (hrR : r < R) :
    log (maxModulus p f s) ≤
      ((log R - log s) * log (maxModulus p f r) +
      (log s - log r) * log (maxModulus p f R)) / (log R - log r) := by
  obtain ⟨⟨z,hz,he⟩,hi⟩ :=
    maxModulus_spec_on p (hc.mono (Metric.closedBall_subset_closedBall hrR.le)) hr
  obtain ⟨⟨x,hx,he'⟩,hi'⟩ :=
    maxModulus_spec_on p (hc.mono (Metric.closedBall_subset_closedBall hS)) (hr.trans_le hs)
  have ho := (maxModulus_spec_on p hc (hr.trans hrR)).2
  have hle := he.trans_le (ho z (hz.trans hrR.le))
  rw [log_le_iff_le_exp (hp.trans_le (he.trans_le (hi' z (hz.trans hs)))), he']
  exact log_interpolation_on ht hr hs hS hrR hp hle hi ho x hx

theorem log_maxModulus (ht : ThreeCircle p A) (hf : f ∈ A) (hc : Continuous f)
    (hn : f ≠ 0) {r s R : ℝ} (hr : 0 < r) (hs : r ≤ s) (hS : s ≤ R) (hrR : r < R) :
    log (maxModulus p f s) ≤
      ((log R - log s) * log (maxModulus p f r) +
      (log s - log r) * log (maxModulus p f R)) / (log R - log r) :=
  log_maxModulus_on (increasing_of_threeCircle ht hf R) hc.continuousOn
    (maxModulus_pos ht hf hc hn hr) hr hs hS hrR

/-- The same maximum is attained on the sphere in the noncompact case. -/
theorem maxModulus_sphere {d : ℕ} [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [PreconnectedSpace X] [NoncompactSpace X]
    (p : X) (hf : f ∈ holomorphicAlgebra d) {r : ℝ} (hr : 0 < r) :
    ∃ x, dist p x = r ∧ maxModulus p f r = ‖f x‖ := by
  obtain ⟨x,hx,hmax⟩ := exists_sphere_max p hf hr
  obtain ⟨⟨z,hz,he⟩,hb⟩ := maxModulus_spec p (MDifferentiable.continuous hf) hr
  exact ⟨x,hx,le_antisymm (he.trans_le (hmax z hz)) (hb x hx.le)⟩

end KahlerRigidity.Liu
