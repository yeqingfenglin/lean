import KahlerRigidity.LimitDegree

/-! # Finite normalized families on rescaled balls -/

noncomputable section
namespace KahlerRigidity

open MvPolynomial

variable {X σ : Type*} [MetricSpace X] {A : Subalgebra ℂ (X → ℂ)}
  {p : X} {d k : ℕ} {r : ℝ}

/-- The norm on a single positive-radius ball detects every nonzero function
in the polynomial-growth space. -/
theorem ThreeCircle.detects (h : ThreeCircle p A) (hr : 0 < r)
    {f : X → ℂ} (hf : f ∈ growthSpace A p d) (hne : f ≠ 0) :
    ∃ y, dist p y ≤ r ∧ f y ≠ 0 := by
  by_contra! hz
  apply hne
  funext x
  by_contra hfx
  have hx : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
  let R := max 1 (dist p x / r)
  have hR : 1 ≤ R := le_max_left ..
  have h₀ := zero_lt_one.trans_le hR
  have hxr : dist p x ≤ r * R := by
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp (le_max_right ..)
  have hM : 0 < ‖f x‖ / R ^ d / 2 := by positivity
  have hb := h.rescale hf hr hM
    (fun y hy => by rw [hz y hy, norm_zero]; exact hM.le) hR hxr
  have hh : ‖f x‖ / R ^ d / 2 * R ^ d = ‖f x‖ / 2 := by field_simp
  linarith

omit [MetricSpace X] in
private theorem zero_at_nodes (V : Submodule ℂ (X → ℂ)) (y : Fin k → X)
    (hk : k < Module.finrank ℂ V) :
    ∃ f ∈ V, f ≠ 0 ∧ ∀ j, f (y j) = 0 := by
  let F : V →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun f j := f.val (y j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : ¬ Function.Injective F := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hh
    exact hk.not_ge hh
  rw [injective_iff_map_eq_zero] at h
  push Not at h
  obtain ⟨f,hf,hne⟩ := h
  exact ⟨f.val,f.property,fun h => hne (Subtype.ext h),congrFun hf⟩

variable [ProperSpace X]

/-- At every scale, choose functions bounded by one on the normalized ball,
with a triangular matrix of values and ones on its diagonal. This avoids
assuming independence of the eventual limit family. -/
theorem normalized_subfamily (h : ThreeCircle p A) (hc : ∀ f ∈ A, Continuous f)
    (hr : 0 < r) {V : Submodule ℂ (X → ℂ)} (hV : V ≤ growthSpace A p d)
    (hk : k ≤ Module.finrank ℂ V) :
    ∃ (g : Fin k → X → ℂ) (y : Fin k → X),
      (∀ i, g i ∈ V) ∧ (∀ i, dist p (y i) ≤ r) ∧
      (∀ i x, dist p x ≤ r → ‖g i x‖ ≤ 1) ∧
      (∀ i, g i (y i) = 1) ∧ (∀ i j, i < j → g i (y j) = 0) := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨g,y,hg,hy,hb,he,ht⟩ := ih (by omega)
    obtain ⟨f,hf,hne,hz⟩ := zero_at_nodes V y hk
    obtain ⟨w,hw,hw'⟩ := h.detects hr (hV hf) hne
    have hw₀ : w ∈ Metric.closedBall p r := by rw [Metric.mem_closedBall,dist_comm]; exact hw
    obtain ⟨z,hz',hmax⟩ := (isCompact_closedBall p r).exists_isMaxOn ⟨w,hw₀⟩
      (hc f (hV hf).1).norm.continuousOn
    have hp : 0 < ‖f z‖ := (norm_pos_iff.mpr hw').trans_le (hmax hw₀)
    have hzn := norm_pos_iff.mp hp
    let u := (f z)⁻¹ • f
    have hu (x : X) (hx : dist p x ≤ r) : ‖u x‖ ≤ 1 := by
      have hx' : x ∈ Metric.closedBall p r := by rw [Metric.mem_closedBall,dist_comm]; exact hx
      rw [show u x = (f z)⁻¹ • f x from rfl,norm_smul,norm_inv]
      exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact hmax hx')
    refine ⟨Fin.cons u g, Fin.cons z y, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact V.smul_mem _ hf
      | succ i => simpa using hg i
    · intro i
      cases i using Fin.cases with
      | zero => simpa [Metric.mem_closedBall,dist_comm] using hz'
      | succ i => simpa using hy i
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hu
      | succ i => simpa using hb i
    · intro i
      cases i using Fin.cases with
      | zero => simp [u,hzn]
      | succ i => simpa using he i
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => simp [u,hz]
        | succ i => simpa using ht i j (Fin.succ_lt_succ_iff.mp hij)

/-- Normalization on the full growth space. -/
theorem normalized_family (h : ThreeCircle p A) (hc : ∀ f ∈ A, Continuous f)
    (hr : 0 < r) (hk : k ≤ Module.finrank ℂ (growthSpace A p d)) :
    ∃ (g : Fin k → X → ℂ) (y : Fin k → X),
      (∀ i, g i ∈ growthSpace A p d) ∧ (∀ i, dist p (y i) ≤ r) ∧
      (∀ i x, dist p x ≤ r → ‖g i x‖ ≤ 1) ∧
      (∀ i, g i (y i) = 1) ∧ (∀ i j, i < j → g i (y j) = 0) :=
  normalized_subfamily h hc hr le_rfl hk

/-- Triangular values at limit points prevent a drop of dimension. -/
theorem independent_of_triangular {P : Fin k → MvPolynomial σ ℂ} {z : Fin k → σ → ℂ}
    (h₁ : ∀ i, eval (z i) (P i) = 1) (h₀ : ∀ i j, i < j → eval (z j) (P i) = 0) :
    LinearIndependent ℂ P := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c h i hi
  by_contra hne
  let t := s.filter (fun j => c j ≠ 0)
  have ht : t.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hne⟩⟩
  let j := t.max' ht
  have hj : j ∈ t := Finset.max'_mem _ ht
  obtain ⟨hjs,hjc⟩ := Finset.mem_filter.mp hj
  have hh := congrArg (eval (z j)) h
  rw [map_sum,map_zero, Finset.sum_eq_single_of_mem j hjs] at hh
  · rw [smul_eval,h₁,mul_one] at hh
    exact hjc hh
  · intro a ha hne'
    by_cases hca : c a = 0
    · simp [hca]
    have hlt : a < j := lt_of_le_of_ne (Finset.le_max' t a
      (Finset.mem_filter.mpr ⟨ha,hca⟩)) hne'
    rw [smul_eval,h₀ a j hlt,mul_zero]

end KahlerRigidity
