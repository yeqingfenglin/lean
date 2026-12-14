import KahlerRigidity.Taylor
import Mathlib.Analysis.Analytic.Constructions

/-!
# Jets in fewer parameters

Apply the Taylor coefficient map to the algebra of functions analytic at
zero in the parameter space. The right inverse identity is needed only
after evaluating an individual function in the growth space. Its
neighborhood may depend on that function.
-/

noncomputable section
set_option autoImplicit false

namespace KahlerRigidity.CheegerColding

open Filter
open scoped Topology

private def analyticAtZero (k : ℕ) : Subalgebra ℂ ((Fin k → ℂ) → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := fun hf hg => AnalyticAt.mul hf hg
  add_mem' := fun hf hg => AnalyticAt.add hf hg
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  algebraMap_mem' := fun c => analyticAt_const (v := c)

private def parameterChart (k : ℕ) :
    AnalyticCoordinates (Fin k) (analyticAtZero k) 0 where
  param := id
  center := rfl
  coord := id
  inverse := Eventually.of_forall (fun _ => rfl)
  control := ⟨1, zero_le_one, Eventually.of_forall (fun y => by simp)⟩
  analytic := fun f => f.property

/-- If all functions of growth at most `d` locally factor through `n-1`
controlled complex parameters then their dimension is bounded by `N₃`. -/
theorem reduced_dimension {n d : ℕ} {X : Type*} [MetricSpace X]
    {A : Subalgebra ℂ (X → ℂ)} {p : X} (h : ThreeCircle p A)
    (param : (Fin (n-1) → ℂ) → X) (coord : X → Fin (n-1) → ℂ)
    (hctrl : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 p, ‖coord y‖ ≤ K * dist p y)
    (ha : ∀ f : growthSpace A p d, AnalyticAt ℂ (f.val ∘ param) 0)
    (hinv : ∀ f : growthSpace A p d, ∀ᶠ y in 𝓝 p, f.val (param (coord y)) = f.val y) :
    Module.finrank ℂ (growthSpace A p d) ≤ N₃ n d := by
  let pull : growthSpace A p d →ₗ[ℂ] analyticAtZero (n-1) :=
    { toFun := fun f => ⟨f.val ∘ param, ha f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let c := parameterChart (n-1)
  let I := {b : Fin (n-1) →₀ ℕ // weight b ≤ d}
  let J : growthSpace A p d →ₗ[ℂ] (I → ℂ) :=
    LinearMap.pi (fun b => (c.taylor b.val).comp pull)
  have hinj : Function.Injective J := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hn
    have hv (b : Fin (n-1) →₀ ℕ) (hb : weight b < d+1) : c.taylor b (pull f) = 0 :=
      congrFun hf ⟨b, Nat.le_of_lt_succ hb⟩
    obtain ⟨M, hM, hlocal⟩ := c.vanishing_bound (pull f) hv
    obtain ⟨K, hK, hbound⟩ := hctrl
    have ht : Tendsto coord (𝓝 p) (𝓝 0) := by
      apply squeeze_zero_norm' hbound
      simpa using (((continuous_const (y := p)).dist continuous_id).tendsto p).const_mul K
    let g : A := ⟨f.val, f.property.1⟩
    have hg : g ≠ 0 := fun e => hn (Subtype.ext (congrArg (fun a : A => a.val) e))
    have hl : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ y in 𝓝 p, ‖g.val y‖ ≤ L * dist p y ^ (d+1) := by
      refine ⟨M * K ^ (d+1), by positivity, ?_⟩
      filter_upwards [hinv f, hbound, ht.eventually hlocal] with y hi hy hz
      change ‖f.val (param (coord y))‖ ≤ M * dist 0 (coord y) ^ (d+1) at hz
      rw [hi, dist_zero_left] at hz
      refine hz.trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) hM
    have hle := h.order_le hg (HasGrowth.mem_exponents f.property.2) hl
    exact (Nat.not_succ_le_self d) (Nat.cast_le.mp hle)
  let : Finite I := (Finsupp.finite_of_degree_le (σ := Fin (n-1)) d).to_subtype
  let := Fintype.ofFinite I
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hdim
  unfold I at hdim
  rw [count_monomials, Fintype.card_fin] at hdim
  exact hdim

end KahlerRigidity.CheegerColding
