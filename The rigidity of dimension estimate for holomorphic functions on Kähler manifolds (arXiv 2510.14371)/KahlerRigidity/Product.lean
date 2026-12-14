import KahlerRigidity.Liouville
import KahlerRigidity.Splitting
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Product coordinates for the first rigidity theorem

We use the Euclidean metric on the flat factor. Polynomial expansions use
ordinary finite coordinate functions and their sup norm; the comparison
constant is obtained from the continuous linear equivalence.
-/

noncomputable section
namespace KahlerRigidity
open MvPolynomial

universe u
variable {X : Type u} [MetricSpace X] {A : Subalgebra ℂ (X → ℂ)} {p : X} {n k d : ℕ}

/-- The data from a splitting X = Y × ℂᵏ needed for the argument.
The maps T are Taylor coefficient functionals on Y. The order estimate
is required on Y only. -/
structure ProductCoordinates (A : Subalgebra ℂ (X → ℂ)) (p : X) (n k : ℕ) where
  Y : Type u
  [metric : MetricSpace Y]
  y₀ : Y
  B : Subalgebra ℂ (Y → ℂ)
  T : (Fin (n-k) →₀ ℕ) → B →ₗ[ℂ] ℂ
  bound : OrderBound y₀ T
  chart : (Y × EuclideanSpace ℂ (Fin k)) ≃ X
  center : chart (y₀, 0) = p
  baseDist : ∀ y, dist (chart (y₀, 0)) (chart (y, 0)) = dist y₀ y
  fiberDist : ∀ y z w, dist (chart (y,z)) (chart (y,w)) = dist z w
  fiberDifferentiable : ∀ f ∈ A, ∀ y, Differentiable ℂ
    (fun z : Fin k → ℂ => f (chart (y, WithLp.toLp 2 z)))
  baseHolomorphic : ∀ f ∈ A, ∀ z, (fun y => f (chart (y,z))) ∈ B
  zeroDimensional : k = n → Subsingleton Y

attribute [instance] ProductCoordinates.metric

namespace ProductCoordinates

/-- The unsplit chart requires only the multiplicity theorem on X. -/
def initial (hn : 0 < n) {T : (Fin n →₀ ℕ) → A →ₗ[ℂ] ℂ} (hT : OrderBound p T) :
    ProductCoordinates A p n 0 where
  Y := X
  y₀ := p
  B := A
  T := T
  bound := hT
  chart :=
    { toFun := Prod.fst
      invFun := fun x => (x,0)
      left_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  center := rfl
  baseDist _ := rfl
  fiberDist _ z w := by
    rw [Subsingleton.elim z w]
    simp
  fiberDifferentiable f _ y := by
    change Differentiable ℂ (fun _ : Fin 0 → ℂ => f y)
    exact differentiable_const _
  baseHolomorphic _ hf _ := hf
  zeroDimensional h := by
    omega

variable (C : ProductCoordinates A p n k)

/-- A polynomial-growth function restricted to the product chart has a joint
bound with the standard sup norm in the flat coordinates. -/
theorem joint_bound (f : growthSpace A p d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (y : C.Y) (z : Fin k → ℂ),
      ‖f.val (C.chart (y, WithLp.toLp 2 z))‖ ≤ M * (1 + dist C.y₀ y + ‖z‖)^d := by
  obtain ⟨N, hN, hf⟩ := (mem_growthSpace.mp f.property).2
  let L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => ℂ)).symm.toContinuousLinearMap
  refine ⟨N * (1 + ‖L‖)^d, by positivity, fun y z => (hf _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hN
  apply pow_le_pow_left₀ (by positivity)
  have ht := dist_triangle (C.chart (C.y₀, 0)) (C.chart (y, 0))
    (C.chart (y, WithLp.toLp 2 z))
  rw [C.baseDist, C.fiberDist, dist_zero_left, C.center] at ht
  have hl : ‖WithLp.toLp 2 z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
  nlinarith [norm_nonneg z, norm_nonneg L, mul_nonneg (norm_nonneg L) (dist_nonneg (x := C.y₀) (y := y))]

/-- Step 2 of Theorem 3.1, using the proved multivariable Liouville theorem. -/
theorem polynomial_fiber (f : growthSpace A p d) (y : C.Y) :
    ∃ P : MvPolynomial (Fin k) ℂ, P.totalDegree ≤ d ∧
      ∀ z, eval z P = f.val (C.chart (y, WithLp.toLp 2 z)) := by
  apply polynomial_of_differentiable_growth (C.fiberDifferentiable f.val f.property.1 y)
  obtain ⟨M, hM, hf⟩ := C.joint_bound f
  refine ⟨M * (1 + dist C.y₀ y)^d, by positivity, fun z => (hf y z).trans ?_⟩
  rw [dist_zero_left, mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hM
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg (dist_nonneg (x := C.y₀) (y := y)) (norm_nonneg z)]

/-- The expansion into polynomials in the flat coordinates is linear and injective. -/
theorem expansion (d : ℕ) :
    ∃ P : growthSpace A p d →ₗ[ℂ] C.Y → MvPolynomial (Fin k) ℂ,
      Function.Injective P ∧ (∀ f y, (P f y).totalDegree ≤ d) ∧
      ∀ f y z, eval z (P f y) = f.val (C.chart (y, WithLp.toLp 2 z)) := by
  choose Q hdeg heval using fun (f : growthSpace A p d) y => C.polynomial_fiber f y
  let P : growthSpace A p d →ₗ[ℂ] C.Y → MvPolynomial (Fin k) ℂ :=
    { toFun := Q
      map_add' := by
        intro f g
        funext y
        apply MvPolynomial.funext
        intro z
        rw [Pi.add_apply, map_add, heval, heval, heval]
        rfl
      map_smul' := by
        intro c f
        funext y
        apply MvPolynomial.funext
        intro z
        rw [Pi.smul_apply, smul_eval, heval, heval]
        rfl }
  refine ⟨P, ?_, hdeg, heval⟩
  intro f g h
  apply Subtype.ext
  funext x
  obtain ⟨⟨y,z⟩, rfl⟩ := C.chart.surjective x
  exact (heval f y z.ofLp).symm.trans ((congrArg (eval z.ofLp) (congrFun h y)).trans
    (heval g y z.ofLp))

/-- The nontrivial extremal function on Y required by the external
Chen–Fu–Yin–Zhu splitting result (Theorem 2.5). -/
def HasExtremal : Prop :=
  ∃ (g : C.B) (j : ℕ), g ≠ 0 ∧ 1 ≤ j ∧ HasOrder C.T g j ∧
    sInf (exponents C.y₀ g.val) = (j : ℝ)

/-- The analytic conclusion of Theorem 3.1 before applying Theorem 2.5. -/
theorem hasExtremal_of_dim (hk : k < n) (hd : 1 ≤ d)
    (h : splitThreshold n k d < Module.finrank ℂ (growthSpace A p d)) :
    C.HasExtremal := by
  obtain ⟨P, hi, hdeg, he⟩ := C.expansion d
  have h₁ (f : growthSpace A p d) (z : Fin k → ℂ) : (fun y => eval z (P f y)) ∈ C.B := by
    simp_rw [he]
    exact C.baseHolomorphic _ f.property.1 _
  have h₂ (f : growthSpace A p d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (y : C.Y) (z : Fin k → ℂ),
      ‖eval z (P f y)‖ ≤ M * (1 + dist C.y₀ y + ‖z‖)^d := by
    simp_rw [he]
    exact C.joint_bound f
  have h₃ : splitThreshold (Fintype.card (Fin (n-k)) + Fintype.card (Fin k))
      (Fintype.card (Fin k)) d < Module.finrank ℂ (growthSpace A p d) := by
    simpa only [Fintype.card_fin, Nat.sub_add_cancel hk.le] using h
  obtain ⟨f, a, ha, hne, _, ho, heq⟩ :=
    exists_extremal_coefficient hd C.bound P hi hdeg h₁ h₂ h₃
  exact ⟨_, d - weight a, hne, by omega, ho, heq⟩

end ProductCoordinates

/-- Corollary 3.2, given the geometric step of Theorem 2.5 as an input.
Each invocation receives a nonzero extremal of strictly positive order. -/
theorem iterate_splitting (hd : 1 ≤ d)
    (h : N₂ n d + 1 ≤ Module.finrank ℂ (growthSpace A p d))
    (hn : 0 < n) {T : (Fin n →₀ ℕ) → A →ₗ[ℂ] ℂ} (hT : OrderBound p T)
    (split : ∀ k < n, ∀ C : ProductCoordinates A p n k, C.HasExtremal →
      Nonempty (ProductCoordinates A p n (k+1))) :
    Nonempty (ProductCoordinates A p n n) := by
  suffices H : ∀ k ≤ n, Nonempty (ProductCoordinates A p n k) from H n le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨ProductCoordinates.initial hn hT⟩
  | succ k ih =>
    obtain ⟨C⟩ := ih (by omega)
    exact split k hk C (C.hasExtremal_of_dim hk hd ((threshold_le hk hd).trans_lt h))

/-- An n-fold splitting gives a Euclidean isometry, with entire pullbacks. -/
theorem flat_chart_of_full_splitting (C : ProductCoordinates A p n n) :
    ∃ e : EuclideanSpace ℂ (Fin n) ≃ X, Isometry e ∧ e 0 = p ∧ (∀ z, e z = C.chart (C.y₀,z)) ∧
      ∀ f ∈ A, Differentiable ℂ (fun z : Fin n → ℂ => f (e (WithLp.toLp 2 z))) := by
  have := C.zeroDimensional rfl
  let e : EuclideanSpace ℂ (Fin n) ≃ X :=
    { toFun := fun z => C.chart (C.y₀,z)
      invFun := fun x => (C.chart.symm x).2
      left_inv := fun z => by simp
      right_inv := fun x => by
        change C.chart (C.y₀, (C.chart.symm x).2) = x
        rw [Subsingleton.elim C.y₀ (C.chart.symm x).1, Prod.mk.eta, Equiv.apply_symm_apply] }
  exact ⟨e, Isometry.of_dist_eq (C.fiberDist C.y₀), C.center, (fun _ => rfl),
    fun f hf => C.fiberDifferentiable f hf C.y₀⟩

end KahlerRigidity
