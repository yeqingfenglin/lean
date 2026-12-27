import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Density of restrictions of solid harmonics

When multiplication by a linear form on a sphere takes each solid
harmonic into their span, the multiplier algebra separates points.
Stone–Weierstrass gives uniform approximation of continuous boundary data.
-/

set_option autoImplicit false
open Laplacian Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PDEWeak.HarmonicPolynomials
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A smooth homogeneous harmonic function of nonnegative integer degree. -/
structure Solid (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  harmonic : ∀ x, Δ f x = 0
  homogeneous : ∃ d : ℕ, ∀ (c : ℝ) (x : E), f (c • x) = c^d * f x

private def traces (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℝ) : Submodule ℝ C(↥(sphere (0:E) r), ℝ) :=
  Submodule.span ℝ {w | ∃ f : E → ℝ, Solid f ∧ ∀ x : sphere (0:E) r, w x = f x}

variable {r : ℝ}

private theorem trace_lift {w : C(↥(sphere (0:E) r), ℝ)} (hw : w ∈ traces E r) :
    ∃ f : E → ℝ, ContDiff ℝ 2 f ∧ (∀ x, Δ f x = 0) ∧
      ∀ x : sphere (0:E) r, w x = f x := by
  unfold traces at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨f, hf, he⟩ := hw
    exact ⟨f, hf.smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),
      hf.harmonic, he⟩
  | zero => exact ⟨fun _ => 0, contDiff_const, by simp, fun _ => rfl⟩
  | add w v _ _ ih ik =>
    obtain ⟨f, hf, hΔ, he⟩ := ih
    obtain ⟨g, hg, hΔ', he'⟩ := ik
    refine ⟨f + g, hf.add hg, ?_, ?_⟩
    · intro x
      rw [hf.contDiffAt.laplacian_add hg.contDiffAt, hΔ, hΔ', add_zero]
    · intro x
      rw [ContinuousMap.add_apply, he, he', Pi.add_apply]
  | smul c w _ ih =>
    obtain ⟨f, hf, hΔ, he⟩ := ih
    refine ⟨c • f, contDiff_const.smul hf, ?_, ?_⟩
    · intro x
      rw [laplacian_smul c hf.contDiffAt, hΔ, smul_zero]
    · intro x
      rw [ContinuousMap.smul_apply, he, Pi.smul_apply]

private def multipliers (X : Type) [TopologicalSpace X] (S : Submodule ℝ C(X, ℝ)) :
    Subalgebra ℝ C(X, ℝ) where
  carrier := {v | ∀ w ∈ S, v * w ∈ S}
  zero_mem' := by intro w _; rw [zero_mul]; exact S.zero_mem
  one_mem' := by intro w hw; rwa [one_mul]
  add_mem' := by
    intro a b ha hb w hw
    rw [add_mul]
    exact S.add_mem (ha w hw) (hb w hw)
  mul_mem' := by
    intro a b ha hb w hw
    rw [mul_assoc]
    exact ha _ (hb w hw)
  algebraMap_mem' := by
    intro c w hw
    rw [← Algebra.smul_def]
    exact S.smul_mem c hw

private def linearTrace (r : ℝ) (v : E) : C(↥(sphere (0:E) r), ℝ) :=
  ⟨fun x => ⟪v, (x:E)⟫, by fun_prop⟩

private theorem linear_multiplier
    (hmul : ∀ (f : E → ℝ), Solid f → ∀ v : E, ∃ g h : E → ℝ, Solid g ∧ Solid h ∧
      ∀ x ∈ sphere (0:E) r, ⟪v,x⟫ * f x = g x + h x) (v : E) :
    linearTrace r v ∈ multipliers _ (traces E r) := by
  intro w hw
  unfold traces at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨f, hf, he⟩ := hw
    obtain ⟨g, h, hg, hh, he'⟩ := hmul f hf v
    let G : C(↥(sphere (0:E) r), ℝ) := ⟨_, hg.smooth.continuous.comp continuous_subtype_val⟩
    let H : C(↥(sphere (0:E) r), ℝ) := ⟨_, hh.smooth.continuous.comp continuous_subtype_val⟩
    have eq : linearTrace r v * w = G + H := by
      ext x
      rw [ContinuousMap.mul_apply, he]
      exact he' x x.property
    rw [eq]
    exact (traces E r).add_mem (Submodule.subset_span ⟨g, hg, fun _ => rfl⟩)
      (Submodule.subset_span ⟨h, hh, fun _ => rfl⟩)
  | zero => rw [mul_zero]; exact (traces E r).zero_mem
  | add w u _ _ ih ik => rw [mul_add]; exact (traces E r).add_mem ih ik
  | smul c w _ ih => rw [mul_smul_comm]; exact (traces E r).smul_mem c ih

/-- Closure under multiplication by linear forms suffices for uniform density
of the boundary values of global harmonic functions. -/
theorem approx_of_mul (u : E → ℝ) (hu : Continuous u) {r ε : ℝ} (hε : 0 < ε)
    (hmul : ∀ (f : E → ℝ), Solid f → ∀ v : E, ∃ g h : E → ℝ, Solid g ∧ Solid h ∧
      ∀ x ∈ sphere (0:E) r, ⟪v,x⟫ * f x = g x + h x) :
    ∃ v : E → ℝ, ContDiff ℝ 2 v ∧ (∀ x, Δ v x = 0) ∧
      ∀ x ∈ sphere (0:E) r, |u x - v x| ≤ ε := by
  let A := multipliers _ (traces E r)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    let v := (x:E) - (y:E)
    refine ⟨_, ⟨linearTrace r v, linear_multiplier hmul v, rfl⟩, ?_⟩
    intro he
    change ⟪v, (x:E)⟫ = ⟪v, (y:E)⟫ at he
    have hz : ⟪v, v⟫ = 0 := by
      change ⟪v, (x:E) - (y:E)⟫ = 0
      rw [inner_sub_right, he, sub_self]
    exact hxy (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hz)))
  have hc : Solid (fun _ : E => (1:ℝ)) :=
    ⟨contDiff_const, by simp, 0, by simp⟩
  have h1 : (1 : C(↥(sphere (0:E) r), ℝ)) ∈ traces E r :=
    Submodule.subset_span ⟨_, hc, fun _ => rfl⟩
  obtain ⟨w, hw⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    A hsep _ (hu.comp continuous_subtype_val) ε hε
  have ht : w.val ∈ traces E r := by
    simpa only [mul_one] using w.property _ h1
  obtain ⟨v, hv, hΔ, he⟩ := trace_lift ht
  refine ⟨v, hv, hΔ, ?_⟩
  intro x hx
  rw [abs_sub_comm, ← he ⟨x, hx⟩, ← Real.norm_eq_abs]
  exact (hw ⟨x, hx⟩).le

end PDEWeak.HarmonicPolynomials
