import KahlerRigidity.CheegerColding.SphereApproxHomogeneous
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Uniform approximation by harmonic functions on a Euclidean sphere

Multiplication by a centered coordinate preserves finite sums of spherical
harmonics. In fact the homogeneous decomposition has only two terms on
the sphere, where the squared radius is constant. The algebra of continuous
multipliers therefore separates points and Stone–Weierstrass applies.
-/

noncomputable section
set_option autoImplicit false

namespace KahlerRigidity.CheegerColding

open Laplacian InnerProductSpace Set
open scoped ContDiff RealInnerProductSpace

namespace SphereApprox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {o : E} {r : ℝ} {f : E → ℝ}

/-- Functions agreeing on the sphere with a finite sum of homogeneous harmonics. -/
private inductive Trace (o : E) (r : ℝ) : (E → ℝ) → Prop where
  | mode {f : E → ℝ} {d : ℕ} (hf : Mode o d f) : Trace o r f
  | add {f g} (hf : Trace o r f) (hg : Trace o r g) : Trace o r (f + g)
  | smul (c : ℝ) {f} (hf : Trace o r f) : Trace o r (c • f)
  | congr {f g} (hf : Trace o r f) (he : EqOn f g (Metric.sphere o r)) : Trace o r g

private theorem Trace.extend (hf : Trace o r f) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ Δ h = 0 ∧ EqOn h f (Metric.sphere o r) := by
  induction hf with
  | mode h => exact ⟨_, h.smooth, h.harmonic, fun _ _ => rfl⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨g₁, hs₁, hh₁, he₁⟩ := ih₁
    obtain ⟨g₂, hs₂, hh₂, he₂⟩ := ih₂
    refine ⟨g₁ + g₂, hs₁.add hs₂, ?_, fun z hz => congrArg₂ (· + ·) (he₁ hz) (he₂ hz)⟩
    funext z
    rw [(smooth_two hs₁ z).laplacian_add (smooth_two hs₂ z), hh₁, hh₂]
    simp
  | smul c _ ih =>
    obtain ⟨g, hs, hh, he⟩ := ih
    refine ⟨c • g, contDiff_const.smul hs, ?_, fun z hz => congrArg (c • ·) (he hz)⟩
    funext z
    rw [laplacian_smul c (smooth_two hs z), hh]
    simp
  | congr _ he ih =>
    obtain ⟨g, hs, hh, he'⟩ := ih
    exact ⟨g, hs, hh, he'.trans he⟩

private theorem Trace.coord_mul [Nontrivial E] (hf : Trace o r f) (u : E) :
    Trace o r (coord o u * f) := by
  induction hf with
  | @mode f d h =>
    cases d with
    | zero => exact .mode (h.coord_zero u)
    | succ d =>
      let c := ((Module.finrank ℝ E : ℝ) + 2 * d)⁻¹
      refine Trace.congr (Trace.add (.mode (h.raise u)) (.smul (c * r^2) (.mode (h.lower u)))) ?_
      intro z hz
      have hq : quad o z = r^2 := congrArg (· ^ 2) (show ‖z-o‖ = r by
        simpa only [Metric.mem_sphere, dist_eq_norm] using hz)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hq, c]
      ring
  | add _ _ ih₁ ih₂ =>
    rw [mul_add]
    exact .add ih₁ ih₂
  | smul c _ ih =>
    rw [mul_smul_comm]
    exact .smul c ih
  | congr _ he ih =>
    exact .congr ih fun z hz => congrArg (coord o u z * ·) (he hz)

/-- A multiplier acts on the full space of spherical harmonic traces. -/
private def multipliers (o : E) (r : ℝ) : Subalgebra ℝ C(E, ℝ) where
  carrier := {g | ∀ f, Trace o r f → Trace o r ((g : E → ℝ) * f)}
  mul_mem' := by
    intro g h hg hh f hf
    change Trace o r (((g : E → ℝ) * (h : E → ℝ)) * f)
    rw [mul_assoc]
    exact hg _ (hh _ hf)
  add_mem' := by
    intro g h hg hh f hf
    change Trace o r (((g : E → ℝ) + (h : E → ℝ)) * f)
    rw [add_mul]
    exact .add (hg _ hf) (hh _ hf)
  zero_mem' := by
    intro f _
    change Trace o r ((0 : E → ℝ) * f)
    rw [zero_mul]
    exact .mode (Mode.constant o 0)
  one_mem' := by
    intro f hf
    change Trace o r ((1 : E → ℝ) * f)
    rwa [one_mul]
  algebraMap_mem' := by
    intro c f hf
    exact .smul c hf

private theorem separates [Nontrivial E] (o : E) (r : ℝ) :
    (multipliers o r).SeparatesPoints := by
  intro x y hxy
  let u := x-y
  let g : C(E, ℝ) := ⟨coord o u, (coord_smooth o u).continuous⟩
  refine ⟨_, ⟨g, fun _ hf => hf.coord_mul u, rfl⟩, ?_⟩
  change ⟪x-o, u⟫ ≠ ⟪y-o, u⟫
  apply sub_ne_zero.mp
  rw [← inner_sub_left, sub_sub_sub_cancel_right]
  exact ne_of_gt (real_inner_self_pos.mpr (sub_ne_zero.mpr hxy))

private theorem near [Nontrivial E] (o : E) (r : ℝ) (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ (∀ z, (Δ h) z = 0) ∧
      ∀ z ∈ Metric.sphere o r, |f z - h z| < ε := by
  obtain ⟨g, hg, hclose⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (separates o r) ⟨f, hf⟩ (isCompact_sphere o r) hε
  have ht : Trace o r ((g : E → ℝ) * 1) := hg _ (.mode (Mode.constant o 1))
  rw [mul_one] at ht
  obtain ⟨h, hs, hh, he⟩ := ht.extend
  refine ⟨h, hs, fun z => by rw [hh]; rfl, ?_⟩
  intro z hz
  rw [he hz, abs_sub_comm]
  exact (Real.norm_eq_abs _).symm.trans_lt (hclose z hz)

end SphereApprox

/-- Every continuous function on Euclidean space admits arbitrarily close
uniform approximation on a sphere by globally smooth harmonic functions. -/
theorem sphere_approx {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin k) → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ h ∧ (∀ z, (Δ h) z = 0) ∧
      ∀ z ∈ Metric.sphere x r, |f z - h z| < ε := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin k)) with h | h
  · refine ⟨fun _ => 0, contDiff_const, fun z => by rw [laplacian_const]; rfl, ?_⟩
    intro z hz
    rw [Metric.mem_sphere, Subsingleton.elim z x, dist_self] at hz
    exact (hr.ne hz).elim
  · exact SphereApprox.near x r hf hε

end KahlerRigidity.CheegerColding
