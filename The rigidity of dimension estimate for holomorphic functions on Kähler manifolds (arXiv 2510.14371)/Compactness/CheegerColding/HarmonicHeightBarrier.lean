/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
The exponential chain rule calculation adapts PoincareConjecture revision
62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Splitting/Busemann/Weak/StrongMaximum.lean.
-/
import CheegerColding.DistanceSupport
import PoincareLib.Geometry.Riemannian.ScalarOperators.Composition
import PoincareLib.Geometry.Riemannian.ScalarOperators.Linearity
import PoincareLib.Geometry.Riemannian.ScalarOperators.Extrema

/-!
# Exponential barrier for harmonic replacement

A pole at distance three times the working radius stays away from the
whole ball. Composing its distance with a decreasing exponential turns
upper supports into lower supports of uniformly positive Laplacian.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric PoincareMT Real
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [IsManifold (𝓡 (m + 1)) ∞ X]
  {g : RiemannianMetric (m + 1) X}

omit [ConnectedSpace X] in
private theorem laplacian_exp (D : LeviCivitaData g)
    {f : X → ℝ} (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    {x : X} (hu : g.inner x (D.gradient f x) (D.gradient f x) = 1) (α : ℝ) :
    D.laplacian (fun y => exp (-α * f y)) x =
      exp (-α * f x) * (α ^ 2 - α * D.laplacian f x) := by
  let e := fun r : ℝ => exp (-α * r)
  have hes : ContDiff ℝ ∞ e := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hederiv (r : ℝ) : deriv e r = -α * exp (-α * r) := by
    have h := (Real.hasDerivAt_exp (-α * r)).comp r ((hasDerivAt_id r).const_mul (-α))
    simpa only [e, Function.comp_def, mul_one, mul_comm] using h.deriv
  have hederiv2 (r : ℝ) : deriv (deriv e) r = α ^ 2 * exp (-α * r) := by
    rw [show deriv e = fun s => -α * e s from funext hederiv]
    rw [deriv_const_mul _ (hes.differentiable (by simp) r), hederiv]
    ring
  change D.laplacian (e ∘ f) x = _
  rw [D.laplacian_comp hf hes, hederiv, hederiv2, hu]
  ring

private theorem barrier_trace {R k A r t z : ℝ} (hR : 0 < R) (hk : 0 ≤ k)
    (hA : 0 < A) (ht : (m : ℝ) + m * k * R + 2 ≤ t)
    (hr : R ≤ r) (hu : r ≤ 4 * R) (hz : z ≤ (m : ℝ) / r + m * k + 1 / R) :
    A ≤ A * R ^ 2 * exp (4 * t) *
      (exp (-(t / R) * r) * ((t / R) ^ 2 - (t / R) * z)) := by
  have ht1 : 1 ≤ t := by
    linarith only [ht, Nat.cast_nonneg (α := ℝ) m, show 0 ≤ (m : ℝ) * k * R by positivity]
  have ha : 1 / R ≤ t / R := div_le_div_of_nonneg_right ht1 hR.le
  have hz' : 1 / R ≤ t / R - z := by
    have hb : (m : ℝ) / R + m * k + 2 / R ≤ t / R := by
      field_simp
      linarith only [ht]
    linarith only [hb, hz, div_le_div_of_nonneg_left (Nat.cast_nonneg m) hR hr,
      show 2 / R = 2 * (1 / R) by ring]
  have hp : (1 / R) ^ 2 ≤ (t / R) ^ 2 - (t / R) * z := by
    rw [sq, sq, ← mul_sub]
    exact mul_le_mul ha hz' (by positivity) (by positivity)
  have hx : 1 ≤ exp (4 * t + -(t / R) * r) := by
    apply Real.one_le_exp_iff.mpr
    have h := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ t / R)
    rw [show t / R * (4 * R) = 4 * t by field_simp] at h
    linarith
  calc
    A = A * R ^ 2 * 1 * (1 / R) ^ 2 := by field_simp
    _ ≤ A * R ^ 2 * exp (4 * t + -(t / R) * r) * ((t / R) ^ 2 - (t / R) * z) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity)) hp (by positivity) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

/-- A bounded continuous function with smooth lower supports of Laplacian
at least A throughout a ball. The parameter t controls the decay rate. -/
theorem exists_height_barrier (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ y v, -(m : ℝ) * k ^ 2 * g.inner y v v ≤ D.ricci y v v)
    {p o : X} {R A t : ℝ} (hR : 0 < R) (hp : 3 * R ≤ dist p o)
    (hA : 0 < A) (ht : (m : ℝ) + m * k * R + 2 ≤ t) :
    ∃ b : X → ℝ, Continuous b ∧
      (∀ y, 0 ≤ b y ∧ b y ≤ A * R ^ 2 * exp (4 * t)) ∧
      ∀ x ∈ ball o R, ∃ B : X → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ B ∧
        B x = b x ∧ (∀ᶠ y in 𝓝 x, B y ≤ b y) ∧ A ≤ D.laplacian B x := by
  obtain ⟨a, ha⟩ := intermediate_value_univ o p
    (show Continuous (fun y => dist y o) from continuous_id.dist continuous_const)
    (show 3 * R ∈ Icc (dist o o) (dist p o) from ⟨by rw [dist_self]; positivity, hp⟩)
  change dist a o = 3 * R at ha
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  let C := A * R ^ 2 * exp (4 * t)
  have hC : 0 < C := by unfold C; positivity
  let b := fun y => C * exp (-(t / R) * dist a y)
  refine ⟨b, by unfold b; fun_prop, ?_, ?_⟩
  · intro y
    unfold b
    refine ⟨by positivity, mul_le_of_le_one_right hC.le ?_⟩
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by
      exact neg_nonpos.mpr (by positivity)) dist_nonneg)
  intro x hx
  have hr : R ≤ dist a x := by linarith only [dist_triangle a x o, ha, mem_ball.mp hx, hR]
  have hu : dist a x ≤ 4 * R := by
    linarith only [dist_triangle a o x, ha, mem_ball.mp hx, dist_comm o x]
  obtain ⟨F, hF, hFx, hmaj, hunit, hl⟩ := distance_support D hm hc hd hk hRic
    a x (dist_pos.mp (hR.trans_le hr)) (by positivity : 0 < 1 / R)
  refine ⟨fun y => C * exp (-(t / R) * F y), ?_, ?_, ?_, ?_⟩
  · exact contMDiff_const.mul (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hF))
  · simp only [b, hFx]
  · filter_upwards [hmaj] with y hy
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hy (neg_nonpos.mpr (by positivity)))) hC.le
  · rw [D.laplacian_const_mul, laplacian_exp D hF hunit, hFx]
    exact barrier_trace hR hk hA ht hr hu hl

end CheegerColding
