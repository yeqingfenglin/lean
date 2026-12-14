/-
Copyright (c) 2026 The PoincareLib contributors.
The cutoff argument adapts PoincareConjecture 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Heat/Kernel/LiYau/DomainDistanceBound.lean,
to a stationary solution with fixed heat time R² and a recentered cutoff.
-/
import PoincareLib.Geometry.Riemannian.Heat.Kernel.LiYau.DomainSupports
import PoincareLib.Geometry.Riemannian.Heat.Kernel.Cutoff.Radial
import PoincareLib.Geometry.Riemannian.Comparison.Laplacian.Distance
import PoincareLib.Geometry.Manifold.ContDiff.Constancy

/-!
# The Cheng–Yau interior gradient estimate

We apply the domain-local Li–Yau inequality of PoincareLib to the stationary
heat solution attached to a positive harmonic function. We retain the cutoff
derivative constants in the argument to get the precise radius dependence.
The norm, distance, Ricci tensor and Laplacian refer to the same metric.
-/

noncomputable section
set_option autoImplicit false

open Set Filter PoincareMT
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.ChengYau

private def factor (m : ℕ) (A B L : ℝ) : ℝ :=
  Real.sqrt (4 * ((m + 1 : ℕ) : ℝ) *
    (1 + B + 2 * L * m + (((m + 1 : ℕ) : ℝ) + 2) * A + L * m + m))

/-- Absorb the three scales R⁻², k/R and k² after setting the heat time to R². -/
private theorem rescale {m : ℕ} {A B L R k w : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hl : 0 < L) (hr : 0 < R) (hk : 0 ≤ k)
    (h : R ^ 2 * w ≤ 4 * ((m + 1 : ℕ) : ℝ) *
      (1 + (B / R ^ 2 + L * (2 * (m : ℝ) / R + m * k) / R +
        (((m + 1 : ℕ) : ℝ) + 2) * (A / R ^ 2) + m * k ^ 2) * R ^ 2)) :
    Real.sqrt w ≤ factor m A B L * (R⁻¹ + k) := by
  let T := 1 + B + 2 * L * m + (((m + 1 : ℕ) : ℝ) + 2) * A
  have hT : 0 ≤ T := by unfold T; positivity
  have hz : 0 ≤ R * k := mul_nonneg hr.le hk
  have heq : 1 + (B / R ^ 2 + L * (2 * (m : ℝ) / R + m * k) / R +
      (((m + 1 : ℕ) : ℝ) + 2) * (A / R ^ 2) + m * k ^ 2) * R ^ 2 =
      T + L * m * (R * k) + m * (R * k)^2 := by
    unfold T
    field_simp
    ring
  have hscale : T + L * m * (R * k) + m * (R * k)^2 ≤
      (T + L * m + m) * (1 + R * k)^2 := by
    rw [add_mul, add_mul]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact le_mul_of_one_le_right hT (by nlinarith only [hz, sq_nonneg (R * k)])
    · exact mul_le_mul_of_nonneg_left (by nlinarith only [hz, sq_nonneg (R * k)])
        (by positivity)
    · exact mul_le_mul_of_nonneg_left (by nlinarith only [hz]) (Nat.cast_nonneg _)
  rw [heq] at h
  unfold factor
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
  refine (h.trans (mul_le_mul_of_nonneg_left hscale (by positivity))).trans_eq ?_
  unfold T
  field_simp

section
variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X}

/-- The logarithmic gradient is the gradient divided by the positive value. -/
theorem norm_gradient_log (D : LeviCivitaData g) {u : X → ℝ} {x : X}
    (hu : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) u x) (hx : 0 < u x) :
    g.tangentNorm x (D.gradient (Real.log ∘ u) x) =
      g.tangentNorm x (D.gradient u x) / u x := by
  rw [D.gradient_comp hu (Real.differentiableAt_log hx.ne'), Real.deriv_log]
  simp only [RiemannianMetric.tangentNorm, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    abs_of_pos (inv_pos.mpr hx), div_eq_inv_mul]

end

/-- The cutoff is fixed on the real line before the dimension, metric,
radius and harmonic function are chosen. -/
private structure Profile where
  χ : ℝ → ℝ
  A : ℝ
  B : ℝ
  L : ℝ
  hA : 0 < A
  hB : 0 < B
  hL : 0 < L
  smooth : ContDiff ℝ ∞ χ
  anti : Antitone χ
  bounds : ∀ r, χ r ∈ Icc 0 1
  one : ∀ r, r ≤ 1 → χ r = 1
  zero : ∀ r, 2 ≤ r → χ r = 0
  grad : ∀ r, deriv χ r ^ 2 ≤ A * χ r
  lap : ∀ r, -B ≤ deriv (deriv χ) r
  lower : ∀ r, -L ≤ deriv χ r

private def profile : Profile := Classical.choice (by
  obtain ⟨χ, A, B, L, hA, hB, hL, hs, ha, hχ, h₁, h₂, hg, hd, hl⟩ :=
    Poincare.Analysis.exists_radial_cutoff_profile
  exact ⟨⟨χ, A, B, L, hA, hB, hL, hs, ha, hχ, h₁, h₂, hg, hd, hl⟩⟩)

/-- Dimension-dependent constant for positive harmonic functions, where
the real dimension is m + 1. -/
def positiveConstant (m : ℕ) : ℝ := 3 * factor m profile.A profile.B profile.L

theorem positiveConstant_pos (m : ℕ) : 0 < positiveConstant m := by
  have ha := profile.hA
  have hb := profile.hB
  have hl := profile.hL
  unfold positiveConstant factor
  positivity

/-- Dimension-dependent constant for signed harmonic functions. -/
def C (m : ℕ) : ℝ := 3 * positiveConstant m

theorem C_pos (m : ℕ) : 0 < C m := mul_pos (by norm_num) (positiveConstant_pos m)

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [T3Space X] [PreconnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [IsManifold (𝓡 (m + 1)) ∞ X]
  {g : RiemannianMetric (m + 1) X}

omit [T3Space X] [PreconnectedSpace X] in
private theorem self_dist (g : RiemannianMetric (m + 1) X) (x : X) :
    (g.edist x x).toReal = 0 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + 1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self, ENNReal.toReal_zero]

/-- At the center, a smooth upper support for the distance away from the
center suffices. The cutoff is constant near the center. -/
private theorem log_gradient_at_center (D : LeviCivitaData g) (hc : MetricComplete g)
    {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ y (v : TangentSpace (𝓡 (m + 1)) y),
      -(m : ℝ) * k ^ 2 * g.inner y v v ≤ D.ricci y v v)
    {x : X} {R : ℝ} (hR : 0 < R)
    (hs : ∀ y, R ≤ (g.edist x y).toReal →
      ∃ (U : Set X) (ρ : X → ℝ), IsOpen U ∧ y ∈ U ∧
        ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ ρ U ∧ ρ y = (g.edist x y).toReal ∧
        (∀ z ∈ U, (g.edist x z).toReal ≤ ρ z) ∧
        g.inner y (D.gradient ρ y) (D.gradient ρ y) = 1 ∧
        D.laplacian ρ y ≤ 2 * (m : ℝ) / (g.edist x y).toReal + m * k)
    {Ω : Set X} (hΩ : IsOpen Ω) (hsub : ∀ z, (g.edist x z).toReal ≤ 2 * R → z ∈ Ω)
    {u : X → ℝ} (hu : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ u Ω)
    (hΔ : ∀ z ∈ Ω, D.laplacian u z = 0) (hpos : ∀ z ∈ Ω, 0 < u z) :
    g.tangentNorm x (D.gradient (Real.log ∘ u) x) ≤
      factor m profile.A profile.B profile.L * (R⁻¹ + k) := by
  let a := profile
  have hs' := g.radial_cutoff_lower_supports_of_distance_supports D x a.smooth a.anti a.one
    a.hA.le a.hB.le a.hL.le (Nat.cast_nonneg m) hk hR a.grad a.lap a.lower hs
  let η := fun z => a.χ ((g.edist x z).toReal / R)
  have hsupp : tsupport η ⊆ {z | (g.edist x z).toReal ≤ 2 * R} := by
    apply closure_minimal _ (isClosed_le (g.continuous_toReal_edist x) continuous_const)
    intro z hz
    by_contra h
    exact hz (a.zero _ ((le_div_iff₀ hR).mpr (lt_of_not_ge h).le))
  have hηx : η x = 1 := a.one _ (by rw [self_dist, zero_div]; norm_num)
  have hx : x ∈ Ω := hsub x (by rw [self_dist]; positivity)
  have hu' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 (m + 1))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × X => u q.2) (Ioi 0 ×ˢ Ω) :=
    hu.comp contMDiff_snd.contMDiffOn (fun _ hq => hq.2)
  have hheat (t : ℝ) (_ : 0 < t) (z : X) (hz : z ∈ Ω) :
      HasDerivAt (fun _ : ℝ => u z) (D.laplacian u z) t := by
    rw [hΔ z hz]
    exact hasDerivAt_const _ _
  have ha := a.hA
  have hb := a.hB
  have hl := a.hL
  have h := D.liYau_cutoff_bound_of_lower_supports_on (Nat.succ_pos m)
    (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg k)) (by positivity) (by positivity)
    (by simpa only [neg_mul] using hRic) hΩ hu' (fun _ _ => hpos) hheat
    (η := η) (a.smooth.continuous.comp ((g.continuous_toReal_edist x).div_const R))
    (g.hasCompactSupport_radial_cutoff hc x hR a.zero)
    (fun z hz => hsub z (hsupp hz)) (fun z => a.bounds _) (fun z _ => hs' z)
    (R ^ 2) (sq_pos_of_pos hR) x hx
  apply rescale (m := m) ha hb hl hR hk
  simpa only [hηx, mul_one, deriv_const', mul_zero, sub_zero, Function.comp_def] using h

/-- Smoothness and positivity are required only on the open double ball.
Recenter the cutoff at the evaluation point and take radius R/3, so its
closed support stays strictly inside the domain. -/
theorem log_gradient_le (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ z (v : TangentSpace (𝓡 (m + 1)) z),
      -(m : ℝ) * k ^ 2 * g.inner z v v ≤ D.ricci z v v)
    {p : X} {R : ℝ} (hR : 0 < R) {u : X → ℝ}
    (hu : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ u {z | (g.edist p z).toReal < 2 * R})
    (hΔ : ∀ z, (g.edist p z).toReal < 2 * R → D.laplacian u z = 0)
    (hpos : ∀ z, (g.edist p z).toReal < 2 * R → 0 < u z)
    {x : X} (hx : (g.edist p x).toReal ≤ R) :
    g.tangentNorm x (D.gradient (Real.log ∘ u) x) ≤ positiveConstant m * (R⁻¹ + k) := by
  let : ConnectedSpace X := ⟨⟨p⟩⟩
  have hs := fun y (hy : R / 3 ≤ (g.edist x y).toReal) =>
    g.exists_distance_laplacian_upper_support D hm hc hk hRic x y (by
      rintro rfl
      rw [self_dist] at hy
      linarith)
  have hΩ := isOpen_lt (g.continuous_toReal_edist p) (continuous_const (y := 2 * R))
  have hsub (z : X) (hz : (g.edist x z).toReal ≤ 2 * (R / 3)) :
      (g.edist p z).toReal < 2 * R := by
    linarith [g.toReal_edist_triangle p x z]
  refine (log_gradient_at_center D hc hk hRic (by positivity : 0 < R / 3)
    hs hΩ hsub hu hΔ hpos).trans ?_
  unfold positiveConstant
  rw [mul_assoc, mul_left_comm, inv_div, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  linarith

/-- Cheng–Yau estimate for a positive harmonic function with
Ricci curvature bounded below by −m k² in real dimension m + 1. -/
theorem gradient_le_of_ricci_lower (D : LeviCivitaData g) (hm : 0 < m)
    (hc : MetricComplete g) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ z (v : TangentSpace (𝓡 (m + 1)) z),
      -(m : ℝ) * k ^ 2 * g.inner z v v ≤ D.ricci z v v)
    {p : X} {R : ℝ} (hR : 0 < R) {u : X → ℝ}
    (hu : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ u {z | (g.edist p z).toReal < 2 * R})
    (hΔ : ∀ z, (g.edist p z).toReal < 2 * R → D.laplacian u z = 0)
    (hpos : ∀ z, (g.edist p z).toReal < 2 * R → 0 < u z)
    {x : X} (hx : (g.edist p x).toReal ≤ R) :
    g.tangentNorm x (D.gradient u x) ≤ positiveConstant m * (R⁻¹ + k) * u x := by
  have hx' : (g.edist p x).toReal < 2 * R := by linarith
  have hΩ := isOpen_lt (g.continuous_toReal_edist p) (continuous_const (y := 2 * R))
  have h := log_gradient_le D hm hc hk hRic hR hu hΔ hpos hx
  have hd := (hu.contMDiffAt (hΩ.mem_nhds hx')).mdifferentiableAt (by simp)
  rwa [norm_gradient_log D hd (hpos x hx'), div_le_iff₀ (hpos x hx')] at h

/-- Nonnegative Ricci curvature gives a scale-invariant gradient bound. -/
theorem gradient_le (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hRic : ∀ z (v : TangentSpace (𝓡 (m + 1)) z), 0 ≤ D.ricci z v v)
    {p : X} {R : ℝ} (hR : 0 < R) {u : X → ℝ}
    (hu : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ u {z | (g.edist p z).toReal < 2 * R})
    (hΔ : ∀ z, (g.edist p z).toReal < 2 * R → D.laplacian u z = 0)
    (hpos : ∀ z, (g.edist p z).toReal < 2 * R → 0 < u z)
    {x : X} (hx : (g.edist p x).toReal ≤ R) :
    g.tangentNorm x (D.gradient u x) ≤ positiveConstant m * u x / R := by
  refine (gradient_le_of_ricci_lower D hm hc le_rfl (by simpa using hRic) hR hu hΔ
    hpos hx).trans_eq ?_
  simp only [add_zero, div_eq_mul_inv]
  ring

/-- Signed harmonic estimate. The function 2M + u lies between M and 3M,
and has the same gradient and Laplacian as u on the open double ball. -/
theorem gradient_le_of_abs_le (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hRic : ∀ z (v : TangentSpace (𝓡 (m + 1)) z), 0 ≤ D.ricci z v v)
    {p : X} {R M : ℝ} (hR : 0 < R) (hM : 0 < M) {u : X → ℝ}
    (hu : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ u {z | (g.edist p z).toReal < 2 * R})
    (hΔ : ∀ z, (g.edist p z).toReal < 2 * R → D.laplacian u z = 0)
    (hbound : ∀ z, (g.edist p z).toReal < 2 * R → |u z| ≤ M)
    {x : X} (hx : (g.edist p x).toReal ≤ R) :
    g.tangentNorm x (D.gradient u x) ≤ C m * M / R := by
  have hx' : (g.edist p x).toReal < 2 * R := by linarith
  have hΩ := isOpen_lt (g.continuous_toReal_edist p) (continuous_const (y := 2 * R))
  have hs (z : X) (hz : (g.edist p z).toReal < 2 * R) :=
    hu.contMDiffAt (hΩ.mem_nhds hz)
  have h := gradient_le D hm hc hRic hR (u := fun z => 2 * M + u z)
    (contMDiffOn_const.add hu)
    (fun z hz => (D.laplacian_const_add_at (hs z hz) _).trans (hΔ z hz))
    (fun z hz => by linarith [(abs_le.mp (hbound z hz)).1]) hx
  rw [D.gradient_const_add_at ((hs x hx').mdifferentiableAt (by simp))] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ hR.le)
  unfold C
  rw [mul_comm (3 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hbound x hx')).2])
    (positiveConstant_pos m).le

/-- A positive harmonic function on the entire manifold is constant when
the Ricci tensor is nonnegative. -/
theorem positive_harmonic_const (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hRic : ∀ z (v : TangentSpace (𝓡 (m + 1)) z), 0 ≤ D.ricci z v v)
    {u : X → ℝ} (hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ u)
    (hΔ : ∀ z, D.laplacian u z = 0) (hpos : ∀ z, 0 < u z) (x y : X) :
    u x = u y := by
  refine Poincare.Manifold.eq_of_mvfderiv_eq_zero (hu.mdifferentiable (by simp)) ?_ x y
  intro z v
  have ht : Tendsto (fun R : ℝ => positiveConstant m * u z / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hz : g.tangentNorm z (D.gradient u z) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact gradient_le D hm hc hRic (p := z) hR hu.contMDiffOn
      (fun w _ => hΔ w) (fun w _ => hpos w) (by rw [self_dist]; exact hR.le)
  have hd := (D.abs_mvfderiv_le_gradient_norm u z v).trans
    (mul_nonpos_of_nonpos_of_nonneg hz (Real.sqrt_nonneg _))
  exact abs_eq_zero.mp (le_antisymm hd (abs_nonneg _))

/-- The signed estimate rules out nonconstant sublinear harmonic functions.
The growth bound is needed at just one basepoint and only for large radii. -/
theorem sublinear_harmonic_const (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hRic : ∀ z (v : TangentSpace (𝓡 (m + 1)) z), 0 ≤ D.ricci z v v)
    {u : X → ℝ} (hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ u)
    (hΔ : ∀ z, D.laplacian u z = 0) {p : X} {M : ℝ → ℝ}
    (hsub : Tendsto (fun R => M R / R) atTop (𝓝 0))
    (hbound : ∀ᶠ R in atTop, 0 < M R ∧ ∀ z, (g.edist p z).toReal < R → |u z| ≤ M R)
    (x y : X) : u x = u y := by
  refine Poincare.Manifold.eq_of_mvfderiv_eq_zero (hu.mdifferentiable (by simp)) ?_ x y
  intro z v
  have ht : Tendsto (fun R => 2 * C m * (M R / R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsub.const_mul (2 * C m)
  have hz : g.tangentNorm z (D.gradient u z) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [hbound, eventually_gt_atTop 0,
      eventually_ge_atTop (2 * (g.edist p z).toReal)] with R h hR hdist
    have hgrad := gradient_le_of_abs_le D hm hc hRic (p := p) (x := z) (half_pos hR)
      h.1 hu.contMDiffOn (fun w _ => hΔ w) (fun w hw => h.2 w (by linarith)) (by linarith)
    exact hgrad.trans_eq (by field_simp)
  have hd := (D.abs_mvfderiv_le_gradient_norm u z v).trans
    (mul_nonpos_of_nonpos_of_nonneg hz (Real.sqrt_nonneg _))
  exact abs_eq_zero.mp (le_antisymm hd (abs_nonneg _))

end KahlerRigidity.ChengYau
