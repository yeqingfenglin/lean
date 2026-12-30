import KahlerRigidity.CheegerColding.AffineRay
import PoincareLib.Geometry.Riemannian.Splitting.ParallelGradient.FlowIsometry
import PoincareLib.Geometry.Riemannian.Splitting.ParallelGradient.CompleteFlow
import PoincareLib.Geometry.Riemannian.Distance.CurvePasting

/-!
# Exact distance along parallel gradients

Vary a minimizing geodesic by flowing for a time proportional to its
parameter. The squared speed changes by a constant. Applying the resulting
upper estimate to the reverse flow proves an equality, including at cut points.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open PoincareMT PoincareMT.RiemannianMetric Set
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace KahlerRigidity

variable {n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} {f : X → ℝ}

structure ParallelTranslation (D : LeviCivitaData g) (f : X → ℝ) where
  flow : ℝ → X → X
  zero : ∀ x, flow 0 x = x
  add : ∀ s t x, flow (s + t) x = flow s (flow t x)
  time : ∀ t x, f (flow t x) = f x + t
  curve : ∀ x, IsMIntegralCurve (fun t => flow t x) (D.gradient f)
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun z : ℝ × X => flow z.1 z.2)
  potential : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f
  unit : HasUnitGradient D f
  parallel : HasZeroHessian D f

namespace ParallelTranslation

omit [ConnectedSpace X] in
theorem exists_of_parallel (hc : MetricComplete g)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hu : HasUnitGradient D f)
    (hz : HasZeroHessian D f) : Nonempty (ParallelTranslation D f) := by
  obtain ⟨Φ,h0,hΦ,hgeo,_,ha,ht⟩ := exists_complete_gradientFlow hc hf hu hz
  exact ⟨⟨Φ,h0,ha,ht,hΦ,contMDiff_gradientFlow hf h0 hΦ hgeo,hf,hu,hz⟩⟩

variable (T : ParallelTranslation D f)

omit [ConnectedSpace X] in
/-- The metric of the time-dependent flow on a single vector. -/
private theorem flow_norm (t : ℝ) (x : X) (a : ℝ) (v : TangentSpace (𝓡 n) x) :
    let F := fun z : ℝ × X => T.flow z.1 z.2
    let w := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) F (t,x) (a,v)
    g.inner (T.flow t x) w w =
      g.inner x v v + 2 * a * mvfderiv (𝓡 n) f x v + a^2 := by
  intro F w
  let A := mfderiv (𝓡 n) (𝓡 n) (T.flow t) x
  let U := D.gradient f (T.flow t x)
  have hw : w = a • U + A v := by
    unfold w
    rw [mfderiv_prod_eq_add_apply (T.smooth.mdifferentiable (by simp) (t,x))]
    have ht := (T.curve x t).mfderiv
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => T.flow s x) t =
      (1 : ℝ →L[ℝ] ℝ).smulRight U at ht
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => T.flow s x) t a + A v = _
    rw [ht]
    rfl
  have hv : g.inner (T.flow t x) (A v) (A v) = g.inner x v v :=
    gradientFlow_preserves_metric T.potential T.parallel T.smooth T.curve T.zero t x v v
  have hc : g.inner (T.flow t x) U (A v) = mvfderiv (𝓡 n) f x v := by
    have hs : ContMDiff (𝓡 n) (𝓡 n) ∞ (T.flow t) :=
      T.smooth.comp (contMDiff_const.prodMk contMDiff_id)
    have he : f ∘ T.flow t = fun y => f y + t := funext (T.time t)
    have h := mvfderiv_comp x ((T.potential _).mdifferentiableAt (by simp))
      ((hs _).mdifferentiableAt (by simp))
    rw [he] at h
    have hh : mvfderiv (𝓡 n) (fun y => f y + t) x = mvfderiv (𝓡 n) f x := by
      change mvfderiv (𝓡 n) (f + fun _ => t) x = _
      rw [mvfderiv_add ((T.potential x).mdifferentiableAt (by simp))
        (mdifferentiableAt_const (c := t)), mvfderiv_const, add_zero]
    rw [hh] at h
    unfold U
    rw [D.inner_gradient]
    exact (congrArg (fun L => L v) h).symm
  rw [hw]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
  rw [hv, g.symm (T.flow t x) (A v) U, hc, show g.inner (T.flow t x) U U = 1 from T.unit _]
  ring

/-- Join two points by a complete geodesic of the correct speed. -/
private theorem minimizing_line (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (x y : X) :
    ∃ γ : ℝ → X, g.IsGeodesicOn γ univ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ u, g.inner (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1) = dist x y ^ 2 := by
  obtain ⟨ε, hε, η, hη, h₀, h₁, hmin⟩ :=
    g.exists_minimizing_geodesic_of_metricComplete hc x y
  let v := deriv (fun t => extChartAt (𝓡 n) x (η t)) 0
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have hv : HasDerivAt (fun t => extChartAt (𝓡 n) x (η t)) v 0 :=
    (hη.hasDerivAt_chart_at h0 x
      (by simpa only [h₀] using mem_extChartAt_source x)).1
  have hseg : g.IsGeodesicOn η (Icc (0 : ℝ) 1) := by
    intro t ht
    exact hη t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hvd : g.tangentNorm x v = dist x y := by
    rw [hd, ← hη.initial_tangentNorm_eq_of_edist_segment hε h₀ hv hmin]
    exact (ENNReal.toReal_ofReal (show 0 ≤ g.tangentNorm x v from Real.sqrt_nonneg _)).symm
  obtain ⟨hγ,hx,_⟩ := g.globalGeodesic_spec hc x v
  refine ⟨_,hγ,hx,(g.globalExponential_eq_endpoint hc x v hseg h₀ hv).trans h₁,fun u => ?_⟩
  have hspeed := isOpen_univ.is_const_of_deriv_eq_zero
    (convex_univ : Convex ℝ (univ : Set ℝ)).isPreconnected
    (fun t _ => (hγ.hasDerivAt_tangentNorm_zero (mem_univ t)).differentiableAt
      |>.differentiableWithinAt)
    (fun t _ => (hγ.hasDerivAt_tangentNorm_zero (mem_univ t)).deriv)
    (mem_univ u) (mem_univ 0)
  rw [g.mfderiv_globalGeodesic_zero, hx, hvd] at hspeed
  rw [← hspeed]
  exact (Real.sq_sqrt (by
    by_cases hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (g.globalGeodesic hc x v) u 1 = 0
    · simp [hz]
    exact (g.pos _ _ hz).le)).symm

/-- Vary a minimizing geodesic by the parallel flow. -/
theorem dist_sq_le (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (x y : X) (a : ℝ) :
    dist x (T.flow a y)^2 ≤ dist x y^2 + 2*a*(f y - f x) + a^2 := by
  obtain ⟨γ,hγ,h0,h1,hv⟩ := minimizing_line hc hd x y
  have hs := contMDiff_global_geodesic hγ
  have hdf (u : ℝ) : mvfderiv (𝓡 n) f (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1) =
      f y - f x := by
    have he := congrArg (fun L => L 1) (mfderiv_comp u
      ((T.potential (γ u)).mdifferentiableAt (by simp)) ((hs u).mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at he
    have h : f y = f x + deriv (f ∘ γ) 0 := by
      simpa only [h0,h1,one_mul] using comp_geodesic_eq_affine T.potential T.parallel hγ 1
    rw [h, add_sub_cancel_left, ← deriv_comp_geodesic_eq_initial T.potential T.parallel hγ u]
    exact he.symm
  let L := fun u : ℝ => a*u
  let c := fun u : ℝ => (L u,γ u)
  let F := fun z : ℝ × X => T.flow z.1 z.2
  have hl : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ L :=
    contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_id)
  have hcs := hl.prodMk hs
  let b := dist x y^2 + 2*a*(f y - f x) + a^2
  have he (u : ℝ) :
      let w := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (F ∘ c) u 1
      g.inner ((F ∘ c) u) w w = b := by
    have hdL : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) L u 1 = a := by
      rw [mfderiv_eq_fderiv]
      exact (show deriv L u = a by simpa only [mul_one,id_eq,L] using! ((hasDerivAt_id u).const_mul a).deriv)
    have hcomp := mfderiv_comp u (T.smooth.mdifferentiable (by simp) (c u))
      (hcs.mdifferentiable (by simp) u)
    have hw : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) c u 1 =
        (a,mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1) := by
      unfold c
      rw [mfderiv_prodMk (hl.mdifferentiable (by simp) u) (hs.mdifferentiable (by simp) u)]
      exact Prod.ext hdL rfl
    dsimp only
    have ht := congrArg (fun L => L 1) hcomp
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (F ∘ c) u 1 =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) F (c u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) c u 1) at ht
    rw [hw] at ht
    rw [ht]
    have hh := T.flow_norm (L u) (γ u) a (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1)
    dsimp only at hh
    rw [hv, hdf] at hh
    exact hh
  have hb : 0 ≤ b := by
    rw [← he 0]
    by_cases hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (F ∘ c) 0 1 = 0
    · rw [hz, map_zero]
    exact (g.pos _ _ hz).le
  have hspeed (u : ℝ) (_ : u ∈ Icc (0 : ℝ) 1) :
      g.tangentNorm ((F ∘ c) u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (F ∘ c) u 1) ≤ Real.sqrt b :=
    (congrArg Real.sqrt (he u)).le
  have hh := g.edist_le_of_speed_le_on_Icc isOpen_univ
    (T.smooth.comp hcs).contMDiffOn zero_le_one (subset_univ _) hspeed
  change g.edist (T.flow (a*0) (γ 0)) (T.flow (a*1) (γ 1)) ≤ _ at hh
  rw [mul_zero,mul_one,T.zero,h0,h1,sub_zero,mul_one] at hh
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [← hd, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hle
  exact (pow_le_pow_left₀ dist_nonneg hle 2).trans_eq (Real.sq_sqrt hb)

/-- There is no cut-locus error in the distance formula. -/
theorem dist_sq (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (x y : X) (a : ℝ) :
    dist x (T.flow a y)^2 = dist x y^2 + 2*a*(f y - f x) + a^2 := by
  refine le_antisymm (T.dist_sq_le hc hd x y a) ?_
  have h := T.dist_sq_le hc hd x (T.flow a y) (-a)
  rw [← T.add,neg_add_cancel,T.zero,T.time] at h
  linarith only [h]

omit [ConnectedSpace X] in
/-- Potentials orthogonal to the translating gradient are constant on
its flow lines. -/
theorem preserves {u : X → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (h : ∀ x, g.inner x (D.gradient u x) (D.gradient f x) = 0)
    (x : X) (t : ℝ) : u (T.flow t x) = u x := by
  let γ := fun s => T.flow s x
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ :=
    T.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hD (s : ℝ) : deriv (u ∘ γ) s = 0 := by
    have he := congrArg (fun L => L 1) (mfderiv_comp s
      ((hu (γ s)).mdifferentiableAt (by simp)) ((hγ s).mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at he
    have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1 = D.gradient f (γ s) := by
      unfold γ
      rw [(T.curve x s).mfderiv]
      exact one_smul ℝ _
    change deriv (u ∘ γ) s =
      mvfderiv (𝓡 n) u (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) at he
    rw [he, hv, ← D.inner_gradient, h]
  have hsm : Differentiable ℝ (u ∘ γ) :=
    (contMDiff_iff_contDiff.mp (hu.comp hγ)).differentiable (by simp)
  simpa only [Function.comp_apply, γ, T.zero] using is_const_of_deriv_eq_zero hsm hD t 0

end ParallelTranslation
end KahlerRigidity
