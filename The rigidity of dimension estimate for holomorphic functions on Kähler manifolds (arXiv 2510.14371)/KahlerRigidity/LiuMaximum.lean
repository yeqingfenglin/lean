import KahlerRigidity.Manifold
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The maximum principle for the nonpositive slopes in Liu's theorem

The set of maximizers on a closed ball is compact. If it missed the
metric sphere, the local maximum principle would make it open as well.
This argument does not require the metric balls to be connected or the
metric spheres to be smooth.
-/

noncomputable section
namespace KahlerRigidity.Liu

open Filter Metric
open scoped Manifold Topology

variable {X : Type*} [MetricSpace X] {n : ℕ} [ChartedSpace (Fin n → ℂ) X]

/-- A holomorphic function restricts to an analytic function on a
holomorphic disc. Only the germ of the disc at `z` matters. -/
theorem analytic_disc {f : X → ℂ} (hf : f ∈ holomorphicAlgebra n) {γ : ℂ → X} {z : ℂ}
    (hγ : ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) γ w) :
    AnalyticAt ℂ (f ∘ γ) z := by
  have h : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f := hf
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [hγ] with w hw
  exact ((h (γ w)).comp w hw).differentiableAt

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] [ProperSpace X] [PreconnectedSpace X]
  [NoncompactSpace X]

/-- The maximum modulus on a closed ball is attained on its sphere. -/
theorem exists_sphere_max (p : X) {f : X → ℂ} (hf : f ∈ holomorphicAlgebra n)
    {R : ℝ} (hR : 0 < R) :
    ∃ x, dist p x = R ∧ ∀ y, dist p y ≤ R → ‖f y‖ ≤ ‖f x‖ := by
  have hd : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f := hf
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall p R).exists_isMaxOn
    ⟨p, mem_closedBall_self hR.le⟩ hd.continuous.norm.continuousOn
  let S := closedBall p R ∩ {x | ‖f x‖ = ‖f c‖}
  have hcomp : IsCompact S :=
    (isCompact_closedBall p R).inter_right (isClosed_eq hd.continuous.norm continuous_const)
  suffices ∃ x ∈ S, dist p x = R by
    obtain ⟨x, hx, heq⟩ := this
    refine ⟨x, heq, fun y hy => ?_⟩
    rw [show ‖f x‖ = ‖f c‖ from hx.2]
    exact hmax (mem_closedBall.mpr ((dist_comm y p).trans_le hy))
  by_contra! hmiss
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have he : ‖f x‖ = ‖f c‖ := hx.2
    have hxR : dist x p < R :=
      (mem_closedBall.mp hx.1).lt_of_ne (by rw [dist_comm]; exact hmiss x hx)
    have hball := isOpen_ball.mem_nhds (mem_ball.mpr hxR)
    have hm : IsLocalMax (norm ∘ f) x := by
      filter_upwards [hball] with y hy
      exact (show ‖f y‖ ≤ ‖f c‖ from hmax (ball_subset_closedBall hy)).trans_eq he.symm
    have heq := Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax
      (I := 𝓘(ℂ, Fin n → ℂ)) (Eventually.of_forall hd) hm
    filter_upwards [hball, heq] with y hy hy'
    exact ⟨ball_subset_closedBall hy, hy'.trans he⟩
  exact hcomp.ne_univ (IsClopen.eq_univ ⟨hcomp.isClosed, hopen⟩ ⟨c, hc, rfl⟩)

/-- A sphere bound propagates to the closed ball. -/
theorem sphere_bound (p : X) (f : X → ℂ) (hf : f ∈ holomorphicAlgebra n)
    (R M : ℝ) (hR : 0 < R) (hs : ∀ y, dist p y = R → ‖f y‖ ≤ M) :
    ∀ y, dist p y ≤ R → ‖f y‖ ≤ M := by
  obtain ⟨x, hx, hmax⟩ := exists_sphere_max p hf hR
  exact fun y hy => (hmax y hy).trans (hs x hx)

/-- The outer boundary alone suffices if the affine function of log radius
has nonpositive slope. -/
theorem annulus_nonpos (p : X) {f : X → ℂ} (hf : f ∈ holomorphicAlgebra n)
    {a b r R : ℝ} (ha : 0 < a) (hb : b ≤ 0) (hr : 0 < r) (hrR : r < R)
    (hs : ∀ y, dist p y = R → ‖f y‖ ≤ a * R ^ b) :
    ∀ y, r ≤ dist p y → dist p y ≤ R → ‖f y‖ ≤ a * dist p y ^ b := by
  intro y hy hy'
  exact (sphere_bound p f hf R _ (hr.trans hrR) hs y hy').trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hr.trans_le hy) hy' hb) ha.le)

end KahlerRigidity.Liu
