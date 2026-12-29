import CheegerColding.HarmonicExistenceRegularity
import CheegerColding.HarmonicExistencePoincare
import CheegerColding.HarmonicDomain
import CheegerColding.HarmonicDomainApprox
import PoincareLib.Geometry.Riemannian.Coordinates.Harmonic.Classical

/-!
# Harmonic replacement with prescribed smooth boundary data

The weak Dirichlet problem gives a correction with zero trace. Boundary
regularity turns this trace condition into pointwise equality. Uniform
approximation of continuous boundary data then gives a harmonic function
with any prescribed positive tolerance, on a fixed smooth domain.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12

open Set MeasureTheory Metric PoincareMT PoincareMT.LeviCivitaData.Dirichlet
open scoped Manifold ContDiff Topology

namespace CheegerColding

section SmoothData

variable {n : ℕ} [NeZero n] {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X}

/-- On a smooth domain with proper closure, any compactly supported smooth
function has a harmonic replacement that agrees with it everywhere outside
the domain, including at each boundary point. -/
theorem exists_harmonic_smooth_data (D : LeviCivitaData g)
    {U : Set X} (S : Poincare.Manifold.SmoothDomain n U) (hproper : (closure U)ᶜ.Nonempty)
    (f : X → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    ∃ h : X → ℝ, Continuous h ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ h U ∧
      (∀ x ∈ U, D.laplacian h x = 0) ∧ ∀ x ∉ U, h x = f x := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨P, hP₀, hP⟩ := exists_test_poincare D (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure hproper
  let q : EnergyTest D univ := ⟨f, hf, hfc, subset_univ _⟩
  let w := weakPoisson D U hP₀ hP q.laplacianLp
  obtain ⟨F, hFc, hFs, _, _, hF, hzero⟩ :=
    exists_continuous_correction S w (D.contMDiff_laplacian q.smooth) q.laplacianLp
      q.laplacianLp_ae (weakPoisson_spec hP₀ hP q.laplacianLp)
  have hs : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => f x + F x) U :=
    hf.contMDiffOn.add hFs
  refine ⟨_, hf.continuous.add hFc, hs, ?_, ?_⟩
  · apply laplacian_eq_zero_of_smooth_weakHarmonicReplacement S.isOpen
      (testToL2 D univ q) w (weakPoisson_isWeakHarmonicReplacement hP₀ hP q) hs
    filter_upwards [hF, ae_restrict_of_ae (Lp.coeFn_add (testToL2 D univ q) (toL2 D U w)),
      ae_restrict_of_ae q.memLp.coeFn_toLp] with x hx hadd hq
    rw [hadd, Pi.add_apply, show (testToL2 D univ q) x = f x from hq, hx]
  · intro x hx
    simp [hzero x hx]

end SmoothData

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [ProperSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [IsManifold (𝓡 (m + 1)) ∞ X]
  {g : RiemannianMetric (m + 1) X}

/-- A fixed smooth domain admits harmonic approximations with arbitrarily
small uniform boundary error for every continuous ambient datum. -/
theorem exists_harmonic_domain_approx (D : LeviCivitaData g)
    {U : Set X} (S : Poincare.Manifold.SmoothDomain (m + 1) U)
    (hproper : (closure U)ᶜ.Nonempty)
    (f : X → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : X → ℝ, Continuous h ∧ ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ h U ∧
      (∀ x ∈ U, D.laplacian h x = 0) ∧ ∀ x ∈ frontier U, |h x - f x| ≤ ε := by
  obtain ⟨F, hF, hc, he⟩ := exists_smooth_approx (m := m) S.isCompact_closure f hf ε hε
  obtain ⟨h, hcont, hsm, hh, hval⟩ := exists_harmonic_smooth_data D S hproper F hF hc
  refine ⟨h, hcont, hsm, hh, ?_⟩
  intro x hx
  rw [frontier, S.isOpen.interior_eq] at hx
  rw [hval x hx.2]
  exact he x hx.1

/-- A ball with a point strictly beyond its radius contains a smooth
domain covering the concentric half ball, on which one can solve the
harmonic replacement problem up to arbitrary uniform boundary error. -/
theorem exists_harmonic_approx (D : LeviCivitaData g)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {o p : X} {R : ℝ} (hR : 0 < R) (hp : R < dist p o)
    (f : X → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ closedBall o (R / 2) ⊆ U ∧ closure U ⊆ ball o R ∧
      ∃ h : X → ℝ, Continuous h ∧ ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ h U ∧
        (∀ x ∈ U, D.laplacian h x = 0) ∧ ∀ x ∈ frontier U, |h x - f x| ≤ ε := by
  obtain ⟨U, ⟨S⟩, hinner, houter⟩ := exists_harmonic_domain hc hd hR hp
  have hproper : (closure U)ᶜ.Nonempty :=
    ⟨p, fun hy => hp.not_ge (mem_ball.mp (houter hy)).le⟩
  exact ⟨U, S.isOpen, hinner, houter, exists_harmonic_domain_approx D S hproper f hf ε hε⟩

end CheegerColding
