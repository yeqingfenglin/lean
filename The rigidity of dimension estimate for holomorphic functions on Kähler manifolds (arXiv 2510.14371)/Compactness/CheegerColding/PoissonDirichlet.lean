import CheegerColding.PoissonEquation
import CheegerColding.HarmonicExistenceRegularity
import CheegerColding.HarmonicExistencePoincare
import CheegerColding.HarmonicDomain

/-!
# Smooth Poisson solutions with zero boundary values

A smooth compactly supported right hand side is extended across the
boundary. When the prescribed value is constant, the extension is
chosen using an ambient cutoff.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric Poincare.Manifold PoincareMT.LeviCivitaData.Dirichlet

variable {n : ℕ} [NeZero n] {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {Ω : Set X}

theorem exists_zero_boundary_poisson (D : LeviCivitaData g)
    (S : SmoothDomain n Ω) (hproper : (closure Ω)ᶜ.Nonempty)
    {q : X → ℝ} (hq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q) (hc : HasCompactSupport q) :
    ∃ u : X → ℝ, Continuous u ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u Ω ∧
      (∀ x ∈ Ω, D.laplacian u x = -q x) ∧ ∀ x ∉ Ω, u x = 0 := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨P,hP₀,hP⟩ := exists_test_poincare D (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure hproper
  let Q : EnergyTest D univ := ⟨q,hq,hc,subset_univ _⟩
  let J := testToL2 D univ Q
  let w := weakPoisson D Ω hP₀ hP J
  obtain ⟨F,hFc,hFs,_,_,hF,hzero⟩ := exists_continuous_correction S w hq J
    Q.memLp.coeFn_toLp (weakPoisson_spec hP₀ hP J)
  exact ⟨F,hFc,hFs,poisson_of_weak_solution S.isOpen hP₀ hP Q hFs hF,hzero⟩

theorem exists_zero_boundary_constant [SecondCountableTopology X] (D : LeviCivitaData g)
    (S : SmoothDomain n Ω) (hproper : (closure Ω)ᶜ.Nonempty) (a : ℝ) :
    ∃ u : X → ℝ, Continuous u ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u Ω ∧
      (∀ x ∈ Ω, D.laplacian u x = -a) ∧ ∀ x ∉ Ω, u x = 0 := by
  obtain ⟨χ,hχ,hχc,_,_,hone,_⟩ := exists_compact_smooth_cutoff (I := 𝓡 n)
    S.isCompact_closure isOpen_univ (subset_univ _)
  obtain ⟨u,hu,hs,hl,hz⟩ := exists_zero_boundary_poisson D S hproper
    (q := fun x => χ x * a) (hχ.mul contMDiff_const) hχc.mul_right
  refine ⟨u,hu,hs,fun x hx => ?_,hz⟩
  have he : χ x = 1 := (hone.filter_mono (nhds_le_nhdsSet (subset_closure hx))).self_of_nhds
  rw [hl x hx,he,one_mul]

end CheegerColding
