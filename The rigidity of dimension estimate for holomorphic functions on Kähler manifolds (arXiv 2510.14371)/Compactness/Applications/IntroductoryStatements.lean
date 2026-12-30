import Applications.ProjectiveLine
import Applications.SectionalQuestions

/-!
# The two conjectures quoted in the introduction

These definitions distinguish the background conjectures from the results
of the paper. We verify the maximal volume growth case of Conjecture 1.3
used in the introduction, and the sufficient dimension condition of §1.2.
The general conjectures are not used as premises.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT
open scoped Manifold ContDiff

namespace KahlerRigidity

open ProjectiveCharts

/-- The target is the set of complex lines in ℂ^(n+1) with the affine charts. -/
def BiholomorphicToProjective (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] : Prop :=
  ∃ e : X ≃ Space n,
    MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e ∧
    MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e.symm

namespace Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Strict positivity on pairs of nonzero tangent vectors. -/
def PositiveBisectional : Prop :=
  ∀ x (u v : TangentSpace (𝓡 m) x), u ≠ 0 → v ≠ 0 →
    0 < D.curvatureTensor x u (K.J x u) v (K.J x v)

theorem nonnegative_of_positive (hp : K.PositiveBisectional) :
    K.NonnegativeBisectional := by
  intro x u v
  by_cases hu : u = 0
  · subst u
    simp [D.curvatureTensor_zero_first]
  by_cases hv : v = 0
  · subst v
    simp [D.curvatureTensor_zero_last]
  exact (hp x u v hu hv).le

section Formulations

variable (n : ℕ) [ChartedSpace (Fin n → ℂ) X]

/-- Conjecture 1.2 (Frankel), quoted for context. -/
def FrankelStatement : Prop :=
  ConnectedSpace X → IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X → K.AtlasCompatible n →
    CompactSpace X → K.PositiveBisectional → BiholomorphicToProjective n X

/-- Conjecture 1.3 (Yau) in the noncompact setting. -/
def YauStatement : Prop :=
  ConnectedSpace X → IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X → K.AtlasCompatible n →
    MetricComplete g → (∀ x y, dist x y = (g.edist x y).toReal) →
    NoncompactSpace X → K.PositiveBisectional → BiholomorphicToSpace n X

end Formulations

variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X]

/-- The maximal volume growth case of Conjecture 1.3. -/
theorem yau_of_maximal_volume_growth [MeasurableSpace X] [BorelSpace X]
    (hv : MaximalVolumeGrowth g.volumeMeasure n) : K.YauStatement n := by
  intro hconn hman ha hc hd hnc hp
  let p := Classical.choice (inferInstance : Nonempty X)
  have hdim := K.real_dimension_of_atlas ha p
  cases m with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    let _ : Subsingleton X := point_of_dimension_zero (n:=0) rfl
    exact (not_compactSpace_iff.mpr hnc inferInstance).elim
  | succ m =>
    exact K.uniformization_of_maximal_volume_growth ha hdim hc hd
      (K.nonnegative_of_positive hp) hv

/-- Theorem 1.9 gives a sufficient one-order criterion for this statement. -/
theorem yau_of_dimension {d : ℕ} {p : X}
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) : K.YauStatement n := by
  intro hconn hman ha hc hd _ hp
  exact K.theorem_1_9 ha hc hd (K.nonnegative_of_positive hp) hsize

end Liu.ParallelComplexStructure
end KahlerRigidity
