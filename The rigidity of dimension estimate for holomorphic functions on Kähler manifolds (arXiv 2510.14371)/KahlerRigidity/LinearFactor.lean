import KahlerRigidity.LinearFactorCompatible

/-!
# Splitting off a line from a linear growth holomorphic function

The new factor carries the induced Riemannian metric and a compatible
complex atlas. It is complete, simply connected and has nonnegative
holomorphic bisectional curvature. The actual product equivalence and
its inverse are holomorphic and the metric splits in squares.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff

namespace KahlerRigidity.KahlerFactor

open Liu LinearFactor

universe u
variable {n : ℕ}

/-- A single nonconstant holomorphic function of linear growth gives
an actual one-line splitting with a new Kähler factor. -/
theorem split_of_linear (Y : KahlerFactor.{u} (n+1))
    {f : Y.X → ℂ} (hf : f ∈ O (n+1) Y.p 1) (hne : ∃ q, f q ≠ f Y.p) :
    Nonempty (Split Y n) := by
  let Z := {x : Y.X // f x = f Y.p}
  obtain ⟨a,hm,b,hc,hcp,hsc,S,hJ,hi,hh,hinv⟩ := LinearFactor.product Y hf hne
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2*n))) Z := a
  let _ : IsManifold (𝓡 (2*n)) ∞ Z := hm
  let _ : ChartedSpace (Fin n → ℂ) Z := b
  have : IsManifold 𝓘(ℂ, Fin n → ℂ) 1 Z := hc
  have : CompleteSpace Z := hcp
  have : SimplyConnectedSpace Z := hsc
  let D := S.metricZ.leviCivitaData
  let K := S.structureJ Y.K D hJ
  let F : KahlerFactor.{u} n := {
    X := Z
    p := ⟨Y.p,rfl⟩
    g := S.metricZ
    D := D
    K := K
    compatible := S.compatible Y.K D Y.compatible hJ hinv.fst
    complete := S.complete Y.complete
    intrinsic := S.intrinsic Y.intrinsic
    nonnegative := S.nonnegative Y.K D hJ Y.nonnegative }
  exact ⟨⟨F,S.e,hi ⟨Y.p,rfl⟩,S.metric,hh,hinv⟩⟩

/-- The order-one case of Theorem 2.5, including the full geometry
of the residual factor needed for iteration. -/
theorem split_of_order_one (Y : KahlerFactor.{u} (n+1))
    (f : holomorphicAlgebra (n+1) (X:=Y.X)) (hf : f ≠ 0)
    (ho : HasOrder Y.coords.taylor f 1)
    (he : sInf (exponents Y.p f.val) = 1) : Nonempty (Split Y n) := by
  obtain ⟨_,hz,hg,_⟩ := Y.realized_degree f hf le_rfl ho (by simpa)
  apply Y.split_of_linear (f:=f.val) ⟨f.property,hg⟩
  by_contra! hn
  exact hf (Subtype.ext (funext fun y => (hn y).trans hz))

/-- The iteration in Section 3 now needs only the production of a
linear growth function from an extremal of arbitrary order. -/
theorem splittingThrough_of_linear (n : ℕ)
    (h : ∀ r : ℕ, r+1 ≤ n → ∀ Y : KahlerFactor.{u} (r+1), Y.Extremal →
      ∃ f ∈ O (r+1) Y.p 1, ∃ q, f q ≠ f Y.p) :
    SplittingThrough.{u} n := by
  intro m r hmr hmn Y hY
  subst m
  obtain ⟨f,hf,hne⟩ := h r hmn Y hY
  exact Y.split_of_linear hf hne

end KahlerRigidity.KahlerFactor
