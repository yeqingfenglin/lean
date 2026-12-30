import KahlerRigidity.UniformEulerFinite
import KahlerRigidity.UniformEulerLocal
import KahlerRigidity.UniformEulerStable
import KahlerRigidity.LiuApplications
import KahlerRigidity.UniformDynamics

/-!
# Global Euler derivations from estimates on large balls

A single operator preserves every integer growth space and satisfies
the product rule on their union. Its spectrum modulo constants has
positive real part up to any prescribed growth order. No convergence of
the original vector fields or of the associated operators is required.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open PoincareMT
open scoped Manifold ContDiff

namespace KahlerRigidity.Liu.ParallelComplexStructure

open CheegerColding GrowthApproximation UniformEuler UniformDerivation

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/-- Assemble a globally defined growth-preserving derivation with
positive spectrum on the prescribed truncation modulo constants. -/
theorem euler_of_local
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (h : LocalEuler m n p) (e : ℕ) :
    ∃ L, Preserving n p L ∧ Positive (holomorphicAlgebra n) p e L := by
  by_cases hX : CompactSpace X
  · refine ⟨0,⟨fun k _ _ => (O n p k).zero_mem,by intro f _ g _; simp⟩,?_⟩
    rintro μ f hf ⟨a,b,hab⟩ _
    have hf' : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f := hf.1
    obtain ⟨c,he⟩ := hf'.exists_eq_const_of_compactSpace
    exact (hab ((congrFun he a).trans (congrFun he b).symm)).elim
  let _ : NoncompactSpace X := not_compactSpace_iff.mp hX
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨ht,hg⟩ := K.estimates ha (by omega) hc hd hb
  have hcont : ∀ f ∈ holomorphicAlgebra n (X:=X), Continuous f :=
    fun _ hf => MDifferentiable.continuous hf
  refine preserving_of_finite (fun k => finite_growth hg ht hcont p k) (fun k => ?_) e
  obtain ⟨S⟩ := growth_splitting hg ht hcont p k
  exact positive_truncation hg ht hcont
    (fun hF hl => KahlerRigidity.AtlasInverse.holomorphic_of_limit hF hl)
    (approximate_of_local K ha (ht p) h S)

/-- The final algebraic and dynamical implications for Theorem 1.9.
Only the simultaneous approximation by Euler fields and one proper
polynomial-growth family are needed beyond the geometric hypotheses. -/
theorem uniformization_of_control_euler
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hctrl : K.JetControl n p)
    (hEuler : LocalEuler m n p)
    (hproper : ∃ (e k : ℕ) (F : X → Fin k → ℂ),
      (∀ j, (fun x => F x j) ∈ O n p e) ∧ IsProperMap F) :
    BiholomorphicToSpace n X := by
  obtain ⟨e,hprop⟩ := hproper
  obtain ⟨L,hL,hpos⟩ := K.euler_of_local ha hdim hc hd hb hEuler e
  obtain ⟨E,w,hh,hV,hspan,hP⟩ :=
    K.real_weight_family_of_control ha hdim hc hd hb hctrl L hL hpos hprop
  exact K.uniformization_of_control_eigenfunctions ha hdim hc hd hb hctrl E w hh hV hspan hP

theorem uniformization_of_local_euler {d : ℕ}
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d))
    (hEuler : LocalEuler m n p)
    (hproper : ∃ (e k : ℕ) (F : X → Fin k → ℂ),
      (∀ j, (fun x => F x j) ∈ O n p e) ∧ IsProperMap F) :
    BiholomorphicToSpace n X :=
  K.uniformization_of_control_euler ha hdim hc hd hb
    (K.jet_control_of_threshold ha hdim hc hd hb hsize) hEuler hproper

end KahlerRigidity.Liu.ParallelComplexStructure
