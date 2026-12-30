import KahlerRigidity.CoverLift
import KahlerRigidity.GrowthExponentBasic

/-!
# The lifting lemma and the flat covering theorem

The nonexpansion of the projection gives the growth estimate even at
real orders. No curvature condition is needed here. The flat covering
result is stated at the dimension threshold printed in Section 3.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter MvPolynomial
open scoped Topology ContDiff Manifold

namespace KahlerRigidity

open PoincareMT Liu Liu.GrowthApproximation

namespace KahlerLift

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [PreconnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] {g : RiemannianMetric m X} {D : LeviCivitaData g}
  {K : ParallelComplexStructure D} (L : KahlerLift n K)

/-- Lemma 2.6. Invariance holds for arbitrary complex-valued functions.
Growth is preserved for holomorphic functions at the indicated integral order. -/
theorem lemma_2_6 (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (q : L.V) (d : ℕ) :
    (∀ f : X → ℂ, ∀ τ : L.V → L.V, L.proj ∘ τ = L.proj →
      f ∘ L.proj = (f ∘ L.proj) ∘ τ) ∧
    ∀ f ∈ O n (L.proj q) d, f ∘ L.proj ∈ O n q d := by
  refine ⟨fun f _ h => (lift_invariant h f).symm,fun f hf => ?_⟩
  have hh : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f := hf.1
  exact mem_growthSpace.mpr ⟨hh.comp (L.complex.mdifferentiable one_ne_zero),
    HasGrowth.pullback hf.2 rfl ((L.distance_lifting hc hd).1 q)⟩

theorem lift_realGrowth (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (q : L.V) {a : ℝ} (ha : 0 ≤ a)
    {f : X → ℂ} (hf : f ∈ realGrowth (holomorphicAlgebra n) (L.proj q) a) :
    f ∘ L.proj ∈ realGrowth (holomorphicAlgebra n) q a := by
  obtain ⟨hh,M,hM,h⟩ := hf
  have hh' : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f := hh
  refine ⟨hh'.comp (L.complex.mdifferentiable one_ne_zero),M,hM,fun y => ?_⟩
  exact (h (L.proj y)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity)
      (add_le_add le_rfl ((L.distance_lifting hc hd).1 q y)) ha) hM)

/-- Theorem 3.3 in terms of the flat cover, including dimension zero. -/
theorem theorem_3_3 (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {q : L.V} (hf : FlatAt n q) (hpos : 1 ≤ d)
    (hsize : (n+d).choose d - (n+d-1).choose (d-1) + 1 ≤
      Module.finrank ℂ (O n (L.proj q) d)) :
    SimplyConnectedSpace X ∧ FlatAt n (L.proj q) := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    let _ : Subsingleton X := point_of_dimension_zero rfl
    let E : EuclideanSpace ℂ (Fin 0) ≃ᵢ X :=
      { toFun := fun _ => L.proj q
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        isometry_toFun := fun x y => by rw [Subsingleton.elim x y,edist_self,edist_self] }
    let _ : ContractibleSpace X := E.toHomeomorph.symm.contractibleSpace
    exact ⟨inferInstance,E,rfl,mdifferentiable_const,mdifferentiable_const⟩
  apply L.flat_cover hc hd hf hn hpos
  have he : (n+d).choose d = (n+d-1).choose (d-1) + (n+d-1).choose d := by
    simpa only [Nat.sub_add_cancel hpos,show n+d-1+1=n+d by omega]
      using Nat.choose_succ_succ' (n+d-1) (d-1)
  rw [N₃,show n-1+d=n+d-1 by omega]
  omega

end KahlerLift

end KahlerRigidity
