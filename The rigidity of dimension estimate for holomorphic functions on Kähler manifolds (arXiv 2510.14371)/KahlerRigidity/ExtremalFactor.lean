import KahlerRigidity.CoverLift
import KahlerRigidity.HolomorphicFlowSplitting

/-!
# Realization of the extremal order and the linear factor

The equality between the order and the infimum of the growth exponents
implies that this infimum is attained. In order one the actual zero fiber
is a complete simply connected metric factor, and the extremal function
itself, up to a constant multiple, is the complex coordinate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open PoincareMT PoincareMT.RiemannianMetric Set
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace KahlerRigidity

namespace ParallelTranslation

variable {Y X : Type*} [MetricSpace Y] [MetricSpace X]

/-- The metric on the product in Lean uses the maximum. The
Pythagorean formula gives explicit bounds in both directions. -/
theorem product_homeomorph (e : (Y × ℂ) ≃ X)
    (he : ∀ y z u v, dist (e (y,u)) (e (z,v))^2 = dist y z^2 + dist u v^2) :
    ∃ E : (Y × ℂ) ≃ₜ X, E.toEquiv = e ∧ LipschitzWith 2 E ∧ LipschitzWith 1 E.symm := by
  have h₁ : LipschitzWith 2 e := by
    rw [lipschitzWith_iff_dist_le_mul]
    rintro ⟨y,u⟩ ⟨z,v⟩
    simp only [Prod.dist_eq, NNReal.coe_ofNat]
    apply le_trans (b := dist y z + dist u v)
    · nlinarith [he y z u v,dist_nonneg (x := y) (y := z),
        dist_nonneg (x := u) (y := v)]
    linarith [le_max_left (dist y z) (dist u v),le_max_right (dist y z) (dist u v)]
  have h₂ : LipschitzWith 1 e.symm := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    obtain ⟨⟨y,u⟩,rfl⟩ := e.surjective a
    obtain ⟨⟨z,v⟩,rfl⟩ := e.surjective b
    simp only [e.symm_apply_apply,Prod.dist_eq,NNReal.coe_one,one_mul]
    apply max_le <;> nlinarith [he y z u v,sq_nonneg (dist u v),sq_nonneg (dist y z),
      dist_nonneg (x := e (y,u)) (y := e (z,v))]
  exact ⟨⟨e,h₁.continuous,h₂.continuous⟩,rfl,h₁,h₂⟩

theorem simply_connected_fiber [SimplyConnectedSpace X] (e : (Y × ℂ) ≃ₜ X) :
    SimplyConnectedSpace Y := by
  let h := (ContinuousMap.HomotopyEquiv.refl Y).prodCongr
    (ContractibleSpace.hequiv PUnit.{1} ℂ).some
  exact ((Homeomorph.prodPUnit Y).symm.toHomotopyEquiv.trans
    (h.trans e.toHomotopyEquiv)).simplyConnectedSpace

end ParallelTranslation

namespace KahlerFactor

open Liu

variable {n j : ℕ}

/-- The endpoint degree is attained for the functions in the splitting
hypothesis, even when degree is defined by an infimum over real orders. -/
theorem realized_degree (Y : KahlerFactor n)
    (f : holomorphicAlgebra n (X := Y.X)) (hf : f ≠ 0) (hj : 1 ≤ j)
    (ho : HasOrder Y.coords.taylor f j)
    (he : sInf (exponents Y.p f.val) = (j : ℝ)) :
    NoncompactSpace Y.X ∧ f.val Y.p = 0 ∧ HasGrowth Y.p j f.val ∧
      0 < maxModulus Y.p f.val 1 ∧
      ∀ r : ℝ, 0 < r → maxModulus Y.p f.val r = maxModulus Y.p f.val 1 * r ^ j := by
  have hnon : (exponents Y.p f.val).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty] at he
    exact (show 0 < (j : ℝ) by positivity).ne he
  have hz : f.val Y.p = 0 := by
    obtain ⟨M,_,hM⟩ := Y.coords.vanishing_bound (k := 1) f
      (fun b h => ho.1 b (h.trans_le hj))
    exact norm_le_zero_iff.mp (by simpa using hM.self_of_nhds)
  have hf' : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f.val := f.property
  let hnc : NoncompactSpace Y.X := by
    apply not_compactSpace_iff.mp
    intro h
    exact hf (Subtype.ext (funext fun y => (hf'.apply_eq_of_compactSpace y Y.p).trans hz))
  let : ProperSpace Y.X := proper_of_complete Y.complete Y.intrinsic
  have hne : f.val ≠ 0 := fun h => hf (Subtype.ext h)
  have ht := Y.K.threeCircle Y.compatible Y.complete Y.intrinsic
    (fun x v _ => Y.K.sectional_nonneg Y.nonnegative x v) Y.p
  have hom (r : ℝ) (hr : 0 < r) :=
    extremal_maxModulus Y.coords ht f hf'.continuous hne ho hnon he hr
  have hp := maxModulus_pos ht f.property hf'.continuous hne zero_lt_one
  refine ⟨hnc,hz,⟨_,hp.le,fun y => ?_⟩,hp,hom⟩
  have hdist : 0 < 1 + dist Y.p y := by positivity
  exact ((maxModulus_spec Y.p hf'.continuous hdist).2 y (by linarith)).trans_eq (hom _ hdist)


/-- In order one the entire splitting in the category of metric
spaces follows from the original hypotheses. The level set has the
induced distance and is complete and simply connected. -/
theorem linear_extremal_factor (Y : KahlerFactor (n+1))
    (f : holomorphicAlgebra (n+1) (X := Y.X)) (hf : f ≠ 0)
    (ho : HasOrder Y.coords.taylor f 1)
    (he : sInf (exponents Y.p f.val) = 1) :
    let Z := {x : Y.X // f.val x = 0}
    CompleteSpace Z ∧ SimplyConnectedSpace Z ∧
      ∃ c : ℝ, 0 < c ∧ ∃ e : (Z × ℂ) ≃ₜ Y.X,
        (∀ x, e (x,0) = x.val) ∧
        (∀ x z, (c : ℂ) * f.val (e (x,z)) = z) ∧
        (∀ x, MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ, Fin (n+1) → ℂ) (fun z => e (x,z))) ∧
        ∀ x y z w, dist (e (x,z)) (e (y,w))^2 = dist x y^2 + dist z w^2 := by
  obtain ⟨hnc,hz,hg,_⟩ := Y.realized_degree f hf le_rfl ho (by simpa)
  let : ProperSpace Y.X := proper_of_complete Y.complete Y.intrinsic
  have hne : ∃ q, f.val q ≠ f.val Y.p := by
    by_contra! h
    exact hf (Subtype.ext (funext fun y => (h y).trans hz))
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2*n+1+1))) Y.X := Y.realCharts
  let _ : IsManifold (𝓡 (2*n+1+1)) ∞ Y.X := Y.smooth
  obtain ⟨c,hc,e,h₀,h₁,h₂,h₃,_⟩ := Y.K.linear_holomorphic_splitting (m := 2*n+1)
    Y.compatible rfl Y.complete Y.intrinsic Y.nonnegative
    (show f.val ∈ O (n+1) Y.p 1 from ⟨f.property,hg⟩) hne
  obtain ⟨E,hE,_⟩ := ParallelTranslation.product_homeomorph e h₂
  subst e
  have hsc := ParallelTranslation.simply_connected_fiber E
  have hf' : MDifferentiable 𝓘(ℂ, Fin (n+1) → ℂ) 𝓘(ℂ,ℂ) f.val := f.property
  have hcl : IsClosed {x | f.val x = 0} := isClosed_eq hf'.continuous continuous_const
  refine ⟨hcl.completeSpace_coe,?_,?_⟩
  · rw [hz] at hsc
    exact hsc
  have hs : ∃ e' : ({x : Y.X // f.val x = f.val Y.p} × ℂ) ≃ₜ Y.X,
        (∀ x, e' (x,0) = x.val) ∧
        (∀ x z, (c : ℂ) * (f.val (e' (x,z)) - f.val Y.p) = z) ∧
        (∀ x, MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ, Fin (n+1) → ℂ) (fun z => e' (x,z))) ∧
        ∀ x y z w, dist (e' (x,z)) (e' (y,w))^2 = dist x y^2 + dist z w^2 :=
    ⟨E,h₀,h₁,h₃,h₂⟩
  rw [hz] at hs
  exact ⟨c,hc,by simpa only [sub_zero] using hs⟩

end KahlerFactor
end KahlerRigidity
