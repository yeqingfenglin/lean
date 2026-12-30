import KahlerRigidity.Thresholds

/-!
# Prescribing a peak using only the three-circle inequality

At maximal dimension a homogeneous polynomial can be prescribed as
the full Taylor jet of order d. The resulting extremal saturates its
power bound on every sphere. No Ricci curvature estimate is used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open PoincareMT Filter MvPolynomial
open scoped Topology Manifold ContDiff

namespace KahlerRigidity.Liu

open KahlerRigidity.CheegerColding

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {p q : X}

omit [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem jet_surjective_of_threeCircle
    (c : AnalyticCoordinates (Fin n) (holomorphicAlgebra n) q)
    (ht : ThreeCircle q (holomorphicAlgebra n))
    (hsize : Module.finrank ℂ (O n p d) = N₁ n d) :
    Function.Surjective (c.jet d) := by
  let : Module.Finite ℂ (growthSpace (holomorphicAlgebra n) q d) :=
    (c.orderBound ht).finite d
  let : Finite {b : Fin n →₀ ℕ // weight b ≤ d} :=
    (Finsupp.finite_of_degree_le (σ := Fin n) d).to_subtype
  let := Fintype.ofFinite {b : Fin n →₀ ℕ // weight b ≤ d}
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (c.jet_injective ht d)
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    count_monomials,Fintype.card_fin, growthSpace_center_eq _ q p]
  exact hsize

theorem power_bound_of_prescribed_term [ProperSpace X] [NoncompactSpace X]
    (c : AnalyticCoordinates (Fin n) (holomorphicAlgebra n) q)
    (ht : ThreeCircle q (holomorphicAlgebra n))
    (hpos : 1 ≤ d) (hsize : Module.finrank ℂ (O n p d) = N₁ n d)
    (P : MvPolynomial (Fin n) ℂ) (hP : P.IsHomogeneous d) (hne : P ≠ 0) :
    ∃ (f : holomorphicAlgebra n (X := X)) (M : ℝ),
      HasOrder c.taylor f d ∧ c.term d f = P ∧ 0 < M ∧
      (∀ x, ‖f.val x‖ ≤ M * dist q x ^ d) ∧
      ∀ r : ℝ, 0 < r → ∃ x, dist q x = r ∧ ‖f.val x‖ = M * r ^ d := by
  obtain ⟨a,he⟩ := jet_surjective_of_threeCircle c ht hsize (fun b => coeff b.val P)
  let f : holomorphicAlgebra n (X := X) := ⟨a.val,a.property.1⟩
  have hj (b : Fin n →₀ ℕ) (hb : weight b ≤ d) :
      c.taylor b f = coeff b P := congrFun he ⟨b,hb⟩
  have hp : c.term d f = P := by
    ext b
    by_cases h : weight b = d
    · have h' := hj b h.le
      change coeff b (c.term (weight b) f) = coeff b P at h'
      rwa [h] at h'
    exact ((c.homogeneous f d).coeff_eq_zero h).trans (hP.coeff_eq_zero h).symm
  have hf : f ≠ 0 := fun h => hne (hp.symm.trans (by rw [h,map_zero]))
  have hv (b : Fin n →₀ ℕ) (hb : weight b < d) : c.taylor b f = 0 :=
    (hj b hb.le).trans (hP.coeff_eq_zero hb.ne)
  obtain ⟨ho,he'⟩ := extremal_of_lower_vanishing (d := d)
    (c.orderBound ht) f hf a.property.2 hv
  have hz : f.val q = 0 := by
    obtain ⟨M,_,hM⟩ := c.vanishing_bound (k := 1) f (fun b h => hv b (h.trans_le hpos))
    exact norm_le_zero_iff.mp (by simpa using hM.self_of_nhds)
  have hc : Continuous f.val := MDifferentiable.continuous
    (show MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f.val from f.property)
  have hf' : f.val ≠ 0 := fun h => hf (Subtype.ext h)
  have hg : HasGrowth q d f.val := a.property.2
  have hom (r : ℝ) (hr : 0 < r) :=
    extremal_maxModulus c ht f hc hf' ho ⟨_,hg.mem_exponents⟩ he' hr
  refine ⟨f,maxModulus q f.val 1,ho,hp,
    maxModulus_pos ht f.property hc hf' zero_lt_one,?_,?_⟩
  · intro x
    rcases eq_or_ne q x with rfl|hx
    · simp [hz,zero_pow (show d ≠ 0 by omega)]
    have hdist := dist_pos.mpr hx
    exact ((maxModulus_spec q hc hdist).2 x le_rfl).trans_eq (hom _ hdist)
  · intro r hr
    obtain ⟨x,hx,heq⟩ := maxModulus_sphere q f.property hr
    exact ⟨x,hx,heq.symm.trans (hom _ hr)⟩

end KahlerRigidity.Liu
