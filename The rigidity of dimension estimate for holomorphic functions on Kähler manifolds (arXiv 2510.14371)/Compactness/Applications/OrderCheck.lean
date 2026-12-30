import KahlerRigidity

/-!
Independent checks for Definitions 2.1 and 2.2. The main use in the
paper only needs nonzero functions of polynomial growth. The analytic
argument here also treats an arbitrary nonzero holomorphic function
on a connected manifold. The zero germ has no largest vanishing order.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Filter Set PoincareMT KahlerRigidity KahlerRigidity.Liu
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.PaperSupplement

section Analytic

variable {n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {p : X} (c : AnalyticCoordinates (Fin n) (holomorphicAlgebra n) p)

/-- The local Taylor model detects all nonzero global holomorphic
functions. No curvature, growth or completeness assumption occurs. -/
theorem taylor_separates (f : holomorphicAlgebra n (X:=X)) (hne : f ≠ 0) :
    ∃ b, c.taylor b f ≠ 0 := by
  have hsome : ∃ x, f.val x ≠ 0 := by
    by_contra! hf
    exact hne (Subtype.ext (funext hf))
  have dense := KahlerRigidity.CheegerColding.GrowthFieldGenerators.nonzero_dense
    (n:=n) f.property hsome
  by_contra! h
  have hall (j : ℕ) : iteratedFDeriv ℂ j (f.val ∘ c.param) 0 = 0 :=
    (c.taylor_weight_iff f j).mp (fun b _ => h b)
  have hv : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), (f.val ∘ c.param) z = 0 := by
    obtain ⟨P,r,hP⟩ := c.analytic f
    filter_upwards [hP.eventually_hasSum_sub] with z hz
    have hzero (j : ℕ) : P j (fun _ => z - 0) = 0 := by
      have hi := hP.iteratedFDeriv_eq_sum_of_completeSpace (n:=j) (fun _ => z - 0)
      rw [hall] at hi
      simp only [zero_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    simp only [hzero] at hz
    exact hz.unique hasSum_zero
  obtain ⟨C,_,hC⟩ := c.control
  have hcoord : Tendsto c.coord (𝓝 p) (𝓝 0) := by
    apply squeeze_zero_norm' hC
    simpa using (((continuous_const (y:=p)).dist continuous_id).tendsto p).const_mul C
  have hloc : ∀ᶠ y in 𝓝 p, f.val y = 0 := by
    filter_upwards [c.inverse, hcoord.eventually hv] with y hy he
    rwa [Function.comp_apply,hy] at he
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp (dense p) _ hloc
  exact hy' hy

theorem finite_vanishing_order (f : holomorphicAlgebra n (X:=X)) (hne : f ≠ 0) :
    HasOrder c.taylor f (c.vanishingOrder f) := by
  classical
  obtain ⟨b,hb⟩ := taylor_separates c f hne
  have h : ∃ j : ℕ, ∃ a, weight a = j ∧ c.taylor a f ≠ 0 := ⟨_,b,rfl,hb⟩
  have hmin : HasOrder c.taylor f (Nat.find h) := by
    refine ⟨fun a ha => ?_,Nat.find_spec h⟩
    by_contra he
    exact ha.not_ge (Nat.find_min' h ⟨a,rfl,he⟩)
  rwa [c.vanishingOrder_eq hmin]

end Analytic

section Covariant

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- The maximum in Definition 2.1 exists exactly when f is nonzero. -/
theorem maximum_iff_nonzero (ha : K.AtlasCompatible n)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (p : X) (f : holomorphicAlgebra n (X:=X)) :
    IsGreatest {j : ℕ | CovariantVanishing D p f.val j} (covariantOrder D p f.val) ↔
      f ≠ 0 := by
  have hdims := K.real_dimension_of_atlas ha p
  rw [← K.hasOrder_iff_covariant ha hdims hd p f,K.covariantOrder_eq ha hdims hd p f]
  refine ⟨fun h h0 => ?_,finite_vanishing_order _ _⟩
  obtain ⟨a,_,ha'⟩ := h.2
  exact ha' (by rw [h0,map_zero])

end Covariant

/-- The covering invariance in Lemma 2.6(i) works for any codomain. -/
theorem lift_invariant_any_codomain {X Y A : Type*} {π : X → Y} {τ : X → X}
    (h : π ∘ τ = π) (f : Y → A) : f ∘ π = (f ∘ π) ∘ τ := by
  rw [Function.comp_assoc,h]

end KahlerRigidity.PaperSupplement
