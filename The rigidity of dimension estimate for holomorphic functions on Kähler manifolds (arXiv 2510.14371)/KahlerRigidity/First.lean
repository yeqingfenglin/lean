import KahlerRigidity.FlatCover
import KahlerRigidity.Product

/-!
# First rigidity, conditional on the geometric inputs

The multiplicity theorem implies finite dimensionality. The pullback is
injective, so splitting can be iterated on the cover. The quotient metric
and local injectivity imply the local estimates used by the analytic deck
argument. The final isometry is then obtained from the singleton fibres.
-/

noncomputable section
open scoped Topology NNReal
namespace KahlerRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {n d : ℕ}

/-- The Taylor estimate bounds the dimension without assuming in advance
that the growth space has finite dimension. -/
theorem OrderBound.finite {B : Subalgebra ℂ (X → ℂ)} {q : X}
    {T : (Fin n →₀ ℕ) → B →ₗ[ℂ] ℂ} (hT : OrderBound q T) (d : ℕ) :
    Module.Finite ℂ (growthSpace B q d) := by
  let I := {b : Fin n →₀ ℕ // weight b ≤ d}
  let : Finite I := (Finsupp.finite_of_degree_le (σ := Fin n) d).to_subtype
  let F : growthSpace B q d →ₗ[ℂ] (I → ℂ) := {
    toFun f b := T b.val ⟨f.val, f.property.1⟩
    map_add' := by
      intro f g
      funext i
      exact (T i.val).map_add ⟨f.val, f.property.1⟩ ⟨g.val, g.property.1⟩
    map_smul' := by
      intro c f
      funext i
      exact (T i.val).map_smul c ⟨f.val, f.property.1⟩ }
  apply Module.Finite.of_injective F
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hn
  let g : B := ⟨f.val, f.property.1⟩
  have hg : g ≠ 0 := fun h => hn (Subtype.ext (congrArg (fun a : B => a.val) h))
  obtain ⟨b,hb,he⟩ := hT g hg d (HasGrowth.mem_exponents f.property.2)
  exact he (congrFun hf ⟨b, Nat.cast_le.mp hb⟩)

/-- Quotient distance for a Riemannian covering with minimizing geodesics.
The condition is the existence of a lift at the base distance. -/
def RealizesDistances (π : X → Y) : Prop :=
  ∀ x y, ∃ z, π z = y ∧ dist x z = dist (π x) y

theorem local_distance_eq {π : X → Y} (hcov : IsCoveringMap π)
    (hπ : ∀ a b, dist (π a) (π b) ≤ dist a b) (hr : RealizesDistances π)
    (x : X) : ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, dist (π a) (π b) = dist a b := by
  obtain ⟨W, ho, hx, hi⟩ := hcov.isLocalHomeomorph.isLocallyInjective x
  obtain ⟨r, hr', hW⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  refine ⟨Metric.ball x (r/3), Metric.ball_mem_nhds _ (by positivity), ?_⟩
  intro a ha b hb
  obtain ⟨z, hz, he⟩ := hr a (π b)
  rw [Metric.mem_ball] at ha hb
  have hzw : z ∈ W := by
    apply hW
    rw [Metric.mem_ball, dist_comm z]
    linarith [dist_triangle x a z, dist_triangle a x b, hπ a b, dist_comm x a, dist_comm x b]
  have hbw : b ∈ W := hW (Metric.mem_ball.mpr (by linarith))
  rw [hi hzw hbw hz] at he
  exact he.symm

/-- The local bounds in ordinary complex coordinates induced by a Euclidean
cover with exact distance lifting. -/
theorem flat_metric {π : X → Y} (hcov : IsCoveringMap π)
    (hπ : ∀ a b, dist (π a) (π b) ≤ dist a b) (hr : RealizesDistances π)
    (e : EuclideanSpace ℂ (Fin n) ≃ X) (he : Isometry e) :
    let p := fun z : Fin n → ℂ => π (e (WithLp.toLp 2 z))
    IsCoveringMap p ∧ Function.Surjective p ∧
      ∃ K : ℝ≥0, LocalMetricBounds p K ∧ LipschitzWith K p := by
  let L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm
  let t : EuclideanSpace ℂ (Fin n) ≃ᵢ X := ⟨e,he⟩
  let b := L.toHomeomorph.trans t.toHomeomorph
  let K := max ‖L.toContinuousLinearMap‖₊ ‖L.symm.toContinuousLinearMap‖₊
  have h₁ : LipschitzWith K L := L.lipschitz.weaken (le_max_left _ _)
  have h₂ : LipschitzWith K L.symm := L.symm.lipschitz.weaken (le_max_right _ _)
  have hl : LipschitzWith K (π ∘ b) := by
    apply LipschitzWith.of_dist_le_mul
    intro a c
    refine (hπ (e (L a)) (e (L c))).trans ?_
    rw [he.dist_eq]
    exact h₁.dist_le_mul _ _
  have hs : Function.Surjective π := fun y => by
    obtain ⟨z,hz,_⟩ := hr (e 0) y
    exact ⟨z,hz⟩
  refine ⟨hcov.comp_homeomorph b, hs.comp b.surjective, K, ?_, hl⟩
  intro x
  obtain ⟨U,hU,hu⟩ := local_distance_eq hcov hπ hr (b x)
  refine ⟨b ⁻¹' U, b.continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
  intro a ha c hc
  refine ⟨hl.dist_le_mul a c, ?_⟩
  change dist a c ≤ K * dist (π (b a)) (π (b c))
  rw [hu _ ha _ hc]
  change dist a c ≤ K * dist (e (L a)) (e (L c))
  rw [he.dist_eq]
  simpa using h₂.dist_le_mul (L a) (L c)

/-- A chosen full product chart suffices for the quotient argument. -/
theorem flat_quotient {π : X → Y} (hcov : IsCoveringMap π)
    (hπ : ∀ a b, dist (π a) (π b) ≤ dist a b) (hr : RealizesDistances π)
    {A : Subalgebra ℂ (Y → ℂ)} {B : Subalgebra ℂ (X → ℂ)}
    (hh : ∀ f ∈ A, f ∘ π ∈ B)
    {q : X} (hd : 1 ≤ d) (C : ProductCoordinates B q n n)
    (htr :
      let p := fun z : Fin n → ℂ => π (C.chart (C.y₀, WithLp.toLp 2 z))
      ∀ τ : (Fin n → ℂ) → (Fin n → ℂ), Continuous τ → p ∘ τ = p →
        Differentiable ℂ τ)
    (hdim : N₂ n d + 1 ≤ Module.finrank ℂ (growthSpace A (π q) d)) :
    ∃ E : EuclideanSpace ℂ (Fin n) ≃ᵢ Y, E 0 = π q ∧
      (∀ f ∈ A, Differentiable ℂ (fun z : Fin n → ℂ => f (E (WithLp.toLp 2 z)))) ∧
      ∀ z, E z = π (C.chart (C.y₀,z)) := by
  have hs : Function.Surjective π := fun y => by
    obtain ⟨z,hz,_⟩ := hr q y
    exact ⟨z,hz⟩
  obtain ⟨e, he, heq, hef, hea⟩ := flat_chart_of_full_splitting C
  let p := fun z : Fin n → ℂ => π (e (WithLp.toLp 2 z))
  obtain ⟨hc, hps, K, hb, hl⟩ := flat_metric hcov hπ hr e he
  have h0 : p 0 = π q := by simp [p, heq]
  have hg : ∀ f ∈ growthSpace A (π q) d, HasGrowth (p 0) d f := by
    rw [h0]
    exact fun _ hf => hf.2
  have ha : ∀ f ∈ growthSpace A (π q) d, AnalyticOnNhd ℂ (f ∘ p) Set.univ :=
    fun f hf => analytic_of_differentiable_growth (hea _ (hh f hf.1))
      (growth_under_lipschitz (hg _ hf) hl)
  have hdim' : (Fintype.card (Fin n) + d).choose d -
      (Fintype.card (Fin n) + d - 1).choose (d-1) + 1 ≤
      Module.finrank ℂ (growthSpace A (π q) d) := by
    rw [Fintype.card_fin]
    unfold N₂ N₁ at hdim
    have h₁ := Nat.choose_le_choose (d-1) (show n+d-2 ≤ n+d-1 by omega)
    omega
  have hch : ∀ τ : (Fin n → ℂ) → (Fin n → ℂ), Continuous τ → p ∘ τ = p →
      Differentiable ℂ τ := by
    unfold p
    simp_rw [hef]
    exact htr
  have hinj : Function.Injective p := flat_cover_injective hc hps hb hl
    hch hd _ ha hg hdim'
  have hpi : Function.Injective π := by
    intro a b hab
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    have ht : WithLp.ofLp x = WithLp.ofLp y :=
      hinj (show p (WithLp.ofLp x) = p (WithLp.ofLp y) from hab)
    exact congrArg e (congrArg (WithLp.toLp 2) ht)
  have hi : Isometry π := by
    apply Isometry.of_dist_eq
    intro a b
    obtain ⟨z,hz,he'⟩ := hr a (π b)
    rw [hpi hz] at he'
    exact he'.symm
  let E : EuclideanSpace ℂ (Fin n) ≃ᵢ Y :=
    ⟨e.trans (Equiv.ofBijective π ⟨hpi,hs⟩), hi.comp he⟩
  exact ⟨E, congrArg π heq, (fun f hf => hea _ (hh _ hf)), fun z => congrArg π (hef z)⟩

/-- Theorem 1.6, given the geometric results on the universal cover.
The metric and holomorphic conclusions are expressed by an isometric
equivalence and complex differentiability of pullbacks of the algebra on the base. -/
theorem first_rigidity {π : X → Y} (hcov : IsCoveringMap π)
    (hπ : ∀ a b, dist (π a) (π b) ≤ dist a b) (hr : RealizesDistances π)
    {A : Subalgebra ℂ (Y → ℂ)} {B : Subalgebra ℂ (X → ℂ)}
    (hh : ∀ f ∈ A, f ∘ π ∈ B)
    {q : X} (hn : 0 < n) (hd : 1 ≤ d)
    {T : (Fin n →₀ ℕ) → B →ₗ[ℂ] ℂ} (hT : OrderBound q T)
    (split : ∀ k < n, ∀ C : ProductCoordinates B q n k, C.HasExtremal →
      Nonempty (ProductCoordinates B q n (k+1)))
    (htr : ∀ C : ProductCoordinates B q n n,
      let p := fun z : Fin n → ℂ => π (C.chart (C.y₀, WithLp.toLp 2 z))
      ∀ τ : (Fin n → ℂ) → (Fin n → ℂ), Continuous τ → p ∘ τ = p →
        Differentiable ℂ τ)
    (hdim : N₂ n d + 1 ≤ Module.finrank ℂ (growthSpace A (π q) d)) :
    ∃ E : EuclideanSpace ℂ (Fin n) ≃ᵢ Y, E 0 = π q ∧
      (∀ f ∈ A, Differentiable ℂ (fun z : Fin n → ℂ => f (E (WithLp.toLp 2 z)))) ∧
      ∃ C : ProductCoordinates B q n n, ∀ z, E z = π (C.chart (C.y₀,z)) := by
  have hs : Function.Surjective π := fun y => by
    obtain ⟨z,hz,_⟩ := hr q y
    exact ⟨z,hz⟩
  let := hT.finite d
  have hB : N₂ n d + 1 ≤ Module.finrank ℂ (growthSpace B q d) :=
    hdim.trans (LinearMap.finrank_le_finrank_of_injective
      (pullback_injective A B π (π q) q d rfl (hπ q) hh hs))
  obtain ⟨C⟩ := iterate_splitting hd hB hn hT split
  obtain ⟨E,hE,hA,hC⟩ := flat_quotient hcov hπ hr hh hd C (htr C) hdim
  exact ⟨E,hE,hA,C,hC⟩

end KahlerRigidity
