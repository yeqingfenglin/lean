import KahlerRigidity.PaperAuxiliaryTranslation
import KahlerRigidity.PaperAuxiliaryCover
import KahlerRigidity.UniformCover

/-!
# Theorem 3.3 by diagonalizing the deck transformation

Lift the whole space of functions to Euclidean space. Each deck transformation
is a biholomorphic isometry and preserves every lifted function. The three
translation steps give a fixed point, so the projection is one-to-one.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter MvPolynomial
open scoped Topology ContDiff Manifold

namespace KahlerRigidity

open PoincareMT Liu

namespace KahlerLift

variable {m n d : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] {g : RiemannianMetric m X} {D : LeviCivitaData g}
  {K : ParallelComplexStructure D} (L : KahlerLift n K)

local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)

/-- A map taking one sheet to another is a global biholomorphic isometry. -/
theorem deck_equivalence {x y : L.V} (h : L.proj x = L.proj y) :
    ∃ T : L.V ≃ᵢ L.V, T x = y ∧ L.proj ∘ T = L.proj ∧
      MDifferentiable Iₙ Iₙ T ∧ MDifferentiable Iₙ Iₙ T.symm := by
  obtain ⟨T,ht,he,htx⟩ := L.deck_lift h
  obtain ⟨S,hs,hg,hsy⟩ := L.deck_lift h.symm
  have hst : S ∘ T = id := L.cover.eq_of_comp_eq (hs.comp ht) continuous_id
    (by rw [← Function.comp_assoc,hg,he,Function.comp_id]) x (by simp [htx,hsy])
  have hts : T ∘ S = id := L.cover.eq_of_comp_eq (ht.comp hs) continuous_id
    (by rw [← Function.comp_assoc,he,hg,Function.comp_id]) y (by simp [htx,hsy])
  let F : L.V ≃ᵢ L.V :=
    ⟨⟨T,S,fun z => congrFun hst z,fun z => congrFun hts z⟩, L.deck_isometry ht he⟩
  refine ⟨F,htx,he,?_,?_⟩
  · change MDifferentiable Iₙ Iₙ T
    apply holomorphic_lift (sheets_of_localDiffeomorph L.complex) ht
    rw [he]
    exact L.complex.mdifferentiable one_ne_zero
  change MDifferentiable Iₙ Iₙ S
  apply holomorphic_lift (sheets_of_localDiffeomorph L.complex) hs
  rw [hg]
  exact L.complex.mdifferentiable one_ne_zero

variable [PreconnectedSpace X]

/-- Lifted functions form a space of the same dimension, fixed by all deck
transformations. The coefficient comparison forces a fixed point. -/
theorem flat_projection_injective (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {q : L.V} (hf : FlatAt n q) (hpos : 1 ≤ d)
    (hsize : (n+d).choose d - (n+d-1).choose (d-1) + 1 ≤
      Module.finrank ℂ (O n (L.proj q) d)) : Function.Injective L.proj := by
  obtain ⟨F,hF,hf,hg⟩ := hf
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)
  have hf' : MDifferentiable 𝓘(ℂ,E) Iₙ F :=
    hf.comp (mdifferentiable_iff_differentiable.mpr e.differentiable)
  have hg' : MDifferentiable Iₙ 𝓘(ℂ,E) F.symm :=
    (mdifferentiable_iff_differentiable.mpr e.symm.differentiable).comp hg
  let P : O n (L.proj q) d →ₗ[ℂ] (E → ℂ) :=
    { toFun f z := f.val (L.proj (F z))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hi : Function.Injective P := by
    intro f g hfg
    apply Subtype.ext
    funext z
    obtain ⟨u,rfl⟩ := L.onto z
    obtain ⟨w,rfl⟩ := F.surjective u
    exact congrFun hfg w
  have hP : P.range ≤ euclideanSpaceO 0 d := by
    rintro _ ⟨f,rfl⟩
    have hp := (L.lemma_2_6 hc hd q d).2 _ f.property
    have hh : MDifferentiable Iₙ 𝓘(ℂ,ℂ) (f.val ∘ L.proj) := hp.1
    exact ⟨hh.comp hf', (mem_growthSpace.mp hp).2.comp_lipschitz F.isometry.lipschitz hF⟩
  intro x y h
  obtain ⟨T,htx,ht,ht',_⟩ := L.deck_equivalence h
  let τ := (F.trans T).trans F.symm
  have hτ : Differentiable ℂ τ :=
    mdifferentiable_iff_differentiable.mp (hg'.comp (ht'.comp hf'))
  have he (z : E) : F (τ z) = T (F z) := F.apply_symm_apply _
  have hv : ∀ f ∈ P.range, ∀ z, f (τ z) = f z := by
    rintro _ ⟨f,rfl⟩ z
    change f.val (L.proj (F (τ z))) = f.val (L.proj (F z))
    rw [he]
    exact congrArg f.val (congrFun ht _)
  rw [← LinearMap.finrank_range_of_inj hi,← euclideanSpaceO_dimension (0 : E)] at hsize
  obtain ⟨z,hz⟩ := PaperDeck.isometry_fixed_point τ hτ hpos P.range hP hv hsize
  have hid : ⇑T = id := L.cover.eq_of_comp_eq T.continuous continuous_id ht (F z)
    ((he z).symm.trans (congrArg F hz))
  exact (congrFun hid x).symm.trans htx

/-- Theorem 3.3 by lifting and the three translation steps, including n = 0. -/
theorem theorem_3_3_by_translation (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {q : L.V} (hf : FlatAt n q) (hpos : 1 ≤ d)
    (hsize : (n+d).choose d - (n+d-1).choose (d-1) + 1 ≤
      Module.finrank ℂ (O n (L.proj q) d)) :
    SimplyConnectedSpace X ∧ FlatAt n (L.proj q) := by
  have hi := L.flat_projection_injective hc hd hf hpos hsize
  have hiso : Isometry L.proj := by
    apply Isometry.of_dist_eq
    intro a b
    obtain ⟨z,hz,he⟩ := (L.distance_lifting hc hd).2 a (L.proj b)
    rw [hi hz] at he
    exact he.symm
  let T : L.V ≃ᵢ X := ⟨Equiv.ofBijective L.proj ⟨hi,L.onto⟩,hiso⟩
  have ht : MDifferentiable Iₙ Iₙ T.symm := by
    apply holomorphic_lift (sheets_of_localDiffeomorph L.complex) T.symm.continuous
    have he : L.proj ∘ T.symm = id := funext T.apply_symm_apply
    rw [he]
    exact mdifferentiable_id
  obtain ⟨F,hF,hf,hg⟩ := hf
  let U := F.trans T
  have : ContractibleSpace X := U.toHomeomorph.symm.contractibleSpace
  exact ⟨inferInstance,U,congrArg L.proj hF,(L.complex.mdifferentiable one_ne_zero).comp hf,
    hg.comp ht⟩

end KahlerLift

end KahlerRigidity
