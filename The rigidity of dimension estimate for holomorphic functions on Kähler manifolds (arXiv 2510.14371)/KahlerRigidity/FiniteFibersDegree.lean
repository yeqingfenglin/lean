import KahlerRigidity.FiniteFibersConull

/-!
# The exact field degree of the covering by the manifold

On a conull set every point of every algebraic sheet is represented.
Maximality of the number of sheets makes each such value an interior
point of the covering locus. The degree then extends to every point
of the open covering locus by local constancy.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open TopologicalSpace MvPolynomial
open Set Filter MeasureTheory Metric PoincareMT
open scoped ContDiff Topology Manifold Bundle

namespace KahlerRigidity

namespace CheegerColding.GrowthFieldGenerators

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X} (B : GrowthFieldGenerators n d p)
local notation "E" => (Fin n → ℂ)


open private branches_of_maximal from KahlerRigidity.FiniteCoordinatesBranches

namespace Equations

variable {B} (M : B.Equations)

theorem sheetLocus_of_full {z : E} (hfin : (B.affineProjection ⁻¹' {z}).Finite)
    (hcard : (B.affineProjection ⁻¹' {z}).ncard = B.k)
    (hlift : B.affineProjection ⁻¹' {z} ⊆ range M.affineMap) : z ∈ B.sheetLocus := by
  let _ : Fintype (B.affineProjection ⁻¹' {z}) := hfin.fintype
  let e : Fin B.k ≃ (B.affineProjection ⁻¹' {z}) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hcard])
  choose x hx using fun i => hlift (e i).property
  let s := fun i => (x i).val
  have he (i : Fin B.k) : B.graphMap (s i) = (e i).val.val :=
    congrArg Subtype.val (hx i)
  have hf (i : Fin B.k) : B.f (s i) = z :=
    (congrArg Prod.fst (he i)).trans (e i).property
  have hr (i : Fin B.k) : s i ∈ HolomorphicImage.regular B.f := (x i).property.1
  have hi : Function.Injective (B.extra ∘ s) := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    rw [← he,← he]
    exact Prod.ext ((hf i).trans (hf j).symm) hij
  have hm (w : E) (_ : w ∈ univ) : ¬∃ c : Fin (B.k+1) → X, B.Sheets w c := by
    rintro ⟨c,hc⟩
    exact (Nat.not_succ_le_self _) (B.sharp_sheets hc)
  obtain ⟨U,hu,ho,_,s',hs'⟩ := branches_of_maximal B isOpen_univ (mem_univ z) hf hr hi hm
  exact ⟨U,hu,ho,B.k,B.bound,s',hs'⟩

theorem exact_ae [ConnectedSpace X] {P : MvPolynomial (Fin n) ℂ}
    (hne : P ≠ 0) (hocc : M.Occupies P) (hsep : Dense B.separated) :
    ∀ᵐ z : E ∂volume, z ∈ B.sheetLocus ∧ (B.f ⁻¹' {z}).Finite ∧
      (B.f ⁻¹' {z}).ncard = B.k ∧ B.graphLift '' (B.f ⁻¹' {z}) = B.affineProjection ⁻¹' {z} := by
  filter_upwards [M.conull_fibers hne hocc] with z hz
  obtain ⟨hfin,hcard,hlift⟩ := hz
  have hs := M.sheetLocus_of_full hfin hcard hlift
  have hI : InjOn B.graphLift (B.f ⁻¹' {z}) := by
    have hsub : B.f ⁻¹' {z} ⊆ B.f ⁻¹' B.sheetLocus := preimage_mono (singleton_subset_iff.mpr hs)
    exact fun _ hx _ hy h => actual_injective hsep (hsub hx) (hsub hy) (congrArg Subtype.val h)
  have him : B.graphLift '' (B.f ⁻¹' {z}) = B.affineProjection ⁻¹' {z} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact hx
    · intro a ha
      obtain ⟨x,rfl⟩ := hlift ha
      exact ⟨x,ha,rfl⟩
  rw [← him] at hfin hcard
  exact ⟨hs,hfin.of_finite_image hI,hI.ncard_image.symm.trans hcard,him⟩

end Equations

variable {B}

theorem exact_on_sheetLocus (hsep : Dense B.separated)
    (h : ∀ᵐ z : E ∂volume, (B.f ⁻¹' {z}).ncard = B.k) :
    ∀ z ∈ B.sheetLocus, (B.f ⁻¹' {z}).Finite ∧ (B.f ⁻¹' {z}).ncard = B.k := by
  rintro z ⟨U,hz,ho,l,_,s,hs⟩
  have hc (w) (hw : w ∈ U) : (B.f ⁻¹' {w}).Finite ∧ (B.f ⁻¹' {w}).ncard = l := by
    let v := fun i => s i w
    have hi : Function.Injective v := fun i j hij => hs.2.2.2.1 _ hw (congrArg B.extra hij)
    have he : B.f ⁻¹' {w} = range v := by
      refine Subset.antisymm ?_ ?_
      · intro x hx
        change B.f x = w at hx
        obtain ⟨i,hi'⟩ := Branches.actual hsep ho hs x (hx.symm ▸ hw)
        rw [hx] at hi'
        exact ⟨i,hi'.symm⟩
      · rintro _ ⟨i,rfl⟩
        exact hs.2.1 w hw i
    rw [he,← image_univ,hi.injOn.ncard_image,ncard_univ,Nat.card_fin]
    exact ⟨finite_univ.image _,rfl⟩
  obtain ⟨w,hw,hk⟩ := ((frequently_ae_mem_iff.mpr
    (ho.measure_ne_zero (μ := volume) ⟨z,hz⟩)).and_eventually h).exists
  exact ⟨(hc z hz).1,(hc z hz).2.trans ((hc w hw).2.symm.trans hk)⟩

end CheegerColding.GrowthFieldGenerators

end KahlerRigidity
