import KahlerRigidity.FiniteFibersPolynomial
import KahlerRigidity.FiniteFibersCovering

/-!
# An open map into an algebraic set

The joint tuple of coordinates and generators takes values in a fixed
algebraic set. On the regular locus outside a single polynomial divisor
this map is open into that algebraic set. No separation is needed for
openness. Interpolation distinguishes the sheets and gives an embedding.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter Set
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.CheegerColding

variable {n k d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ,E)

namespace GrowthFieldGenerators

open MvPolynomial

local notation "A" => MvPolynomial (Fin n) ℂ

variable (B : GrowthFieldGenerators n d p)

/-- Equations for the individual extra coordinates, with a common
polynomial avoiding the exceptional values. -/
structure Equations (B : GrowthFieldGenerators n d p) where
  degree : Fin B.k → ℕ
  coeff : (i : Fin B.k) → Fin (degree i + 2) → MvPolynomial (Fin n) ℂ
  Q : MvPolynomial (Fin n) ℂ
  nonzero : Q ≠ 0
  roots : ∀ i x, relation (coeff i) (B.f x) (B.extra x i) = 0
  simple : ∀ x, eval (B.f x) Q ≠ 0 → ∀ i,
    diffQuot (coeff i) (B.f x) (B.extra x i) (B.extra x i) ≠ 0
  regularDenominator : ∀ z, eval z Q ≠ 0 → eval z (B.denominator (d*(n+2)-n)) ≠ 0

theorem equations_nonempty [ConnectedSpace X] :
    Nonempty (Equations B) := by
  choose l P R hn he hs using fun i => B.simple_relation B.algebraicOverBase (B.growth i)
  refine ⟨⟨l,P,B.denominator (d*(n+2)-n) * ∏ i, R i,
    mul_ne_zero (B.nonzero _) (Finset.prod_ne_zero_iff.mpr fun _ _ => hn _),he,?_,?_⟩⟩
  · intro x hx i
    rw [map_mul,map_prod] at hx
    exact hs i x ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx)) i
      (Finset.mem_univ _))
  · intro z hz
    rw [map_mul] at hz
    exact left_ne_zero_of_mul hz

namespace Equations

variable {B} (M : Equations B)

local notation "Y" => (E × (Fin B.k → ℂ))

/-- A fixed common zero set for the joint coordinates. -/
def variety : Set Y := {a | ∀ i, relation (M.coeff i) a.1 (a.2 i) = 0}

/-- Regular points off the exceptional polynomial. -/
def good : Set X := HolomorphicImage.regular B.f ∩ {x | eval (B.f x) M.Q ≠ 0}

omit [IsManifold Iₙ 1 X] in
theorem variety_eq :
    ∃ P : Fin B.k → MvPolynomial (Fin n ⊕ Fin B.k) ℂ,
      M.variety = {a : Y | ∀ i, eval (Sum.elim a.1 a.2) (P i) = 0} := by
  let lift := rename (R := ℂ) (Sum.inl : Fin n → Fin n ⊕ Fin B.k)
  refine ⟨fun i => ∑ j, lift (M.coeff i j) * MvPolynomial.X (Sum.inr i) ^ j.val,?_⟩
  ext a
  have he (P : A) : eval (Sum.elim a.1 a.2) (lift P) = eval a.1 P :=
    eval_rename _ _ _
  simp only [variety,mem_ofPred_eq,relation,map_sum,map_mul,map_pow,he,eval_X,Sum.elim_inr]

omit [IsManifold Iₙ 1 X] in
theorem variety_closed : IsClosed M.variety := by
  rw [variety,ofPred_forall]
  refine isClosed_iInter fun i => ?_
  let pi' (a : Y) := (a.1, a.2 i)
  have hp : Continuous pi' := by unfold pi'; fun_prop
  have h : Continuous (fun a : Y => relation (M.coeff i) a.1 (a.2 i)) := by
    change Continuous ((fun y : E × ℂ => relation (M.coeff i) y.1 y.2) ∘ pi')
    exact (relation_continuous (M.coeff i)).comp hp
  exact isClosed_eq h continuous_const

omit [IsManifold Iₙ 1 X] in
theorem contains_hull : B.hull ⊆ M.variety := by
  apply closure_minimal _ M.variety_closed
  rintro _ ⟨x,rfl⟩ i
  exact M.roots i x

theorem good_open : IsOpen M.good := by
  have hf := differentiable_of_coordinates B.coordinates
  exact (HolomorphicImage.regular_open hf).inter
    (dense_nonzero_polynomial hf B.regular M.nonzero).1

theorem good_dense : Dense M.good := by
  have hf := differentiable_of_coordinates B.coordinates
  have hQ := dense_nonzero_polynomial hf B.regular M.nonzero
  refine dense_iff_inter_open.mpr fun W ho hw => ?_
  have h' := dense_iff_inter_open.mp B.regular W ho hw
  obtain ⟨x,⟨hx,hr⟩,hne⟩ := dense_iff_inter_open.mp hQ.2 _
    (ho.inter (HolomorphicImage.regular_open hf)) h'
  exact ⟨x,hx,hr,hne⟩

def evaluation (x : M.good) : M.variety :=
  ⟨B.graphMap x,fun i => M.roots i x⟩

omit [IsManifold Iₙ 1 X] in
theorem continuous_evaluation : Continuous M.evaluation :=
  (B.graphMap_continuous.comp continuous_subtype_val).subtype_mk _

/-- The difference quotient excludes nearby roots distinct from the
one supplied by a holomorphic inverse branch. -/
theorem open_evaluation : IsOpenMap M.evaluation := by
  intro V hV
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have hf := differentiable_of_coordinates B.coordinates
  obtain ⟨e,he,heq,_⟩ := inverse_branch_of_regular hf x.2.1
  let s (a : M.variety) := e.symm a.val.1
  have ht : (M.evaluation x).val.1 ∈ e.target := by
    change B.f x ∈ e.target
    rw [heq he]
    exact e.map_source he
  have hs : s (M.evaluation x) = x := by
    change e.symm (B.f x) = x
    rw [heq he,e.left_inv he]
  have hbase : ContinuousAt (fun a : M.variety => a.val.1) (M.evaluation x) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt
  have hc : ContinuousAt s (M.evaluation x) :=
    (e.continuousAt_symm ht).comp (x := M.evaluation x) (f := fun a : M.variety => a.val.1) hbase
  have hV' : IsOpen (Subtype.val '' V) := (M.good_open.isOpenMap_subtype_val) V hV
  have hmem : s (M.evaluation x) ∈ Subtype.val '' V := hs.symm ▸ mem_image_of_mem _ hx
  have hdiff : ∀ᶠ a in 𝓝 (M.evaluation x), ∀ i,
      diffQuot (M.coeff i) a.val.1 (a.val.2 i) (B.extra (s a) i) ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    have h1 : ContinuousAt (fun a : M.variety => a.val.2 i) (M.evaluation x) :=
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).continuousAt
    have h2 : ContinuousAt (fun a : M.variety => B.extra (s a) i) (M.evaluation x) :=
      ((continuous_apply i).comp B.continuous_extra).continuousAt.comp hc
    have h3 := (continuous_diffQuot (M.coeff i)).continuousAt.comp
      (hbase.prodMk (h1.prodMk h2))
    apply h3.eventually_ne
    change diffQuot (M.coeff i) (B.f x) (B.extra x i)
      (B.extra (s (M.evaluation x)) i) ≠ 0
    rw [hs]
    exact M.simple x x.2.2 i
  filter_upwards [hdiff,hc.eventually_mem (hV'.mem_nhds hmem),
    hbase.eventually_mem (e.open_target.mem_nhds ht)] with a ha hV' hat
  have hz : B.f (s a) = a.val.1 := (heq (e.map_target hat)).trans (e.right_inv hat)
  have hu : B.extra (s a) = a.val.2 := by
    funext i
    have hroot := M.roots i (s a)
    rw [hz] at hroot
    have hh := diffQuot_mul (M.coeff i) a.val.1 (a.val.2 i) (B.extra (s a) i)
    rw [a.2 i,hroot,sub_zero] at hh
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ha i))).symm
  obtain ⟨y,hy,he'⟩ := hV'
  refine ⟨y,hy,Subtype.ext ?_⟩
  change (B.f y,B.extra y) = a.val
  rw [he',hz,hu]

omit [IsManifold Iₙ 1 X] in
theorem injective_evaluation
    (h : ∀ x, x ∈ HolomorphicImage.regular B.f → B.Interpolates x) :
    Function.Injective M.evaluation := by
  intro x y he
  have hz : B.f x = B.f y := congrArg (fun a : M.variety => a.val.1) he
  have hu : B.extra x = B.extra y := congrArg (fun a : M.variety => a.val.2) he
  apply Subtype.ext
  by_contra hn
  obtain ⟨f,hf,h1,h0⟩ := h x x.2.1
  obtain ⟨P,hP⟩ := B.represents _ f hf
  have h' := hP y
  rw [← hz] at h'
  have he' : f x = f y := by
    apply mul_left_cancel₀ (M.regularDenominator _ x.2.2)
    rw [hP x,h']
    exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (congrFun hu i)
  exact one_ne_zero (h1.symm.trans (he'.trans (h0 y hz.symm (Ne.symm hn))))

theorem open_embedding
    (h : ∀ x, x ∈ HolomorphicImage.regular B.f → B.Interpolates x) :
    Topology.IsOpenEmbedding M.evaluation :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap M.continuous_evaluation
    (M.injective_evaluation h) M.open_evaluation


/-- The image is relatively open in the common polynomial zero set.
Its Euclidean closure equals the closed joint value set of all X. -/
theorem open_image :
    (∃ U : Set Y, IsOpen U ∧ B.graphMap '' M.good = M.variety ∩ U) ∧
      closure (B.graphMap '' M.good) = B.hull := by
  constructor
  · obtain ⟨U,ho,hu⟩ := isOpen_induced_iff.mp (M.open_evaluation.isOpen_range)
    refine ⟨U,ho,?_⟩
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨fun i => M.roots i x,?_⟩
      have hm := mem_range_self (f := M.evaluation) (⟨x,hx⟩ : M.good)
      rw [← hu] at hm
      exact hm
    · rintro ⟨hy,hy'⟩
      have hm : (⟨y,hy⟩ : M.variety) ∈ range M.evaluation := hu ▸
        (show (⟨y,hy⟩ : M.variety) ∈ Subtype.val ⁻¹' U from hy')
      obtain ⟨x,hx⟩ := hm
      exact ⟨x,x.2,congrArg Subtype.val hx⟩
  · apply Set.Subset.antisymm (closure_mono (image_subset_range _ _))
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x,rfl⟩
    exact image_closure_subset_closure_image B.graphMap_continuous ⟨x,M.good_dense x,rfl⟩

end Equations

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
