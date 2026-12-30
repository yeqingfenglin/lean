import KahlerRigidity.ExtremalSplitField
import KahlerRigidity.LinearFactor

/-!
# Integrating a parallel field into a holomorphic function

On the simply connected manifold the metric duals of a parallel
field and its complex rotation admit global primitives. The gradients
are bounded by metric compatibility. Complex linearity and atlas
compatibility then give the required holomorphic function.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit

open PoincareMT PoincareMT.LeviCivitaData MeasureTheory
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 m)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 m)


open Liu Liu.ParallelComplexStructure

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y

open scoped NNReal

theorem scalar_coordinate [SimplyConnectedSpace X] (D : LeviCivitaData g)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (W : TM) (hW : ContMDiff IR ((IR).prod IR) ∞ (T% W))
    (hp : ∀ x a, D.connection W x a = 0) (p : X) :
    ∃ u : X → ℝ, ContMDiff IR R ∞ u ∧ u p = 0 ∧
      (∀ y, mvfderiv IR u y = g.inner y (W y)) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ y, |u y| ≤ L * dist p y := by
  obtain ⟨u,hu,hp',hd',hg⟩ := D.exists_global_potential_of_parallel hW hp p 0
  let E := fun y => g.inner y (W y) (W y)
  have hreg (x : X) : SmoothField W x := Eventually.of_forall hW
  have he : ContMDiff IR R ∞ E := fun x =>
    Filter.Eventually.self_of_nhds (inner_reg g (hreg x) (hreg x))
  have hz (x : X) : mvfderiv IR E x = mvfderiv IR (fun _ => E p) x := by
    ext a
    unfold E
    rw [inner_derivative D (hreg x) (hreg x),hp]
    simp [mvfderiv_const]
  have hconst (x : X) : E x = E p :=
    ParallelPrimitive.eqOn_of_mvfderiv_eq ⊤ isPreconnected_univ he.contMDiffOn
      contMDiffOn_const (fun y _ => hz y) (p:=p) (by trivial) rfl (mem_univ x)
  let L : ℝ≥0 := ⟨Real.sqrt (E p),Real.sqrt_nonneg _⟩
  refine ⟨u,hu,hp',hd',L,L.property,fun y => ?_⟩
  have hb (z : X) : g.tangentNorm z (g.gradient u z) ≤ L := by
    change Real.sqrt (g.inner z (D.gradient u z) (D.gradient u z)) ≤ Real.sqrt (E p)
    rw [hg]
    exact (congrArg Real.sqrt (hconst z)).le
  have h := g.abs_sub_le_mul_toReal_edist_of_gradient_bound_closedBall hc hu p y (L:=L)
    (fun z _ => hb z)
  rwa [hp',sub_zero,←hd] at h

open private mvfderiv_part from KahlerRigidity.LiuPluriharmonic

theorem pair_linear (K : ParallelComplexStructure D) {u v : X → ℝ}
    (hu : ContMDiff IR R ∞ u) (hv : ContMDiff IR R ∞ v)
    (h : K.IsCR u v) :
    let f := fun x => (u x : ℂ) + Complex.I * (v x : ℂ)
    ContMDiff IR 𝓘(ℝ,ℂ) ∞ f ∧
      ∀ x w, mvfderiv IR f x (K.J x w) = Complex.I * mvfderiv IR f x w := by
  intro f
  have hf : ContMDiff IR 𝓘(ℝ,ℂ) ∞ f :=
    (Complex.ofRealCLM.contDiff.contMDiff.comp hu).add
      ((Complex.I • Complex.ofRealCLM).contDiff.contMDiff.comp hv)
  have h' : K.IsCR (Complex.reCLM ∘ f) (Complex.imCLM ∘ f) := by
    simpa [Function.comp_def,f] using h
  refine ⟨hf,fun x w => ?_⟩
  apply Complex.ext
  · simpa only [mvfderiv_part (hf x),Complex.reCLM_apply,Complex.imCLM_apply,Complex.I_mul_re]
      using h' x w
  · simpa only [mvfderiv_part (hf x),Complex.reCLM_apply,Complex.imCLM_apply,Complex.I_mul_im]
      using K.cr_im h' x w

section Holomorphic

variable {r n : ℕ} {Y : Type*} [MetricSpace Y] [SimplyConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin (r+1))) Y] [IsManifold (𝓡 (r+1)) ∞ Y]
  [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 Y]
  {G : RiemannianMetric (r+1) Y} {A : LeviCivitaData G}

theorem linear_of_parallel (K : ParallelComplexStructure A)
    (ha : K.AtlasCompatible n) (hdim : r+1 = 2*n)
    (hc : MetricComplete G) (hd : ∀ x y, dist x y = (G.edist x y).toReal)
    (W : (y : Y) → TangentSpace (𝓡 (r+1)) y)
    (hW : ContMDiff (𝓡 (r+1)) ((𝓡 (r+1)).prod (𝓡 (r+1))) ∞ (T% W))
    (hp : ∀ y a, A.connection W y a = 0) {x : Y} (hx : W x ≠ 0) (p : Y) :
    ∃ f ∈ O n p 1, ∃ q, f q ≠ f p := by
  obtain ⟨u,hu,hup,hdu,L,hL,hbu⟩ := scalar_coordinate A hc hd W hW hp p
  obtain ⟨v,hv,hvp,hdv,M,hM,hbv⟩ := scalar_coordinate A hc hd
    (fun y => K.J y (W y)) (fun y => K.smooth W y (hW y))
    (fun y w => by rw [K.parallel W y (hW y),hp,map_zero]) p
  have hcr : K.IsCR u v := by
    intro y w
    rw [hdu,hdv,K.skew,neg_neg]
  let f := fun y => (u y : ℂ) + Complex.I * (v y : ℂ)
  obtain ⟨hs,hl⟩ := pair_linear K hu hv hcr
  refine ⟨f,⟨K.holomorphic_of_smooth_and_linear ha hdim hs hl,
    L+M,add_nonneg hL hM,fun y => ?_⟩,?_⟩
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [f,Complex.add_re,Complex.ofReal_re,Complex.I_mul_re,Complex.ofReal_im,
      neg_zero,add_zero,Complex.add_im,Complex.I_mul_im,zero_add,pow_one]
    linarith only [hbu y,hbv y,hL,hM]
  · by_contra! h
    have hu' : u = fun _ => u p := by
      funext y
      simpa [f] using congrArg Complex.re (h y)
    have hd' := hdu x
    rw [hu',mvfderiv_const] at hd'
    exact (G.pos x _ hx).ne' (by rw [←hd',zero_apply])

end Holomorphic

end KahlerRigidity.ExtremalSplit
