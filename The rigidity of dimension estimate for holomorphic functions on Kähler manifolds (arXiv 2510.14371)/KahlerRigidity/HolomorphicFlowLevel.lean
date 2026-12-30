import KahlerRigidity.LiuAtlas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Holomorphic charts on a hypersurface

Complete a scalar coordinate to a system of coordinates by choosing a
linear complement to its derivative. Restrict the inverse chart to the
zero section. This keeps the subspace topology and gives holomorphic
charts for the actual level set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter Topology
open scoped Manifold ContDiff

namespace KahlerRigidity.HolomorphicLevel

variable {n r : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {P : X → Prop}

local notation "E" => (Fin n → ℂ)
local notation "H" => (Fin r → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)
local notation "Iᵣ" => 𝓘(ℂ, H)
local notation "Iℂ" => 𝓘(ℂ, ℂ)

private theorem complete_linear (hn : n = r+1) (L : E →L[ℂ] ℂ) (w : E) (hw : L w = 1) :
    ∃ A : E →L[ℂ] H, (A.prod L).IsInvertible := by
  let K := LinearMap.ker L.toLinearMap
  have hs : Function.Surjective L.toLinearMap := by
    intro z
    refine ⟨z • w, ?_⟩
    change L (z • w) = z
    rw [map_smul, hw, smul_eq_mul, mul_one]
  have hr : Module.finrank ℂ K = Module.finrank ℂ H := by
    have hd := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs] at hd
    simp only [finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hd
    change Module.finrank ℂ (LinearMap.ker L.toLinearMap) = _
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  let e : K ≃ₗ[ℂ] H := (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hr).some
  let q : E →ₗ[ℂ] K :=
    (LinearMap.id - L.toLinearMap.smulRight w).codRestrict K fun x => by
      change L (x - L x • w) = 0
      rw [map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]
  let A := (e.toLinearMap.comp q).toContinuousLinearMap
  refine ⟨A, ?_⟩
  have hi : Function.Injective (A.prod L).toLinearMap := by
    intro x y he
    have h₁ : e (q x) = e (q y) := congrArg Prod.fst he
    have h₂ : L x = L y := congrArg Prod.snd he
    have hh : x - L x • w = y - L y • w := congrArg Subtype.val (e.injective h₁)
    rw [h₂] at hh
    exact sub_left_injective hh
  have hsur : Function.Surjective (A.prod L).toLinearMap := by
    rintro ⟨y,z⟩
    let v := e.symm y
    have hv : L v.val = 0 := v.property
    have h : L (v.val + z • w) = z := by
      rw [map_add, map_smul, hw, smul_eq_mul, mul_one, hv, zero_add]
    have hq : q (v.val + z • w) = v := by
      apply Subtype.ext
      change v.val + z • w - L (v.val + z • w) • w = v.val
      rw [h, add_sub_cancel_right]
    refine ⟨v.val + z • w, Prod.ext ?_ h⟩
    change e (q (v.val + z • w)) = y
    exact (congrArg e hq).trans (e.apply_symm_apply y)
  exact ⟨(LinearEquiv.ofBijective (A.prod L).toLinearMap ⟨hi,hsur⟩).toContinuousLinearEquiv,
    rfl⟩

/-- Restrict an ambient chart to the vanishing of its last coordinate. -/
private theorem restrict_chart (p : Subtype P) (e : OpenPartialHomeomorph X (H × ℂ))
    (hP : ∀ x ∈ e.source, P x ↔ (e x).2 = 0) :
    ∃ c : OpenPartialHomeomorph (Subtype P) H,
      c.source = Subtype.val ⁻¹' e.source ∧
      c.target = (fun z => (z,(0 : ℂ))) ⁻¹' e.target ∧
      (∀ x, c x = (e x.val).1) ∧
      ∀ z ∈ c.target, (c.symm z).val = e.symm (z,0) := by
  classical
  let i : H → H × ℂ := fun z => (z,0)
  let g : H → Subtype P := fun z =>
    if h : P (e.symm (i z)) then ⟨e.symm (i z),h⟩ else p
  have hg (z : H) (hz : i z ∈ e.target) : (g z).val = e.symm (i z) := by
    have h : P (e.symm (i z)) := by
      rw [hP _ (e.map_target hz), e.right_inv hz]
    simp only [g, dif_pos h]
  have hi : Continuous i := continuous_id.prodMk continuous_const
  have he (x : Subtype P) (hx : x.val ∈ e.source) : i (e x.val).1 = e x.val :=
    Prod.ext rfl ((hP _ hx).mp x.property).symm
  let c : OpenPartialHomeomorph (Subtype P) H :=
    { toFun := fun x => (e x.val).1
      invFun := g
      source := Subtype.val ⁻¹' e.source
      target := i ⁻¹' e.target
      map_source' := fun x hx => by
        change i (e x.val).1 ∈ e.target
        rw [he x hx]
        exact e.map_source hx
      map_target' := fun z hz => by
        change (g z).val ∈ e.source
        rw [hg z hz]
        exact e.map_target hz
      left_inv' := fun x hx => by
        apply Subtype.ext
        have hy : i (e x.val).1 ∈ e.target := by rw [he x hx]; exact e.map_source hx
        rw [hg _ hy, he x hx, e.left_inv hx]
      right_inv' := fun z hz => by
        rw [hg z hz, e.right_inv hz]
      continuousOn_toFun := (e.continuousOn.comp continuous_subtype_val.continuousOn
        (fun _ h => h)).fst
      continuousOn_invFun := by
        apply IsInducing.subtypeVal.continuousOn_iff.mpr
        exact (e.continuousOn_symm.comp hi.continuousOn
          (fun _ h => h)).congr (fun z hz => hg z hz)
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage hi }
  exact ⟨c, rfl, rfl, fun _ => rfl, hg⟩


/-- A line transverse to the level set supplies a direction in which the
derivative of the defining function is one. -/
private theorem regular (B : X → ℂ) (hB : MDifferentiable Iₙ Iℂ B)
    (x : X) (F : ℂ → X) (hF : MDifferentiable Iℂ Iₙ F)
    (hx : F 0 = x) (hBF : ∀ z, B (F z) = z) :
    let c := chartAt E x
    ∃ w : E, fderiv ℂ (B ∘ c.symm) (c x) w = 1 := by
  intro c
  have hx' : x ∈ c.source := mem_chart_source _ _
  have hc : MDifferentiableAt Iₙ Iₙ c (F 0) := by
    rw [hx]
    exact mdifferentiableAt_atlas (I := Iₙ) (chart_mem_atlas _ _) hx'
  have hd := (hc.comp 0 (hF 0)).differentiableAt
  have hG : DifferentiableAt ℂ (B ∘ c.symm) ((c ∘ F) 0) := by
    rw [Function.comp_apply, hx]
    exact ((hB _).comp _ (mdifferentiableAt_atlas_symm (I := Iₙ)
      (e := c) (chart_mem_atlas _ _) (c.map_source hx'))).differentiableAt
  have he : (B ∘ c.symm) ∘ (c ∘ F) =ᶠ[𝓝 (0 : ℂ)] id := by
    have hm : c.source ∈ 𝓝 (F 0) := hx.symm ▸ c.open_source.mem_nhds hx'
    filter_upwards [(hF 0).continuousAt.preimage_mem_nhds hm] with z hz
    change B (c.symm (c (F z))) = z
    rw [c.left_inv hz, hBF]
  have he' := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp 0 hG hd, fderiv_id, Function.comp_apply, hx] at he'
  exact ⟨fderiv ℂ (c ∘ F) 0 1, congrArg (fun L => L 1) he'⟩

/-- A level chart extends holomorphically to the ambient manifold, and its
inverse is holomorphic as an ambient-valued map. -/
private theorem level_chart (hn : n = r+1) (B : X → ℂ) (hB : MDifferentiable Iₙ Iℂ B)
    (hP : ∀ x, P x ↔ B x = 0)
    (x : Subtype P) (F : ℂ → X) (hF : MDifferentiable Iℂ Iₙ F)
    (hx : F 0 = x.val) (hBF : ∀ z, B (F z) = z) :
    ∃ c : OpenPartialHomeomorph (Subtype P) H, ∃ q : X → H,
      x ∈ c.source ∧ (∀ y, c y = q y.val) ∧
      (∀ y ∈ c.source, MDifferentiableAt Iₙ Iᵣ q y.val) ∧
      ∀ y ∈ c.target, MDifferentiableAt Iᵣ Iₙ (Subtype.val ∘ c.symm) y := by
  let d := chartAt E x.val
  let b := B ∘ d.symm
  have hx' : x.val ∈ d.source := mem_chart_source _ _
  have hb : DifferentiableOn ℂ b d.target := by
    intro y hy
    exact ((hB _).comp _ (mdifferentiableAt_atlas_symm (I := Iₙ)
      (e := d) (chart_mem_atlas _ _) hy)).differentiableAt.differentiableWithinAt
  have hb' : ContDiffAt ℂ 1 b (d x.val) :=
    ((Liu.smooth_of_differentiableOn d.open_target hb).contDiffAt
      (d.open_target.mem_nhds (d.map_source hx'))).of_le (by simp)
  obtain ⟨w, hw⟩ := regular B hB x.val F hF hx hBF
  obtain ⟨A, L, hL⟩ := complete_linear hn (fderiv ℂ b (d x.val)) w hw
  let G := fun z => (A z, b z)
  have hG : ContDiffAt ℂ 1 G (d x.val) := A.contDiff.contDiffAt.prodMk hb'
  have hG' : HasFDerivAt G (L : E →L[ℂ] H × ℂ) (d x.val) := by
    rw [hL]
    exact A.hasFDerivAt.prodMk (hb'.differentiableAt one_ne_zero).hasFDerivAt
  let T := hG.toOpenPartialHomeomorph G hG' one_ne_zero
  have ht : d x.val ∈ T.source := hG.mem_toOpenPartialHomeomorph_source hG' one_ne_zero
  have hi : ContDiffAt ℂ 1 T.symm (T (d x.val)) := hG.to_localInverse hG' one_ne_zero
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (hi.eventually (by decide))
  let e := d.trans (T.symm.restrOpen U ho).symm
  have he : x.val ∈ e.source := ⟨hx',ht,hu⟩
  have hp (y : X) (hy : y ∈ e.source) : P y ↔ (e y).2 = 0 := by
    change P y ↔ B (d.symm (d y)) = 0
    rw [d.left_inv hy.1, hP]
  obtain ⟨c,hs,ht',hc,hc'⟩ := restrict_chart x e hp
  refine ⟨c, A ∘ d, hs.symm ▸ (show x ∈ Subtype.val ⁻¹' e.source from he), hc, ?_, ?_⟩
  · intro y hy
    rw [hs] at hy
    exact A.differentiableAt.mdifferentiableAt.comp _
      (mdifferentiableAt_atlas (I := Iₙ) (e := d) (chart_mem_atlas _ _) hy.1)
  · intro y hy
    have he' : (y, (0 : ℂ)) ∈ e.target := by rw [ht'] at hy; exact hy
    have hloc : ContDiffAt ℂ 1 T.symm (y,0) := hU he'.1.2
    have hi' : MDifferentiableAt 𝓘(ℂ, H × ℂ) Iₙ e.symm (y,0) :=
      (mdifferentiableAt_atlas_symm (I := Iₙ) (e := d)
        (chart_mem_atlas _ _) he'.2).comp _
        (hloc.differentiableAt one_ne_zero).mdifferentiableAt
    have hsec : DifferentiableAt ℂ (fun z : H => (z,(0 : ℂ))) y :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    apply (hi'.comp y hsec.mdifferentiableAt).congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds hy] with z hz using hc' z hz


/-- The induced complex atlas of a regular level set. A holomorphic
section through each point detects regularity without a rank hypothesis. -/
theorem atlas_of_sections (hn : n = r+1) (B : X → ℂ) (hB : MDifferentiable Iₙ Iℂ B)
    (hP : ∀ x, P x ↔ B x = 0)
    (hs : ∀ x : Subtype P, ∃ F : ℂ → X, MDifferentiable Iℂ Iₙ F ∧
      F 0 = x.val ∧ ∀ z, B (F z) = z) :
    ∃ a : ChartedSpace H (Subtype P), letI := a
      IsManifold Iᵣ 1 (Subtype P) ∧ MDifferentiable Iᵣ Iₙ (@Subtype.val _ P) ∧
      ∀ f : X → Subtype P, MDifferentiable Iₙ Iₙ (Subtype.val ∘ f) →
        MDifferentiable Iₙ Iᵣ f := by
  choose F hF h₀ h₁ using hs
  choose c q hx he hd hi using
    fun x => level_chart hn B hB hP x (F x) (hF x) (h₀ x) (h₁ x)
  let a : ChartedSpace H (Subtype P) :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hx
      chart_mem_atlas := fun x => mem_range_self x }
  let _ : ChartedSpace H (Subtype P) := a
  have hm : IsManifold Iᵣ 1 (Subtype P) := by
    apply isManifold_of_contDiffOn
    intro e e' h h'
    obtain ⟨x,rfl⟩ := (show e ∈ range c from h)
    obtain ⟨y,rfl⟩ := (show e' ∈ range c from h')
    let t := (c x).symm.trans (c y)
    have hdiff : DifferentiableOn ℂ t t.source := by
      intro z hz
      have hq := (hd y ((c x).symm z) hz.2).comp z (hi x z hz.1)
      have ht : (t : H → H) = q y ∘ Subtype.val ∘ (c x).symm :=
        funext fun u => he y ((c x).symm u)
      exact (ht.symm ▸ hq.differentiableAt).differentiableWithinAt
    have ht : ContDiffOn ℂ ∞ t t.source := by
      apply contDiffOn_pi.mpr
      intro j
      apply Liu.smooth_of_differentiableOn t.open_source
      let L : H →L[ℂ] ℂ := ContinuousLinearMap.proj j
      exact L.differentiable.comp_differentiableOn hdiff
    exact (ht.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).mono fun _ h => h.1
  refine ⟨a,hm,?_,?_⟩
  · intro x
    apply (mdifferentiableAt_iff_source_of_mem_source (mem_chart_source H x)).mpr
    exact (hi x _ ((c x).map_source (hx x))).mdifferentiableWithinAt
  · intro f hf x
    refine mdifferentiableAt_iff_target.mpr
      ⟨IsInducing.subtypeVal.continuousAt_iff.mpr (hf x).continuousAt, ?_⟩
    have ht : (extChartAt Iᵣ (f x) ∘ f) = q (f x) ∘ Subtype.val ∘ f :=
      funext fun z => he (f x) (f z)
    rw [ht]
    exact (hd (f x) _ (hx (f x))).comp x (hf x)

end KahlerRigidity.HolomorphicLevel
