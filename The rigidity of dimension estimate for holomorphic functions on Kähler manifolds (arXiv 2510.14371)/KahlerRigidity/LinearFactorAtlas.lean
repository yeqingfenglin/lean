import KahlerRigidity.LiuAtlas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Real smooth charts on regular complex level sets

A smooth right inverse through each point supplies a real-linear right
inverse on tangent spaces. Completing this to local coordinates gives
a smooth real atlas for the level set with its original topology.
The atlas also detects smooth maps into the level set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter Topology PoincareMT
open scoped Manifold ContDiff

namespace KahlerRigidity.LinearFactor.RealLevel

variable {n r : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {P : X → Prop}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanSpace ℝ (Fin r)
local notation "Iₙ" => (𝓡 n)
local notation "Iᵣ" => (𝓡 r)
local notation "Iℂ" => 𝓘(ℝ, ℂ)

private theorem complete_linear (hn : n = r+2) (L : E →L[ℝ] ℂ) (w : ℂ →L[ℝ] E)
    (hw : ∀ z, L (w z) = z) : ∃ A : E →L[ℝ] H, (A.prod L).IsInvertible := by
  let K := LinearMap.ker L.toLinearMap
  have hs : Function.Surjective L.toLinearMap := fun z => ⟨_,hw z⟩
  have hr : Module.finrank ℝ K = Module.finrank ℝ H := by
    have hd := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin] at hd
    change Module.finrank ℝ (LinearMap.ker L.toLinearMap) = _
    rw [finrank_euclideanSpace_fin]
    omega
  let e : K ≃ₗ[ℝ] H := (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hr).some
  let q : E →ₗ[ℝ] K :=
    (LinearMap.id - w.toLinearMap.comp L.toLinearMap).codRestrict K fun x => by
      change L (x - w (L x)) = 0
      rw [map_sub,hw,sub_self]
  let A := (e.toLinearMap.comp q).toContinuousLinearMap
  refine ⟨A, ?_⟩
  have hi : Function.Injective (A.prod L).toLinearMap := by
    intro x y he
    have h₁ : e (q x) = e (q y) := congrArg Prod.fst he
    have h₂ : L x = L y := congrArg Prod.snd he
    have hh : x - w (L x) = y - w (L y) := congrArg Subtype.val (e.injective h₁)
    rw [h₂] at hh
    exact sub_left_injective hh
  have hsur : Function.Surjective (A.prod L).toLinearMap := by
    rintro ⟨y,z⟩
    let v := e.symm y
    have hv : L v.val = 0 := v.property
    have h : L (v.val + w z) = z := by
      rw [map_add, hw, hv, zero_add]
    have hq : q (v.val + w z) = v := by
      apply Subtype.ext
      change v.val + w z - w (L (v.val + w z)) = v.val
      rw [h, add_sub_cancel_right]
    refine ⟨v.val + w z, Prod.ext ?_ h⟩
    change e (q (v.val + w z)) = y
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



/-- Recover full smoothness of the inverse on any open set where the
inverse is differentiable and the forward map is smooth. -/
private theorem smooth_inverse {A C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (T : OpenPartialHomeomorph A C) {y : C} (hy : y ∈ T.target)
    (ht : ContDiffAt ℝ ∞ T (T.symm y)) (hi : ContDiffAt ℝ 1 T.symm y) :
    ContDiffAt ℝ ∞ T.symm y := by
  let D := fderiv ℝ T (T.symm y)
  let J := fderiv ℝ T.symm y
  have hd := ht.differentiableAt (by simp)
  have hj := hi.differentiableAt one_ne_zero
  have he : T ∘ T.symm =ᶠ[𝓝 y] id := by
    filter_upwards [T.open_target.mem_nhds hy] with z hz using T.right_inv hz
  have he' : T.symm ∘ T =ᶠ[𝓝 (T.symm y)] id := by
    filter_upwards [T.open_source.mem_nhds (T.map_target hy)] with z hz using T.left_inv hz
  have h₁ := he.fderiv_eq (𝕜:=ℝ)
  have h₂ := he'.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ hd hj, fderiv_id] at h₁
  rw [fderiv_comp _ (show DifferentiableAt ℝ T.symm (T (T.symm y)) by
    rwa [T.right_inv hy]) hd, T.right_inv hy, fderiv_id] at h₂
  let L : A ≃L[ℝ] C := {
    toLinearMap := D.toLinearMap
    invFun := J
    left_inv := fun x => congrArg (fun R => R x) h₂
    right_inv := fun z => congrArg (fun R => R z) h₁
    continuous_toFun := D.continuous
    continuous_invFun := J.continuous }
  exact T.contDiffAt_symm (f₀':=L) hy hd.hasFDerivAt ht

private theorem regular (B : X → ℂ) (hB : ContMDiff Iₙ Iℂ ∞ B)
    (x : X) (F : ℂ → X) (hF : ContMDiff Iℂ Iₙ ∞ F)
    (hx : F 0 = x) (hBF : ∀ z, B (F z) = z) :
    let c := chartAt E x
    ∃ w : ℂ →L[ℝ] E, ∀ z, fderiv ℝ (B ∘ c.symm) (c x) (w z) = z := by
  intro c
  have hx' : x ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffAt Iₙ Iₙ ∞ c (F 0) := by
    rw [hx]
    exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hx'
  have hd := (hc.comp 0 (hF 0)).contDiffAt.differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (B ∘ c.symm) ((c ∘ F) 0) := by
    rw [Function.comp_apply, hx]
    have hci : ContMDiffAt Iₙ Iₙ ∞ c.symm (c x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (c.map_source hx')
    exact ((hB _).comp _ hci).contDiffAt.differentiableAt (by simp)
  have he : (B ∘ c.symm) ∘ (c ∘ F) =ᶠ[𝓝 (0 : ℂ)] id := by
    have hm : c.source ∈ 𝓝 (F 0) := hx.symm ▸ c.open_source.mem_nhds hx'
    filter_upwards [(hF 0).continuousAt.preimage_mem_nhds hm] with z hz
    change B (c.symm (c (F z))) = z
    rw [c.left_inv hz, hBF]
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp 0 hG hd, fderiv_id, Function.comp_apply, hx] at he'
  exact ⟨fderiv ℝ (c ∘ F) 0, fun z => congrArg (fun L => L z) he'⟩

private theorem level_chart (hn : n = r+2) (B : X → ℂ) (hB : ContMDiff Iₙ Iℂ ∞ B)
    (hP : ∀ x, P x ↔ B x = 0)
    (x : Subtype P) (F : ℂ → X) (hF : ContMDiff Iℂ Iₙ ∞ F)
    (hx : F 0 = x.val) (hBF : ∀ z, B (F z) = z) :
    ∃ c : OpenPartialHomeomorph (Subtype P) H, ∃ q : X → H,
      x ∈ c.source ∧ (∀ y, c y = q y.val) ∧
      (∀ y ∈ c.source, ContMDiffAt Iₙ Iᵣ ∞ q y.val) ∧
      ∀ y ∈ c.target, ContMDiffAt Iᵣ Iₙ ∞ (Subtype.val ∘ c.symm) y := by
  let d := chartAt E x.val
  let b := B ∘ d.symm
  have hx' : x.val ∈ d.source := mem_chart_source _ _
  have hdi (y : E) (hy : y ∈ d.target) : ContMDiffAt Iₙ Iₙ ∞ d.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hy
  have hb (y : E) (hy : y ∈ d.target) : ContDiffAt ℝ ∞ b y :=
    ((hB _).comp y (hdi y hy)).contDiffAt
  obtain ⟨w, hw⟩ := regular B hB x.val F hF hx hBF
  obtain ⟨A, L, hL⟩ := complete_linear hn (fderiv ℝ b (d x.val)) w hw
  let G := fun z => (A z, b z)
  have hG (y : E) (hy : y ∈ d.target) : ContDiffAt ℝ ∞ G y :=
    A.contDiff.contDiffAt.prodMk (hb y hy)
  have hG₀ := hG _ (d.map_source hx')
  have hG' : HasFDerivAt G (L : E →L[ℝ] H × ℂ) (d x.val) := by
    rw [hL]
    exact A.hasFDerivAt.prodMk ((hb _ (d.map_source hx')).differentiableAt (by simp)).hasFDerivAt
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  let T := hG₀.toOpenPartialHomeomorph G hG' hinf
  have ht : d x.val ∈ T.source := hG₀.mem_toOpenPartialHomeomorph_source hG' hinf
  have hi : ContDiffAt ℝ 1 T.symm (T (d x.val)) := (hG₀.to_localInverse hG' hinf).of_le (by simp)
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
    have hd : ContMDiffAt Iₙ Iₙ ∞ d y.val :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hy.1
    exact A.contDiff.contDiffAt.contMDiffAt.comp _ hd
  · intro y hy
    have he' : (y, (0 : ℂ)) ∈ e.target := by rw [ht'] at hy; exact hy
    have hloc : ContDiffAt ℝ ∞ T.symm (y,0) :=
      smooth_inverse T he'.1.1 (hG _ he'.2) (hU he'.1.2)
    have hi' : ContMDiffAt 𝓘(ℝ, H × ℂ) Iₙ ∞ e.symm (y,0) :=
      (hdi _ he'.2).comp _ hloc.contMDiffAt
    have hsec : ContDiffAt ℝ ∞ (fun z : H => (z,(0 : ℂ))) y :=
      contDiffAt_id.prodMk contDiffAt_const
    apply (hi'.comp y hsec.contMDiffAt).congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds hy] with z hz using hc' z hz

/-- Smooth structure on the actual level set. The map into the level set
used below will be the retraction given by the two gradient flows. -/
theorem atlas_of_sections (hn : n = r+2) (B : X → ℂ) (hB : ContMDiff Iₙ Iℂ ∞ B)
    (hP : ∀ x, P x ↔ B x = 0)
    (hs : ∀ x : Subtype P, ∃ F : ℂ → X, ContMDiff Iℂ Iₙ ∞ F ∧
      F 0 = x.val ∧ ∀ z, B (F z) = z) :
    ∃ a : ChartedSpace H (Subtype P), letI := a
      IsManifold Iᵣ ∞ (Subtype P) ∧ ContMDiff Iᵣ Iₙ ∞ (@Subtype.val _ P) ∧
      ∀ f : X → Subtype P, ContMDiff Iₙ Iₙ ∞ (Subtype.val ∘ f) →
        ContMDiff Iₙ Iᵣ ∞ f := by
  choose F hF h₀ h₁ using hs
  choose c q hx he hd hi using
    fun x => level_chart hn B hB hP x (F x) (hF x) (h₀ x) (h₁ x)
  let a : ChartedSpace H (Subtype P) :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hx
      chart_mem_atlas := fun x => mem_range_self x }
  let _ : ChartedSpace H (Subtype P) := a
  have hm : IsManifold Iᵣ ∞ (Subtype P) := by
    apply isManifold_of_contDiffOn
    intro e e' h h'
    obtain ⟨x,rfl⟩ := (show e ∈ range c from h)
    obtain ⟨y,rfl⟩ := (show e' ∈ range c from h')
    let t := (c x).symm.trans (c y)
    have ht : ContDiffOn ℝ ∞ t t.source := by
      intro z hz
      have hq := (hd y ((c x).symm z) hz.2).comp z (hi x z hz.1)
      have ht : (t : H → H) = q y ∘ Subtype.val ∘ (c x).symm :=
        funext fun u => he y ((c x).symm u)
      exact (ht.symm ▸ hq.contDiffAt).contDiffWithinAt
    exact ht.mono fun _ h => h.1
  refine ⟨a,hm,?_,?_⟩
  · intro x
    apply (contMDiffAt_iff_source_of_mem_source (mem_chart_source H x)).mpr
    exact (hi x _ ((c x).map_source (hx x))).contMDiffWithinAt
  · intro f hf x
    refine contMDiffAt_iff_target.mpr
      ⟨IsInducing.subtypeVal.continuousAt_iff.mpr (hf x).continuousAt, ?_⟩
    have ht : (extChartAt Iᵣ (f x) ∘ f) = q (f x) ∘ Subtype.val ∘ f :=
      funext fun z => he (f x) (f z)
    rw [ht]
    exact (hd (f x) _ (hx (f x))).comp x (hf x)

end KahlerRigidity.LinearFactor.RealLevel
