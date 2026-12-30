import KahlerRigidity.UniformDerivationChart
import KahlerRigidity.HighGrowthCoordinates

/-!
# A real weighted family for holomorphic dynamics

Starting with a tangent linear operator preserving the growth filtration,
take its real spectral part on every generalized eigenspace. The new
operator is tangent at all points by extension from a regular tuple.
The weight sign assumption is only needed at one proper growth level.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT
open scoped Topology Manifold ContDiff Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding KahlerRigidity.UniformDerivation

variable {m n d e : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)

theorem growth_chart_derivative (ha : K.AtlasCompatible n)
    {f : X → ℂ} (hf : f ∈ polys n p) (x : X) (v : TangentSpace Iᵣ x) :
    mvfderiv Iᵣ f x v = fderiv ℂ (f ∘ (chartAt E x).symm) (chartAt E x x)
      (mvfderiv Iᵣ (chartAt E x) x v) := by
  let c := chartAt E x
  let H := f ∘ c.symm
  have hx : x ∈ c.source := mem_chart_source _ _
  have hH : DifferentiableAt ℂ H (c x) := (analytic_chart x (hol hf)).differentiableAt
  have he : f =ᶠ[𝓝 x] H ∘ c := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact congrArg f (c.left_inv hy).symm
  have hc := K.contMDiffAt_chart_of_holomorphic ha c (mdifferentiable_chart (I:=Iₙ) x).1 hx
  have heq : mvfderiv Iᵣ f x = mvfderiv Iᵣ (H ∘ c) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq (I:=Iᵣ) (I':=𝓘(ℝ,ℂ)), he.eq_of_nhds]
  rw [heq]
  unfold mvfderiv
  rw [mfderiv_comp (g:=H) (f:=c) x (hH.restrictScalars ℝ).mdifferentiableAt
    (hc.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
    hH.fderiv_restrictScalars (𝕜:=ℝ)]
  rfl

theorem preserving_of_tangent (ha : K.AtlasCompatible n)
    {L : Module.End ℂ (X → ℂ)} (hinv : ∀ k, ∀ f ∈ O n p k, L f ∈ O n p k)
    (htan : ∀ x, ∃ v : TangentSpace Iᵣ x,
      ∀ k, ∀ f ∈ O n p k, L f x = mvfderiv Iᵣ f x v) : Preserving n p L := by
  refine ⟨hinv, fun f hf h hh => ?_⟩
  funext x
  obtain ⟨v,hv⟩ := htan x
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hL (u : X → ℂ) (hu : u ∈ polys n p) :
      L u x = fderiv ℂ (u ∘ c.symm) (c x) (mvfderiv Iᵣ c x v) := by
    obtain ⟨k,hk⟩ := hu
    exact (hv k u hk).trans (K.growth_chart_derivative ha (p:=p) ⟨k,hk⟩ x v)
  rw [hL _ ((polys n p).mul_mem hf hh),Pi.add_apply,Pi.mul_apply,Pi.mul_apply,hL _ hf,hL _ hh]
  have h₁ : DifferentiableAt ℂ (f ∘ c.symm) (c x) :=
    (analytic_chart x (hol hf)).differentiableAt
  have h₂ : DifferentiableAt ℂ (h ∘ c.symm) (c x) :=
    (analytic_chart x (hol hh)).differentiableAt
  rw [show (f*h) ∘ c.symm = (f ∘ c.symm) * (h ∘ c.symm) from rfl,
    fderiv_mul h₁ h₂,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    Function.comp_apply,Function.comp_apply,c.left_inv hx]
  ring

variable [ConnectedSpace X]

/-- A derivation preserving the growth filtration is represented by a
single tangent vector simultaneously on all growth spaces at each point. -/
theorem tangent_of_control
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hctrl : K.JetControl n p)
    {T : Module.End ℂ (X → ℂ)} (hT : Preserving n p T) (q : X) :
    ∃ v : TangentSpace Iᵣ q, ∀ f ∈ polys n p, T f q = mvfderiv Iᵣ f q v := by
  let _ := hctrl.noncompact
  have hfin := K.finite_O ha hc hd (fun x u _ => K.sectional_nonneg hb x u) p
  have hbound := K.dimension_le ha hc hd (fun x u _ => K.sectional_nonneg hb x u) p
  obtain ⟨b,F,hF,_,hr,_⟩ := K.coordinates_of_control ha hdim hc hd hb hctrl q
  obtain ⟨w,hw⟩ := hT.chart_vector hfin hbound hF hr
  obtain ⟨v,hv⟩ := (K.bijective_chartAt_mvfderiv ha hdim q (mem_chart_source _ _)).2 w
  exact ⟨v,fun f hf => by rw [K.growth_chart_derivative ha hf,hv,hw f hf]⟩

theorem growth_derivation_tangent
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    {T : Module.End ℂ (X → ℂ)} (hT : Preserving n p T) (q : X) :
    ∃ v : TangentSpace Iᵣ q, ∀ f ∈ polys n p, T f q = mvfderiv Iᵣ f q v :=
  K.tangent_of_control ha hdim hc hd hb
    (K.jet_control_of_threshold ha hdim hc hd hb hsize) hT q

/-- The real spectral family, with a positive proper subfamily. -/
theorem real_weight_family_of_control
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hctrl : K.JetControl n p)
    (L : Module.End ℂ (X → ℂ)) (hL : Preserving n p L)
    (hpos : ∀ (μ : ℂ) (f : X → ℂ), f ∈ O n p e → (∃ a b, f a ≠ f b) →
      (∃ c : ℂ, ∀ x, L f x = μ * f x + c) → 0 < μ.re)
    (hproper : ∃ (k : ℕ) (F : X → Fin k → ℂ),
      (∀ j, (fun x => F x j) ∈ O n p e) ∧ IsProperMap F) :
    ∃ (S : Set (X → ℂ)) (w : (X → ℂ) → ℝ),
      (∀ f ∈ S, ∃ k, f ∈ O n p k) ∧
      (∀ x, ∃ v : TangentSpace Iᵣ x, ∀ f ∈ S, mvfderiv Iᵣ f x v = (w f : ℂ) * f x) ∧
      (∀ k, ∀ f ∈ O n p k, (fun x => f x - f p) ∈
        Submodule.span ℂ {fun x => h x - h p | h ∈ S}) ∧
      ∃ (r : ℕ) (F : Fin r → X → ℂ), (∀ i, F i ∈ S) ∧
        (∀ i, 0 < w (F i)) ∧ IsProperMap (fun x i => F i x) := by
  let _ := hctrl.noncompact
  have hfin := K.finite_O ha hc hd (fun x u _ => K.sectional_nonneg hb x u) p
  obtain ⟨T,S,w,hT,hh,hw,hspan,hP⟩ := spectral_family hL hfin hpos hproper
  refine ⟨S,w,hh,?_,hspan,hP⟩
  intro x
  obtain ⟨v,hv⟩ := K.tangent_of_control ha hdim hc hd hb hctrl hT x
  exact ⟨v,fun f hf => (hv f (hh f hf)).symm.trans (congrFun (hw f hf) x)⟩

theorem real_weight_family_of_preserving
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    (L : Module.End ℂ (X → ℂ)) (hL : Preserving n p L)
    (hpos : ∀ (μ : ℂ) (f : X → ℂ), f ∈ O n p e → (∃ a b, f a ≠ f b) →
      (∃ c : ℂ, ∀ x, L f x = μ * f x + c) → 0 < μ.re)
    (hproper : ∃ (k : ℕ) (F : X → Fin k → ℂ),
      (∀ j, (fun x => F x j) ∈ O n p e) ∧ IsProperMap F) :
    ∃ (S : Set (X → ℂ)) (w : (X → ℂ) → ℝ),
      (∀ f ∈ S, ∃ k, f ∈ O n p k) ∧
      (∀ x, ∃ v : TangentSpace Iᵣ x, ∀ f ∈ S, mvfderiv Iᵣ f x v = (w f : ℂ) * f x) ∧
      (∀ k, ∀ f ∈ O n p k, (fun x => f x - f p) ∈
        Submodule.span ℂ {fun x => h x - h p | h ∈ S}) ∧
      ∃ (r : ℕ) (F : Fin r → X → ℂ), (∀ i, F i ∈ S) ∧
        (∀ i, 0 < w (F i)) ∧ IsProperMap (fun x i => F i x) :=
  K.real_weight_family_of_control ha hdim hc hd hb
    (K.jet_control_of_threshold ha hdim hc hd hb hsize) L hL hpos hproper

/-- Geometric version for operators given pointwise by tangent vectors. -/
theorem real_weight_family
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    (L : Module.End ℂ (X → ℂ)) (hinv : ∀ k, ∀ f ∈ O n p k, L f ∈ O n p k)
    (htan : ∀ x, ∃ v : TangentSpace Iᵣ x,
      ∀ k, ∀ f ∈ O n p k, L f x = mvfderiv Iᵣ f x v)
    (hpos : ∀ (μ : ℂ) (f : X → ℂ), f ∈ O n p e → (∃ a b, f a ≠ f b) →
      (∃ c : ℂ, ∀ x, L f x = μ * f x + c) → 0 < μ.re)
    (hproper : ∃ (k : ℕ) (F : X → Fin k → ℂ),
      (∀ j, (fun x => F x j) ∈ O n p e) ∧ IsProperMap F) :
    ∃ (S : Set (X → ℂ)) (w : (X → ℂ) → ℝ),
      (∀ f ∈ S, ∃ k, f ∈ O n p k) ∧
      (∀ x, ∃ v : TangentSpace Iᵣ x, ∀ f ∈ S, mvfderiv Iᵣ f x v = (w f : ℂ) * f x) ∧
      (∀ k, ∀ f ∈ O n p k, (fun x => f x - f p) ∈
        Submodule.span ℂ {fun x => h x - h p | h ∈ S}) ∧
      ∃ (r : ℕ) (F : Fin r → X → ℂ), (∀ i, F i ∈ S) ∧
        (∀ i, 0 < w (F i)) ∧ IsProperMap (fun x i => F i x) :=
  K.real_weight_family_of_preserving ha hdim hc hd hb hsize L
    (K.preserving_of_tangent ha hinv htan) hpos hproper

end KahlerRigidity.Liu.ParallelComplexStructure
