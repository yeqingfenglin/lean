import KahlerRigidity.AtlasInverse
import KahlerRigidity.HolomorphicFlowAction

/-!
# Joint holomorphicity of translations

Compatibility of the forward complex charts suffices for a smooth
complex-linear flow to act by holomorphic maps. Joint holomorphicity
then follows from continuity and the one-variable Schwarz estimate,
without assuming real differentiability of the inverse charts.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter Topology PoincareMT
open scoped Manifold ContDiff

namespace KahlerRigidity.LinearFactor

open Metric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Separate holomorphicity and continuity imply joint complex
differentiability. Only the second variable is scalar. -/
theorem joint {F : E × ℂ → H} {a : E} {b : ℂ}
    (hf : ∀ᶠ p in 𝓝 (a,b), ContinuousAt F p ∧
      DifferentiableAt ℂ (fun z => F (z,p.2)) p.1 ∧
      DifferentiableAt ℂ (fun z => F (p.1,z)) p.2) :
    DifferentiableAt ℂ F (a,b) := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf
  have h (p : E × ℂ) (hp : p ∈ closedBall (a,b) r) :
      ContinuousAt F p ∧ DifferentiableAt ℂ (fun z => F (z,p.2)) p.1 ∧
      DifferentiableAt ℂ (fun z => F (p.1,z)) p.2 := hs hp
  have hsub {x : E} {y : ℂ} (hx : x ∈ ball a r) (hy : y ∈ ball b r) :
      (x,y) ∈ closedBall (a,b) r := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (mem_ball.mp hx).le (mem_ball.mp hy).le
  have huc := (isCompact_closedBall (a,b) r).uniformContinuousOn_of_continuous
    (f:=F) (fun p hp => (h p hp).1.continuousWithinAt)
  let G := fun p : E × ℂ => F (p.1,b) + F (a,p.2)
  have hd : DifferentiableAt ℂ G (a,b) :=
    (hf.self_of_nhds.2.1.comp (a,b) differentiableAt_fst).add
      (hf.self_of_nhds.2.2.comp (a,b) differentiableAt_snd)
  suffices HasFDerivAt (F-G) (0 : (E × ℂ) →L[ℂ] H) (a,b) by
    simpa using this.differentiableAt.add hd
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.mp huc (ε*r/2) (by positivity)
  filter_upwards [ball_mem_nhds (a,b) (lt_min hr hδ)] with p hp
  obtain ⟨x,y⟩ := p
  have hxy := mem_ball.mp hp
  rw [Prod.dist_eq] at hxy
  have hx : x ∈ ball a r := mem_ball.mpr
    (lt_of_le_of_lt (le_max_left _ _) (lt_min_iff.mp hxy).1)
  have hy : y ∈ ball b r := mem_ball.mpr
    (lt_of_le_of_lt (le_max_right _ _) (lt_min_iff.mp hxy).1)
  let T := fun z : ℂ => F (x,z) - F (a,z)
  have hT : DifferentiableOn ℂ T (ball b r) := fun z hz =>
    ((h (x,z) (hsub hx hz)).2.2.sub
      (h (a,z) (hsub (mem_ball_self hr) hz)).2.2).differentiableWithinAt
  have ht (z : ℂ) (hz : z ∈ ball b r) : ‖T z‖ < ε*r/2 := by
    rw [show T z = F (x,z) - F (a,z) from rfl, ← dist_eq_norm]
    apply hδ' _ (hsub hx hz) _ (hsub (mem_ball_self hr) hz)
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    exact lt_of_le_of_lt (le_max_left _ _) (lt_min_iff.mp hxy).2
  have hm : MapsTo T (ball b r) (closedBall (T b) (ε*r)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    linarith [norm_sub_le (T z) (T b),ht z hz,ht b (mem_ball_self hr)]
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball hT hm hy
  rw [mul_div_cancel_right₀ ε hr.ne'] at hh
  have he : (F-G) (x,y) - (F-G) (a,b) = T y - T b := by
    simp only [Pi.sub_apply,G,T]
    abel
  rw [zero_apply,sub_zero, he, ← dist_eq_norm, ← dist_eq_norm,Prod.dist_eq]
  exact hh.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le)

variable {n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)

theorem joint_manifold {F : X × ℂ → X} (hc : Continuous F)
    (hx : ∀ z, MDifferentiable Iₙ Iₙ (fun x => F (x,z)))
    (hz : ∀ x, MDifferentiable 𝓘(ℂ, ℂ) Iₙ (fun z => F (x,z))) :
    MDifferentiable ((Iₙ).prod 𝓘(ℂ, ℂ)) Iₙ F := by
  rintro ⟨a,b⟩
  let c := chartAt (Fin n → ℂ) a
  let d := chartAt (Fin n → ℂ) (F (a,b))
  have ha : a ∈ c.source := mem_chart_source _ _
  have hd : F (a,b) ∈ d.source := mem_chart_source _ _
  let T : (Fin n → ℂ) × ℂ → X := fun q => F (c.symm q.1,q.2)
  have hT (q : (Fin n → ℂ) × ℂ) (hq : q.1 ∈ c.target) : ContinuousAt T q :=
    hc.continuousAt.comp (((c.continuousAt_symm hq).comp continuousAt_fst).prodMk continuousAt_snd)
  have h₁ : ∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 (c a,b), q.1 ∈ c.target :=
    continuousAt_fst.eventually (c.open_target.eventually_mem (c.map_source ha))
  have h₂ : ∀ᶠ q in 𝓝 (c a,b), T q ∈ d.source :=
    (hT (c a,b) (c.map_source ha)).eventually
      (d.open_source.eventually_mem (by simpa [T,c.left_inv ha] using hd))
  refine mdifferentiableAt_iff_target.mpr ⟨hc.continuousAt,?_⟩
  apply (mdifferentiableAt_iff_source_of_mem_source (mem_chart_source _ (a,b))).mpr
  apply MDifferentiableAt.mdifferentiableWithinAt
  suffices DifferentiableAt ℂ (d ∘ T) (c a,b) from this.mdifferentiableAt
  apply joint
  filter_upwards [h₁,h₂] with q hq hq'
  have hmd := mdifferentiableAt_atlas (I:=Iₙ) (e:=d) (chart_mem_atlas _ _) hq'
  have hmc := mdifferentiableAt_atlas_symm (I:=Iₙ) (e:=c) (chart_mem_atlas _ _) hq
  refine ⟨hmd.continuousAt.comp (hT q hq),?_,?_⟩
  · exact (hmd.comp q.1 ((hx q.2 _).comp q.1 hmc)).differentiableAt
  exact (hmd.comp q.2 (hz (c.symm q.1) _)).differentiableAt

variable {m : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X]
  [IsManifold (𝓡 (m+1)) ∞ X] {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}
  (K : Liu.ParallelComplexStructure D)

local notation "I₀" => (𝓡 (m+1))

/-- Holomorphicity criterion for smooth maps preserving the given complex
structure. Both domain and codomain use the original complex atlas. -/
theorem holomorphic_map (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    {F : X → X} (hs : ContMDiff I₀ I₀ ∞ F)
    (hJ : ∀ x v, mfderiv I₀ I₀ F x (K.J x v) = K.J (F x) (mfderiv I₀ I₀ F x v)) :
    MDifferentiable Iₙ Iₙ F := by
  intro p
  let c := chartAt (Fin n → ℂ) (F p)
  have hp : F p ∈ c.source := mem_chart_source _ _
  have ho := c.open_source.preimage hs.continuous
  have h (i : Fin n) : MDifferentiableAt Iₙ 𝓘(ℂ, ℂ) (fun x => c (F x) i) p := by
    let L : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hl : MDifferentiableOn Iₙ 𝓘(ℂ, ℂ) (L ∘ c) c.source :=
      fun y hy => (L.differentiableAt.mdifferentiableAt.comp y
        (mdifferentiableAt_atlas (I:=Iₙ) (e:=c) (chart_mem_atlas _ _) hy)).mdifferentiableWithinAt
    obtain ⟨hs',hJ'⟩ := K.smooth_and_linear_on ha c.open_source hl
    have hh : MDifferentiableOn Iₙ 𝓘(ℂ, ℂ) ((L ∘ c) ∘ F) (F ⁻¹' c.source) := by
      apply K.holomorphic_of_smooth_and_linear_on ha hdim ho
        (hs'.comp hs.contMDiffOn (fun _ hx => hx))
      intro y hy v
      have hd := (hs'.contMDiffAt (c.open_source.mem_nhds (show F y ∈ c.source from hy))).mdifferentiableAt (by simp)
      have he (w) : mvfderiv I₀ ((L ∘ c) ∘ F) y w =
          mvfderiv I₀ (L ∘ c) (F y) (mfderiv I₀ I₀ F y w) := by
        unfold mvfderiv
        rw [mfderiv_comp y hd ((hs y).mdifferentiableAt (by simp))]
        rfl
      rw [he,he,hJ,hJ' _ hy]
    exact hh.mdifferentiableAt (ho.mem_nhds hp)
  refine mdifferentiableAt_iff_target.mpr ⟨(hs p).continuousAt,?_⟩
  apply (mdifferentiableAt_iff_source_of_mem_source (mem_chart_source _ p)).mpr
  apply MDifferentiableAt.mdifferentiableWithinAt
  let d := chartAt (Fin n → ℂ) p
  have hp' : p ∈ d.source := mem_chart_source _ _
  have hm := mdifferentiableAt_atlas_symm (I:=Iₙ) (e:=d)
    (chart_mem_atlas _ _) (d.map_source hp')
  suffices DifferentiableAt ℂ ((c ∘ F) ∘ d.symm) (d p) from this.mdifferentiableAt
  apply differentiableAt_pi.mpr
  intro i
  have hh : MDifferentiableAt Iₙ 𝓘(ℂ, ℂ) (fun x => c (F x) i) (d.symm (d p)) := by
    rw [d.left_inv hp']
    exact h i
  exact (hh.comp _ hm).differentiableAt

variable {u v : X → ℝ} (U : ParallelTranslation D u) (V : ParallelTranslation D v)

omit [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem smooth_action :
    ContMDiff ((I₀).prod 𝓘(ℝ, ℂ)) I₀ ∞ (fun p : X × ℂ => U.action V p.1 p.2) := by
  have hre : ContMDiff ((I₀).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
      (fun p : X × ℂ => p.2.re) := Complex.reCLM.contDiff.contMDiff.comp contMDiff_snd
  have him : ContMDiff ((I₀).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
      (fun p : X × ℂ => p.2.im) := Complex.imCLM.contDiff.contMDiff.comp contMDiff_snd
  exact V.smooth.comp (him.prodMk (U.smooth.comp (hre.prodMk contMDiff_fst)))

/-- Joint holomorphicity of the action from forward atlas compatibility. -/
theorem holomorphic_action (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hJ : ∀ x, D.gradient v x = K.J x (D.gradient u x)) :
    MDifferentiable ((Iₙ).prod 𝓘(ℂ, ℂ)) Iₙ (fun p : X × ℂ => U.action V p.1 p.2) := by
  apply joint_manifold (smooth_action U V).continuous _ (U.holomorphic_orbit V K ha hJ)
  intro z
  exact (holomorphic_map K ha hdim (F:=V.flow z.im) (V.smooth_slice z.im)
    (fun x w => V.preserves_complex_structure K _ _ _)).comp
      (holomorphic_map K ha hdim (F:=U.flow z.re) (U.smooth_slice z.re)
        (fun x w => U.preserves_complex_structure K _ _ _))

end KahlerRigidity.LinearFactor
