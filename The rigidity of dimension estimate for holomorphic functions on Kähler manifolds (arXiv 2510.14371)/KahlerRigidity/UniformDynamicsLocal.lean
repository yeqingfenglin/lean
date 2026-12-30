import KahlerRigidity.UniformDynamicsScaling

/-!
# Local transport along the eigendirections

In an eigenfunction chart we prescribe all coordinate values by
exponential scaling. The pointwise tangent condition shows that every
other eigenfunction solves its scalar equation along the resulting
curve. No vector field regularity or flow theorem is required.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter
open scoped Topology ContDiff Manifold

namespace KahlerRigidity.UniformDynamics

open CheegerColding CheegerColding.HolomorphicImage

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {E : Set (X → ℂ)} {w : (X → ℂ) → ℝ}

local notation "A" => (Fin n → ℂ)
local notation "J" => 𝓘(ℂ, Fin n → ℂ)
local notation "C" => 𝓘(ℂ,ℂ)

def LocalAction (E : Set (X → ℂ)) (w : (X → ℂ) → ℝ) :=
  ∀ x : X, ∀ᶠ t : ℝ in 𝓝 0, ∃ y : X, ∀ f ∈ E, f y = factor (w f) t * f x

theorem inverse_regular {G : X → A} (hg : MDifferentiable J J G)
    (U : OpenPartialHomeomorph X A) (he : EqOn G U U.source)
    {z : A} (hz : z ∈ U.target) (hr : U.symm z ∈ regular G) :
    MDifferentiableAt J J U.symm z := by
  obtain ⟨V,hv,hV,hd⟩ := inverse_branch_of_regular hg hr
  have hu : G (U.symm z) = z := (he (U.map_target hz)).trans (U.right_inv hz)
  rw [hu] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [U.open_target.mem_nhds hz,
    (U.symm.continuousAt hz).eventually_mem (V.open_source.mem_nhds hv)] with y hy hy'
  have h : V (U.symm y) = y :=
    (hV hy').symm.trans ((he (U.map_target hy)).trans (U.right_inv hy))
  exact (V.left_inv hy').symm.trans (congrArg V.symm h)

variable {m : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
local notation "Iᵣ" => (𝓡 m)
local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "I₁" => 𝓘(ℝ, Fin n → ℂ)

omit [IsManifold J 1 X] [ChartedSpace (Fin n → ℂ) X] in
theorem real_component {G : X → A} (hg : MDifferentiable Iᵣ I₁ G) (q : X)
    (v : TangentSpace Iᵣ q) (i : Fin n) :
    mvfderiv Iᵣ (fun x => G x i) q v = mfderiv Iᵣ I₁ G q v i := by
  let P : A →L[ℝ] ℂ := ContinuousLinearMap.proj i
  change mvfderiv Iᵣ (P ∘ G) q v = _
  have hP : MDifferentiableAt I₁ I₀ P (G q) := P.differentiableAt.mdifferentiableAt
  unfold mvfderiv
  rw [mfderiv_comp _ hP (hg q)]
  simp only [ContinuousLinearMap.comp_apply,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  rfl

omit [IsManifold J 1 X] [ChartedSpace (Fin n → ℂ) X] in
theorem pulled_derivative {G : X → A} {φ : A → ℂ}
    (hg : MDifferentiable Iᵣ I₁ G) {x : X} {z : A} (hφ : DifferentiableAt ℝ φ z)
    (he : G x = z) {f : X → ℂ} (hl : f =ᶠ[𝓝 x] φ ∘ G) (v : TangentSpace Iᵣ x) :
    fderiv ℝ φ z (mfderiv Iᵣ I₁ G x v) = mvfderiv Iᵣ f x v := by
  subst z
  unfold mvfderiv
  rw [hl.mfderiv_eq,hl.self_of_nhds,mfderiv_comp _ hφ.mdifferentiableAt (hg x),
    mfderiv_eq_fderiv]
  rfl

theorem local_action (H : Coordinates n E)
    (hs : ∀ f ∈ E, ContMDiff Iᵣ I₀ ∞ f)
    (hv : ∀ x, ∃ v : TangentSpace Iᵣ x, ∀ f ∈ E,
      mvfderiv Iᵣ f x v = (w f:ℂ)*f x) : LocalAction E w := by
  intro q
  obtain ⟨F,hF⟩ := H.regular q
  let G := tuple F
  have hg := tuple_hol H.hol F
  have hsG : ContMDiff Iᵣ I₁ ∞ G :=
    contMDiff_pi_space.mpr fun i => hs _ (F i).property
  have hG := hsG.mdifferentiable (by simp)
  obtain ⟨U,hq,he,-⟩ := inverse_branch_of_regular hg hF
  let γ := fun t => scale F w t (G q)
  have hγ (t : ℝ) : HasDerivAt γ
      (fun i => (w (F i).val:ℂ)*γ t i) t := scale_deriv F w (G q) t
  have hzero : γ 0 = U q := (scale_zero F w (G q)).trans (he hq)
  have hlim : Tendsto γ (𝓝 0) (𝓝 (U q)) := hzero ▸ (hγ 0).continuousAt
  have hlim' : Tendsto (U.symm ∘ γ) (𝓝 0) (𝓝 q) := by
    have h := (U.symm.continuousAt (U.map_source hq)).tendsto.comp hlim
    rwa [U.left_inv hq] at h
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp
    ((hlim.eventually_mem (U.open_target.mem_nhds (U.map_source hq))).and
      (hlim'.eventually_mem ((regular_open hg).mem_nhds hF)))
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
  refine ⟨U.symm (γ t),fun f hf => ?_⟩
  let z := f ∘ U.symm ∘ γ
  have hder (s : ℝ) (hs' : s ∈ Metric.ball (0:ℝ) r) :
      HasDerivAt z ((w f:ℂ)*z s) s := by
    obtain ⟨hy,hy'⟩ := hrU hs'
    have hφ : DifferentiableAt ℝ (f ∘ U.symm) (γ s) :=
      ((H.hol f hf _).comp _ (inverse_regular hg U he hy hy')).differentiableAt.restrictScalars ℝ
    let y := U.symm (γ s)
    have hyU : y ∈ U.source := U.map_target hy
    have hyg : G y = γ s := (he hyU).trans (U.right_inv hy)
    obtain ⟨v,hv'⟩ := hv y
    have hmv : mfderiv Iᵣ I₁ G y v = fun i => (w (F i).val:ℂ) * γ s i := by
      funext i
      rw [←real_component hG,←hyg]
      exact hv' _ (F i).property
    have heq : f =ᶠ[𝓝 y] (f ∘ U.symm) ∘ G := by
      filter_upwards [U.open_source.mem_nhds hyU] with a ha
      change f a = f (U.symm (G a))
      rw [show G a = U a from he ha,U.left_inv ha]
    have hh := (pulled_derivative hG hφ hyg heq v).trans (hv' f hf)
    rw [hmv] at hh
    change HasDerivAt ((f ∘ U.symm) ∘ γ) ((w f:ℂ)*f y) s
    rw [←hh]
    exact hφ.hasFDerivAt.comp_hasDerivAt s (hγ s)
  have h₀ : z 0 = f q := by simp only [z,Function.comp_apply,hzero,U.left_inv hq]
  exact (evolve hr hder ht).trans (congrArg (factor (w f) t * ·) h₀)

end KahlerRigidity.UniformDynamics
