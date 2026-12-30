import KahlerRigidity.ChartRank

/-!
# An open chart with a linear projection

If the projection of a chart is linear and the differential has no
larger rank, then the chart is constant on small segments in the
kernel. Injectivity rules out a nonzero kernel. Openness then forces
the projecting map itself to be injective.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

open Set Filter Module Metric
open scoped Topology ContDiff

namespace KahlerRigidity.ChartDimension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem no_constant_line {x v : E} {f : E → F}
    (h : ∀ᶠ t : ℝ in 𝓝 0, f (x + t • v) = f x → x + t • v = x)
    (hc : ∀ᶠ t : ℝ in 𝓝 0, f (x + t • v) = f x) : v = 0 := by
  obtain ⟨t,⟨ht,he⟩,hne⟩ := (((h.and hc).filter_mono
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))).and self_mem_nhdsWithin).exists
  have hzero : t • v = 0 := add_left_cancel ((ht he).trans (add_zero x).symm)
  exact (smul_eq_zero.mp hzero).resolve_left hne

theorem shifted_line (x v : E) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
  have h : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa using h.tendsto 0

theorem vanishing_direction {x v : E} {f : E → F}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ fderiv ℝ f y v = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, f (x + t • v) = f x := by
  let g := fun t : ℝ => x + t • v
  let L : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight v
  have hg (t : ℝ) : HasFDerivAt g L t := by
    have hu : HasFDerivAt (fun t : ℝ => t • v) L t := L.hasFDerivAt
    exact hu.const_add x
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), HasFDerivAt (f ∘ g) (0 : ℝ →L[ℝ] F) t := by
    filter_upwards [(shifted_line x v).eventually h] with t ht
    have hl : (fderiv ℝ f (g t)).comp L = 0 := by
      apply ContinuousLinearMap.ext
      intro a
      change fderiv ℝ f (x+t • v) (a • v) = 0
      rw [map_smul,ht.2,smul_zero]
    rw [← hl]
    exact ht.1.hasFDerivAt.comp t (hg t)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hh
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
  have he : (f ∘ g) t = (f ∘ g) 0 := by
    refine (convex_ball (0:ℝ) r).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ) (fun a ha => (hs ha).differentiableAt.differentiableWithinAt)
      (fun a ha => ?_) ht (mem_ball_self hr)
    rw [fderivWithin_of_isOpen isOpen_ball ha,(hs ha).fderiv]
  simpa only [g,Function.comp_apply,zero_smul,add_zero] using he

variable [FiniteDimensional ℝ E]

theorem injective_linear_part {e : OpenPartialHomeomorph E F} {x : E} (hx : x ∈ e.source)
    {A : E →L[ℝ] F} {P : F →L[ℝ] F} (he : P ∘ e =ᶠ[𝓝 x] A)
    (hr : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ e y ∧ rank (fderiv ℝ e y) ≤ rank A) :
    Function.Injective A := by
  change Function.Injective A.toLinearMap
  rw [← LinearMap.ker_eq_bot]
  refine eq_bot_iff.mpr fun v hv => ?_
  change v = 0
  apply no_constant_line (x := x) (f := e)
  · filter_upwards [(shifted_line x v).eventually (e.open_source.eventually_mem hx)]
      with t ht using e.injOn ht hx
  apply vanishing_direction
  filter_upwards [he.eventuallyEq_nhds,hr] with y hy hh
  have hd := hy.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y P.differentiableAt hh.1,P.fderiv,A.fderiv] at hd
  exact ⟨hh.1,same_kernel hh.2 hd hv⟩

omit [FiniteDimensional ℝ E] in
theorem injective_projection {e : OpenPartialHomeomorph E F} {x : E} (hx : x ∈ e.source)
    {A : E →L[ℝ] F} {P : F →L[ℝ] F} (he : P ∘ e =ᶠ[𝓝 x] A)
    (hi : Function.Injective A) : Function.Injective P := by
  have hn : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ P (e (e.symm z)) = A (e.symm z) := by
    have hl : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
    exact (e.open_target.eventually_mem (e.map_source hx)).and (hl.eventually he)
  change Function.Injective P.toLinearMap
  rw [← LinearMap.ker_eq_bot]
  refine eq_bot_iff.mpr fun v hv => ?_
  change v = 0
  change P v = 0 at hv
  apply no_constant_line (x := e x) (f := P)
  · filter_upwards [(shifted_line (e x) v).eventually hn] with t ht
    generalize hz : e x + t • v = z at *
    intro hp
    obtain ⟨ht₁,ht₂⟩ := ht
    have hs : e.symm z = x := hi <| ht₂.symm.trans <| by
      rw [e.right_inv ht₁,hp]
      exact he.self_of_nhds
    exact (e.right_inv ht₁).symm.trans (congrArg e hs)
  filter_upwards with t
  rw [map_add,map_smul,hv,smul_zero,add_zero]

end KahlerRigidity.ChartDimension
