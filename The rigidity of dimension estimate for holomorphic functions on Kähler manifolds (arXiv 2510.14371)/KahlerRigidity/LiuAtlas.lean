import KahlerRigidity.LiuPluriharmonic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Complex charts and the Riemannian Cauchy–Riemann equations

For finite-dimensional complex domains the directional derivatives of a
holomorphic function are holomorphic. We prove this by differentiating
the one-variable Cauchy formula with respect to its base point. A uniform
Schwarz bound on translated balls justifies differentiation under the
integral before any continuity of the derivative is known.
-/

noncomputable section

namespace KahlerRigidity.Liu
open Filter Metric Set MeasureTheory
open scoped Manifold Topology ContDiff Real

section SeveralVariables

variable {d : ℕ} {s : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → ℂ}

private theorem differentiable_cauchy_integral
    {x v : Fin d → ℂ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f s) (hs : IsOpen s)
    (hb : ∀ y ∈ ball x δ, ∀ z : ℂ, ‖z‖ ≤ r →
      y + z • v ∈ s ∧ dist (f (y + z • v)) (f x) < 1) :
    DifferentiableAt ℂ (fun y => Complex.cderiv r (fun z : ℂ => f (y + z • v)) 0) x := by
  let γ := circleMap 0 r
  let b := fun t => γ t * Complex.I * ((γ t) ^ 2)⁻¹
  let F := fun (y : Fin d → ℂ) (t : ℝ) => b t • f (y + γ t • v)
  let G := fun t : ℝ => b t • fderiv ℂ f (x + γ t • v)
  let μ := volume.restrict (Icc (0 : ℝ) (2 * π))
  have hγ (t : ℝ) : ‖γ t‖ = r := (norm_circleMap_zero r t).trans (abs_of_pos hr)
  have hγc : Continuous γ := continuous_circleMap _ _
  have hbc : Continuous b :=
    (hγc.mul continuous_const).mul ((hγc.pow 2).inv₀ fun t =>
      pow_ne_zero _ (norm_pos_iff.mp ((hγ t).symm ▸ hr)))
  have hFc (y) (hy : y ∈ ball x δ) : Continuous (F y) := by
    refine hbc.smul (hf.continuousOn.comp_continuous
      (continuous_const.add (hγc.smul continuous_const)) ?_)
    exact fun t => (hb y hy _ (hγ t).le).1
  have hG : AEStronglyMeasurable G μ := by
    exact hbc.aestronglyMeasurable.smul
      (((measurable_fderiv ℂ f).comp
        (continuous_const.add (hγc.smul continuous_const)).measurable).aestronglyMeasurable)
  have hlip (t : ℝ) (y) (hy : y ∈ ball x δ) :
      ‖F y t - F x t‖ ≤ ‖b t‖ * (2 / δ) * ‖y - x‖ := by
    let H := fun z => f (z + γ t • v)
    have hd : DifferentiableOn ℂ H (ball x δ) := by
      apply hf.comp (differentiableOn_id.add_const _)
      exact fun z hz => (hb z hz _ (hγ t).le).1
    have hmap : MapsTo H (ball x δ) (closedBall (H x) 2) := by
      intro z hz
      have h₁ : dist (H z) (f x) < 1 := (hb z hz _ (hγ t).le).2
      have h₂ : dist (H x) (f x) < 1 := (hb x (mem_ball_self hδ) _ (hγ t).le).2
      exact mem_closedBall.mpr ((dist_triangle_right (H z) (H x) (f x)).trans (by linarith))
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmap hy
    simp only [dist_eq_norm_sub] at h
    unfold F
    rw [← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hdiff (t : ℝ) : HasFDerivAt (fun y => F y t) (G t) x := by
    have h := hf.differentiableAt
      (hs.mem_nhds (hb x (mem_ball_self hδ) _ (hγ t).le).1)
    exact (h.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℂ) x).add_const _)).const_smul (b t)
  have hint := (hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := F) (bound := fun t => ‖b t‖ * (2 / δ)) (ball_mem_nhds x hδ)
    (fun y hy => (hFc y hy).aestronglyMeasurable)
    (hFc x (mem_ball_self hδ)).integrableOn_Icc hG
    (Eventually.of_forall hlip) (hbc.norm.mul continuous_const).integrableOn_Icc
    (Eventually.of_forall hdiff)).2
  simp only [Complex.cderiv, circleIntegral_def_Icc, deriv_circleMap, sub_zero, smul_smul]
  exact hint.differentiableAt.const_smul (2 * π * Complex.I : ℂ)⁻¹

/-- Holomorphicity of directional derivatives on an open complex domain. -/
theorem differentiable_directional (hs : IsOpen s) (hf : DifferentiableOn ℂ f s)
    (v : Fin d → ℂ) : DifferentiableOn ℂ (fun x => fderiv ℂ f x v) s := by
  intro x hx
  have hcont := (hf.differentiableAt (hs.mem_nhds hx)).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hs.mem_nhds hx) (hcont.preimage_mem_nhds (ball_mem_nhds _ zero_lt_one)))
  have hline : Continuous (fun z : ℂ => z • v) := continuous_id.smul continuous_const
  have hsmall_line : ∀ᶠ z : ℂ in 𝓝 0, z • v ∈ ball (0 : Fin d → ℂ) (ε / 2) := by
    have h₀ : Tendsto (fun z : ℂ => z • v) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using hline.tendsto 0
    exact h₀.eventually (eventually_mem_set.mpr (ball_mem_nhds _ (by positivity)))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hsmall_line
  have hb (y) (hy : y ∈ ball x (ε / 2)) (z : ℂ) (hz : ‖z‖ ≤ r) :
      y + z • v ∈ s ∧ dist (f (y + z • v)) (f x) < 1 := by
    have hsmall := hr' (mem_closedBall.mpr (by rwa [dist_zero_right] : dist z 0 ≤ r))
    apply hball
    rw [mem_ball]
    refine (dist_triangle _ y _).trans_lt ?_
    rw [dist_eq_norm_sub, add_sub_cancel_left]
    rw [mem_ball, dist_zero_right] at hsmall
    exact (add_lt_add hsmall (mem_ball.mp hy)).trans_eq (add_halves _)
  have hδ : 0 < ε / 2 := by positivity
  refine (DifferentiableAt.congr_of_eventuallyEq
    (differentiable_cauchy_integral hr hδ hf hs hb) ?_).differentiableWithinAt
  filter_upwards [ball_mem_nhds x hδ] with y hy
  let l := fun z : ℂ => y + z • v
  have hl : Differentiable ℂ l := by unfold l; fun_prop
  have hl₀ : l 0 = y := by simp [l]
  have hsub : closedBall 0 r ⊆ l ⁻¹' s :=
    fun z hz => (hb y hy z (by simpa only [mem_closedBall, dist_zero_right] using hz)).1
  change fderiv ℂ f y v = Complex.cderiv r (f ∘ l) 0
  rw [Complex.cderiv_eq_deriv (hs.preimage hl.continuous)
    (hf.comp hl.differentiableOn (mapsTo_preimage _ _)) hr hsub]
  have hd : HasDerivAt l v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add y
  have hy' : y ∈ s := by simpa [l] using hsub (mem_closedBall_self hr.le)
  exact ((hf.differentiableAt (hs.mem_nhds hy')).hasFDerivAt.comp_hasDerivAt_of_eq _
    hd hl₀.symm).deriv.symm

/-- Complex differentiability on an open set implies smoothness there. -/
theorem smooth_of_differentiableOn (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) :
    ContDiffOn ℂ ∞ f s := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing f with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs, contDiffOn_clm_apply]
    exact ⟨hf, by simp, fun v => ih (differentiable_directional hs hf v)⟩
end SeveralVariables

namespace ParallelComplexStructure

open PoincareMT
variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Compatibility between the complex and smooth real atlases: the
holomorphic coordinates are smooth over the reals, and their differential
intertwines the prescribed complex structure with multiplication by `i`. -/
def AtlasCompatible (d : ℕ) [ChartedSpace (Fin d → ℂ) X] : Prop :=
  ∀ x : X, let c := chartAt (Fin d → ℂ) x
    ContMDiffAt (𝓡 n) 𝓘(ℝ, Fin d → ℂ) ∞ c x ∧
    ∀ w, mvfderiv (𝓡 n) c x (K.J x w) = Complex.I • mvfderiv (𝓡 n) c x w

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X]
  {f : X → ℂ}

/-- On an open domain holomorphicity gives smoothness and complex linearity
of the differential in the underlying real atlas. -/
theorem smooth_and_linear_on (hc : K.AtlasCompatible d) {U : Set X} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) f U) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ f U ∧
    ∀ x ∈ U, ∀ w, mvfderiv (𝓡 n) f x (K.J x w) = Complex.I * mvfderiv (𝓡 n) f x w := by
  suffices ∀ x ∈ U, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ f x ∧
      ∀ w, mvfderiv (𝓡 n) f x (K.J x w) = Complex.I * mvfderiv (𝓡 n) f x w from
    ⟨fun x hx => (this x hx).1.contMDiffWithinAt, fun x hx => (this x hx).2⟩
  intro x hxU
  let c := chartAt (Fin d → ℂ) x
  let F := f ∘ c.symm
  let V := c.target ∩ c.symm ⁻¹' U
  have hV : IsOpen V := c.continuousOn_symm.isOpen_inter_preimage c.open_target hU
  have hx : x ∈ c.source := mem_chart_source _ _
  have hF : DifferentiableOn ℂ F V := by
    intro z hz
    have hm := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, Fin d → ℂ)) (e := c)
      (chart_mem_atlas _ _) hz.1
    have hd := hf.mdifferentiableAt (hU.mem_nhds (show c.symm z ∈ U from hz.2))
    exact (hd.comp z hm).differentiableAt.differentiableWithinAt
  have hcx : V ∈ 𝓝 (c x) :=
    hV.mem_nhds ⟨c.map_source hx, mem_preimage.mpr ((c.left_inv hx).symm ▸ hxU)⟩
  have heq : f =ᶠ[𝓝 x] F ∘ c := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact congrArg f (c.left_inv hy).symm
  obtain ⟨hcs, hcJ⟩ := hc x
  change ContMDiffAt (𝓡 n) 𝓘(ℝ, Fin d → ℂ) ∞ c x at hcs
  constructor
  · have hs := ((smooth_of_differentiableOn hV hF).contDiffAt hcx).restrict_scalars ℝ
    exact (hs.contMDiffAt.comp x hcs).congr_of_eventuallyEq heq
  · intro w
    have hd := hF.differentiableAt hcx
    have hder (a : TangentSpace (𝓡 n) x) :
        mvfderiv (𝓡 n) f x a = fderiv ℂ F (c x) (mvfderiv (𝓡 n) c x a) := by
      have he : mvfderiv (𝓡 n) f x = mvfderiv (𝓡 n) (F ∘ c) x := by
        unfold mvfderiv
        rw [heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℂ)), heq.eq_of_nhds]
      rw [he]
      unfold mvfderiv
      rw [mfderiv_comp (g := F) (f := c) x (hd.restrictScalars ℝ).mdifferentiableAt
        (hcs.mdifferentiableAt (by simp))]
      simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
        hd.fderiv_restrictScalars (𝕜 := ℝ)]
      rfl
    change ∀ a, mvfderiv (𝓡 n) c x (K.J x a) = Complex.I • mvfderiv (𝓡 n) c x a at hcJ
    rw [hder, hder, hcJ, map_smul, smul_eq_mul]

/-- A function holomorphic in the complex atlas is smooth for the
underlying real manifold and its differential is complex linear. -/
theorem smooth_and_linear (hc : K.AtlasCompatible d)
    (hf : MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) f) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f ∧
    ∀ x w, mvfderiv (𝓡 n) f x (K.J x w) = Complex.I * mvfderiv (𝓡 n) f x w := by
  obtain ⟨hs, hJ⟩ := K.smooth_and_linear_on hc isOpen_univ hf.mdifferentiableOn
  exact ⟨contMDiffOn_univ.mp hs, fun x => hJ x (mem_univ x)⟩

end ParallelComplexStructure
end KahlerRigidity.Liu
