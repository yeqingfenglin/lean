import PDEWeak.DoCompactness
import PDEWeak.DoHessian

/-!
# Passing the parabolic equation to a smooth limit

Restrict one space-time jet to a time-line and a spatial slice.
Taking independent limits of the time and space derivatives would not
suffice for passing the nonlinear equation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter Metric Set
open scoped ContDiff Topology ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak

section Slices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t : ℝ} {x : E} {u : ℝ × E → ℝ}

private theorem time_derivative (h : ContDiffAt ℝ ∞ u (t,x)) :
    HasDerivAt (fun s => u (s,x)) (fderiv ℝ u (t,x) (1,0)) t := by
  have hd : HasFDerivAt (fun s => u (s,x))
      ((fderiv ℝ u (t,x)).comp (ContinuousLinearMap.inl ℝ ℝ E)) t :=
    (h.differentiableAt (by simp)).hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using hd.hasDerivAt

private def restrictSpace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E)

private theorem space_second (h : ContDiffAt ℝ ∞ u (t,x)) :
    fderiv ℝ (fderiv ℝ (fun y => u (t,y))) x =
      (restrictSpace E).comp ((fderiv ℝ (fderiv ℝ u) (t,x)).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) := by
  have h₂ : ContDiffAt ℝ 2 u (t,x) :=
    h.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have he : fderiv ℝ (fun y => u (t,y)) =ᶠ[𝓝 x]
      (fun y => restrictSpace E (fderiv ℝ u (t,y))) := by
    have hc : Continuous (fun y : E => (t,y)) := continuous_const.prodMk continuous_id
    filter_upwards [(hc.tendsto x).eventually (h₂.eventually (by norm_num))] with y hy
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right t y)).fderiv
  rw [he.fderiv_eq]
  have hD := ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  exact ((restrictSpace E).hasFDerivAt.comp x
    (hD.comp x (hasFDerivAt_prodMk_right t x))).fderiv

end Slices

variable {n : ℕ} {s : Set (ℝ × ComplexModel n)}
  {U : ℕ → ℝ → ComplexModel n → ℝ} {V : ℝ → ComplexModel n → ℝ} {t : ℝ}
  {x : ComplexModel n} {c : ℝ}

/-- A pointwise classical equation survives uniform convergence on a compact
convex neighborhood under derivative estimates. -/
theorem do_equation_limit (hk : IsCompact s) (hconv : Convex ℝ s)
    (hp : s ∈ 𝓝 (t,x)) (hc : 0 < c)
    (hu : ∀ j, ContDiffOn ℝ ∞ (Function.uncurry (U j)) s)
    (hb : DerivativeBounds (fun j => Function.uncurry (U j)) s)
    (hv : TendstoUniformlyOn (fun j => Function.uncurry (U j)) (Function.uncurry V) atTop s)
    (he : ∀ j, (complexHessian (U j t) x).PosDef ∧ ∃ d, HasDerivAt (fun r => U j r x) d t ∧
      (complexHessian (U j t) x).det.re = c * Real.exp d) :
    (complexHessian (V t) x).PosDef ∧ ∃ d, HasDerivAt (fun r => V r x) d t ∧
      (complexHessian (V t) x).det.re = c * Real.exp d := by
  have hi : (interior s).Nonempty := ⟨(t,x),mem_interior_iff_mem_nhds.mpr hp⟩
  have hs := (do_smooth_limit hk hconv hi hu hb hv).contDiffAt hp
  obtain ⟨φ,_,hφ⟩ := do_two_derivatives hk hconv hi hu hb hv
  obtain ⟨hD,hH⟩ := hφ (t,x) hp
  let evalT (D : (ℝ × ComplexModel n) →L[ℝ] ℝ) := D (1,0)
  have ht : Continuous evalT := by unfold evalT; fun_prop
  let evalX (H : (ℝ × ComplexModel n) →L[ℝ] (ℝ × ComplexModel n) →L[ℝ] ℝ) :=
    (restrictSpace (ComplexModel n)).comp (H.comp (ContinuousLinearMap.inr ℝ ℝ (ComplexModel n)))
  have hx : Continuous evalX := by unfold evalX; fun_prop
  have hl : Tendsto (fun j => fderiv ℝ (fderiv ℝ (U (φ j) t)) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (V t)) x)) := by
    have hV : fderiv ℝ (fderiv ℝ (V t)) x =
        evalX (fderiv ℝ (fderiv ℝ (Function.uncurry V)) (t,x)) := space_second hs
    rw [hV]
    exact ((hx.tendsto _).comp hH).congr (fun j => (space_second ((hu (φ j)).contDiffAt hp)).symm)
  have hdet := do_hessian_limit (u := fun j => U (φ j) t) (v := V t) (x := x)
    hc ((ht.tendsto _).comp hD) hl (fun j => (he (φ j)).1) (by
      intro j
      obtain ⟨d,hd,heq⟩ := (he (φ j)).2
      rw [heq, hd.unique (time_derivative ((hu (φ j)).contDiffAt hp))]
      rfl)
  exact ⟨hdet.1,_,time_derivative hs,hdet.2⟩

end PDEWeak
