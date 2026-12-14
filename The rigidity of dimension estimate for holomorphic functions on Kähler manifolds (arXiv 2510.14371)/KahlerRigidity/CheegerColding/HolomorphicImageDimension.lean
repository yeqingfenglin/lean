import KahlerRigidity.LiuAnalytic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# Translates of holomorphic critical values

A complex hypersurface is locally contained in the image of a smooth
parametrization from a complex hyperplane. Adding an arbitrary real
multiple of a fixed vector still leaves at least one real codimension.
This permits perturbing whole segments off the critical values.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Module MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal Manifold

namespace KahlerRigidity.CheegerColding.HolomorphicImage

/-- Extend the image by all real translates in one chosen direction. -/
def sweep {X E : Type*} [Add E] [SMul ℝ E] (f : X → E) (S : Set X) (v : E) : Set E :=
  {y | ∃ x ∈ S, ∃ t : ℝ, y = f x + t • v}

variable {n : ℕ}
local notation "E" => Fin n → ℂ

theorem sweep_local {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {f : X → E} {S : Set X} {v : E} {d : ℝ≥0∞}
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, dimH (sweep f (S ∩ U) v) ≤ d) :
    dimH (sweep f S v) ≤ d := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · have : sweep f ∅ v = ∅ := by ext; simp [sweep]
    rw [this, dimH_empty]
    exact bot_le
  let : Nonempty S := hn.to_subtype
  choose U hU hdim using fun x : S => h x x.property
  choose W hW hw hx using fun x : S => mem_nhds_iff.mp (hU x)
  obtain ⟨T, hcov⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover W
    hw (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hx ⟨z, hz⟩⟩)
  have hs : sweep f S v ⊆ ⋃ i, sweep f (S ∩ U (T i)) v := by
    rintro y ⟨z,hz,t,he⟩
    obtain ⟨i, hz'⟩ := mem_iUnion.mp (hcov hz)
    exact mem_iUnion.mpr ⟨i,z,⟨hz,hW (T i) hz'⟩,t,he⟩
  refine (dimH_mono hs).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun i => hdim (T i)

/-- A defining equation whose differential does not vanish straightens to
a complex hyperplane. Adjoining a real parameter yields a set of empty interior. -/
private theorem local_sweep {S : Set E} {g : E → ℂ} {x : E}
    {f : E → E} (hf : ContDiffAt ℂ 1 f x)
    (hg : ContDiffAt ℂ 1 g x) (hneq : fderiv ℂ g x ≠ 0)
    (hzero : ∀ y ∈ S, g y = 0) (v : E) :
    ∃ U ∈ 𝓝 x, dimH (sweep f (S ∩ U) v) ≤ ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
  let L := fderiv ℂ g x
  obtain ⟨w, hw⟩ : ∃ w : E, L w ≠ 0 := by
    by_contra! h
    exact hneq (ContinuousLinearMap.ext h)
  let u := (L w)⁻¹ • w
  have hu : L u = 1 := by simp [u, hw]
  let H := fun y => y + (g y - L y) • u
  have hH : ContDiffAt ℂ 1 H x :=
    contDiffAt_id.add ((hg.sub L.contDiff.contDiffAt).smul contDiffAt_const)
  have hd : HasFDerivAt H (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) x := by
    have h := (hasFDerivAt_id (𝕜 := ℂ) x).add
      (((hg.differentiableAt one_ne_zero).hasFDerivAt.sub L.hasFDerivAt).smul_const u)
    apply h.congr_fderiv
    ext y i
    simp [L]
  let J := hH.localInverse hd one_ne_zero
  have hj : ContDiffAt ℂ 1 J (H x) := hH.to_localInverse hd one_ne_zero
  have hleft : ∀ᶠ y in 𝓝 x, J (H y) = y :=
    (hH.hasStrictFDerivAt' hd one_ne_zero).eventually_left_inverse
  have hfj : ContDiffAt ℂ 1 f (J (H x)) := by rw [hleft.self_of_nhds]; exact hf
  have hc : ContDiffAt ℝ 1 (f ∘ J) (H x) := (hfj.comp _ hj).restrict_scalars ℝ
  obtain ⟨V, hV, hdiff⟩ := hc.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
  let K := LinearMap.ker L.toLinearMap
  let P : K × ℝ →L[ℝ] E :=
    (K.subtypeL.restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ K ℝ)
  let T := P ⁻¹' ball (H x) r
  let ψ : K × ℝ → E := fun a => f (J (P a)) + a.2 • v
  have hψ : ContDiffOn ℝ 1 ψ T :=
    (hdiff.comp P.contDiff.contDiffOn (fun _ h => hsub h)).add
      (contDiffOn_snd.smul contDiffOn_const)
  have hcv : Convex ℝ T := (convex_ball (H x) r).linear_preimage P.toLinearMap
  have hK : K ≠ ⊤ := by
    intro h
    have h' : u ∈ K := h.symm ▸ Submodule.mem_top
    exact one_ne_zero (hu.symm.trans (show L u = 0 from h'))
  have hdim : finrank ℝ (K × ℝ) ≤ finrank ℝ E - 1 := by
    rw [finrank_prod, Module.finrank_self, ← finrank_mul_finrank ℝ ℂ K,
      ← finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
    have := Submodule.finrank_lt hK
    omega
  let U := {y | J (H y) = y} ∩ H ⁻¹' ball (H x) r
  refine ⟨U, inter_mem hleft (hH.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)), ?_⟩
  have hi : sweep f (S ∩ U) v ⊆ ψ '' T := by
    rintro z ⟨y,⟨hy,hy₁,hy₂⟩,t,rfl⟩
    have hmem : H y ∈ K := by
      change L (H y) = 0
      simp [H, hzero _ hy, hu]
    refine ⟨(⟨H y, hmem⟩, t), hy₂, ?_⟩
    change f (J (H y)) + t • v = f y + t • v
    rw [show J (H y) = y from hy₁]
  refine (dimH_mono hi).trans ((hψ.dimH_image_le hcv Subset.rfl).trans ?_)
  refine (dimH_mono (subset_univ T)).trans ?_
  rw [Real.dimH_univ_eq_finrank]
  exact Nat.cast_le.mpr hdim

/-- A nonzero analytic germ that vanishes at a point has a derivative
vanishing there whose first differential is nonzero. -/
private theorem first_nonzero {g : E → ℂ} {x : E}
    (hg : AnalyticAt ℂ g x) (hx : g x = 0) (hne : ¬ ∀ᶠ y in 𝓝 x, g y = 0) :
    ∃ j : ℕ, iteratedFDeriv ℂ j g x = 0 ∧ fderiv ℂ (iteratedFDeriv ℂ j g) x ≠ 0 := by
  by_contra! h
  have hall (j : ℕ) : iteratedFDeriv ℂ j g x = 0 := by
    induction j with
    | zero => ext u; simp [hx]
    | succ j ih =>
      apply ContinuousMultilinearMap.ext
      intro v
      rw [iteratedFDeriv_succ_apply_left, h j ih]
      rfl
  obtain ⟨p,r,hp⟩ := hg
  apply hne
  filter_upwards [hp.eventually_hasSum_sub] with y hy
  have hz (j : ℕ) : p j (fun _ => y - x) = 0 := by
    have hi := hp.iteratedFDeriv_eq_sum_of_completeSpace (n := j) (fun _ => y - x)
    rw [hall] at hi
    simp only [zero_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  simp only [hz] at hy
  exact hy.unique hasSum_zero

/-- Stratify an analytic zero set by the order of vanishing. A single
component of the last vanishing derivative cuts out a smooth hypersurface
containing the entire stratum near the point. -/
theorem sweep_analytic_zero {S : Set E} {g : E → ℂ} {f : E → E}
    (hf : ∀ x ∈ S, ContDiffAt ℂ 1 f x)
    (hg : ∀ x ∈ S, AnalyticAt ℂ g x)
    (hz : ∀ x ∈ S, g x = 0)
    (hne : ∀ x ∈ S, ¬ ∀ᶠ y in 𝓝 x, g y = 0) (v : E) :
    dimH (sweep f S v) ≤ ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
  let T (j : ℕ) := {x ∈ S | iteratedFDeriv ℂ j g x = 0 ∧ fderiv ℂ (iteratedFDeriv ℂ j g) x ≠ 0}
  have hsub : sweep f S v ⊆ ⋃ j, sweep f (T j) v := by
    rintro y ⟨x,hx,t,rfl⟩
    obtain ⟨j,hj⟩ := first_nonzero (hg _ hx) (hz _ hx) (hne _ hx)
    exact mem_iUnion.mpr ⟨j,x,⟨hx,hj⟩,t,rfl⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun j => sweep_local ?_
  rintro x ⟨hx,_,hder⟩
  let F := iteratedFDeriv ℂ j g
  have hF : ContDiffAt ℂ 1 F x :=
    ((hg _ hx).contDiffAt (n := (1 : ℕ∞ω) + j)).iteratedFDeriv_right le_rfl
  obtain ⟨u,hu⟩ : ∃ u, fderiv ℂ F x u ≠ 0 := by
    by_contra! h
    exact hder (ContinuousLinearMap.ext h)
  have hnorm := norm_ne_zero_iff.mpr hu
  obtain ⟨L,_,hL⟩ := exists_dual_vector ℂ _ hnorm
  refine local_sweep (g := L ∘ F) (hf _ hx) (L.contDiff.contDiffAt.comp x hF) ?_ ?_ v
  · have h := L.hasFDerivAt.comp x (hF.differentiableAt one_ne_zero).hasFDerivAt
    rw [h.fderiv]
    intro he
    have : L (fderiv ℂ F x u) = 0 := by
      change (L.comp (fderiv ℂ F x)) u = 0
      rw [he]
      rfl
    exact hnorm (Complex.ofReal_eq_zero.mp (hL.symm.trans this))
  · intro y hy
    simp only [Function.comp_apply, F, hy.2.1, map_zero]

end KahlerRigidity.CheegerColding.HolomorphicImage

