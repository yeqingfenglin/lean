import KahlerRigidity.LiuAtlas
import KahlerRigidity.RealInverseApproximation
import PshLines.LeviForm
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Comparison with a harmonic polynomial in a complex line

To test an upper contact confined to a line, penalize displacement in
all transverse directions. The transverse penalty has zero Levi form in
the chosen direction. Compactness lets one work with a finite penalty.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter Metric PshLines
open scoped ContDiff Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure.LocalPSH

variable {n : ℕ}

local notation "E" => (Fin n → ℂ)

/-- Strict upper test property. Only global smooth tests are needed. -/
def StrictOn (u : E → ℝ) (U : Set E) : Prop :=
  ∀ z ∈ U, ∀ F : E → ℝ, ContDiff ℝ ∞ F → IsLocalMax (u - F) z →
    ∀ v, v ≠ 0 → 0 < leviForm F z v

abbrev euclidean (n : ℕ) : (Fin n → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm

def quadratic (z : E) : ℝ := ‖euclidean n z‖ ^ 2

theorem quadratic_smooth : ContDiff ℝ ∞ (quadratic (n:=n)) :=
  (contDiff_norm_sq ℝ).comp ((euclidean n).toContinuousLinearMap.restrictScalars ℝ).contDiff

theorem quadratic_nonneg (z : E) : 0 ≤ quadratic z := sq_nonneg _

@[simp] theorem quadratic_eq_zero (z : E) : quadratic z = 0 ↔ z = 0 := by
  simp [quadratic]

lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)

theorem quadratic_levi (z v : E) : leviForm quadratic z v = quadratic v := by
  let L := (euclidean n).toContinuousLinearMap.restrictScalars ℝ
  have hh (w : E) : realHessian quadratic z w w = 2 * quadratic w := by
    have h := realHessian_comp_affine (u:=fun x => ‖x‖^2) (contDiff_norm_sq ℝ) L 0 z w w
    simp only [zero_add,realHessian_norm_sq,real_inner_self_eq_norm_sq] at h
    exact h
  have hi : quadratic (Complex.I • v) = quadratic v := by simp [quadratic,norm_smul]
  rw [leviForm,hh,hh,hi]
  ring

private theorem penalize {S T : Set E} (hs : IsCompact S) (ht : IsOpen T)
    {x : E} (hx : x ∈ S) {g q : E → ℝ} (hg : Continuous g) (hq : Continuous q)
    (hqn : ∀ z, 0 ≤ q z) (hqx : q x = 0)
    (hb : ∀ z ∈ S, z ∉ T → q z = 0 → g z < g x) (hsub : T ⊆ S) :
    ∃ (M : ℝ) (z : E), z ∈ T ∧ IsLocalMax (fun y => g y - M * q y) z := by
  let A := fun M : ℝ => {z | g z < g x + M * q z}
  have ho (M : ℝ) : IsOpen (A M) :=
    isOpen_lt hg (continuous_const.add (continuous_const.mul hq))
  have hcover : S ∩ Tᶜ ⊆ ⋃ M, A M := by
    intro z hz
    apply mem_iUnion.mpr
    rcases (hqn z).eq_or_lt with h|h
    · exact ⟨0,by simpa [A] using hb z hz.1 hz.2 h.symm⟩
    · refine ⟨(g z - g x + 1) / q z,?_⟩
      change g z < _
      rw [div_mul_cancel₀ _ h.ne']
      linarith
  have hd : Directed (· ⊆ ·) A := by
    have mon : Monotone A := by
      intro a b hab z hz
      exact lt_of_lt_of_le hz (add_le_add_right (mul_le_mul_of_nonneg_right hab (hqn z)) _)
    exact mon.directed_le
  obtain ⟨M,hM⟩ := (hs.inter_right ht.isClosed_compl).elim_directed_cover A ho hcover hd
  obtain ⟨z,hz,hm⟩ := hs.exists_isMaxOn ⟨x,hx⟩
    (hg.sub ((continuous_const (y:=M)).mul hq)).continuousOn
  have hzt : z ∈ T := by
    by_contra hn
    have h₁ : g z < g x + M * q z := hM ⟨hz,hn⟩
    have h₂ : g x - M * q x ≤ g z - M * q z := hm hx
    rw [hqx] at h₂
    linarith
  exact ⟨M,z,hzt,hm.isLocalMax (mem_of_superset (ht.mem_nhds hzt) hsub)⟩

private theorem line_re_levi {F : E → ℂ} (hF : Differentiable ℂ F) (z v : E) :
    leviForm (fun t => (F t).re) z v = 0 := by
  have hs := (smooth_of_differentiableOn isOpen_univ hF.differentiableOn)
  have hs' : ContDiff ℝ 2 (fun t => (F t).re) :=
    Complex.reCLM.contDiff.comp (((contDiffOn_univ.mp hs).restrict_scalars ℝ).of_le two_le_infty)
  have hd : Differentiable ℂ (fun t : ℂ => F (z + t • v)) := by fun_prop
  have h := (hd.analyticAt 0).harmonicAt_re.2.self_of_nhds
  have h' := laplacian_complexLine hs' z v 0
  simp only [zero_smul,add_zero] at h'
  rw [h] at h'
  simpa using h'.symm

private theorem transverse (x : E) {v : E} (hv : v ≠ 0) :
    ∃ (L : E →L[ℂ] ℂ) (q : E → ℝ),
      ContDiff ℝ ∞ q ∧ (∀ z, 0 ≤ q z) ∧ q x = 0 ∧
      (∀ z, q z = 0 → z = x + L (z-x) • v) ∧
      ∀ z, leviForm q z v = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  let L : E →L[ℂ] ℂ := (v i)⁻¹ • (ContinuousLinearMap.proj i)
  have hL : L v = 1 := inv_mul_cancel₀ hi
  let B : E →L[ℂ] E := ContinuousLinearMap.id ℂ _ - L.smulRight v
  have hB (w : E) : B w = w - L w • v := rfl
  have hv₀ : B v = 0 := by rw [hB,hL,one_smul,sub_self]
  let A := B.restrictScalars ℝ
  let q := fun z => quadratic (-B x + A z)
  refine ⟨L,q,quadratic_smooth.comp (contDiff_const.add A.contDiff),
    fun z => quadratic_nonneg _,?_,?_,?_⟩
  · change quadratic (-B x + B x) = 0
    simp
  · intro z hz
    change quadratic (-B x + B z) = 0 at hz
    rw [quadratic_eq_zero,neg_add_eq_zero] at hz
    have he : B (z-x) = 0 := by rw [map_sub,hz,sub_self]
    rw [hB,sub_eq_zero] at he
    rw [← he,add_sub_cancel]
  · intro z
    have h (w : E) (hw : B w = 0) : realHessian q z w w = 0 := by
      rw [show q = (fun y => quadratic (-B x + A y)) from rfl,
        realHessian_comp_affine (quadratic_smooth.of_le two_le_infty) A]
      have hw' : A w = 0 := hw
      simp [hw',realHessian_eq_fderiv]
    rw [leviForm,h v hv₀,h _ (by rw [map_smul,hv₀,smul_zero])]
    norm_num

/-- The deficit from an entire harmonic function somewhere on the
boundary dominates the deficit at the center. -/
theorem StrictOn.line_comparison {u : E → ℝ} (hu : Continuous u)
    {U : Set E} (hs : StrictOn u U) {x v : E} {R : ℝ}
    (hr : ‖v‖ < R) (hsub : closedBall x R ⊆ U) (hv : v ≠ 0)
    {P : ℂ → ℂ} (hp : Differentiable ℂ P) :
    ∃ t ∈ sphere (0:ℂ) 1, u x - (P 0).re ≤ u (x + t • v) - (P t).re := by
  by_contra! hbad
  obtain ⟨L,q,hq,hqn,hqx,hqz,hql⟩ := transverse x hv
  let l := fun z => L (z - x)
  let F := P ∘ l
  let S := closedBall x R ∩ l ⁻¹' closedBall 0 1
  let T := ball x R ∩ l ⁻¹' ball 0 1
  have hl : Differentiable ℂ l := by unfold l; fun_prop
  have hF : Differentiable ℂ F := hp.comp hl
  have hF' : ContDiff ℝ ∞ (fun y => (F y).re) :=
    Complex.reCLM.contDiff.comp ((contDiffOn_univ.mp
      (smooth_of_differentiableOn isOpen_univ hF.differentiableOn)).restrict_scalars ℝ)
  have hS : IsCompact S := (isCompact_closedBall x R).inter_right
    (isClosed_closedBall.preimage hl.continuous)
  have hT : IsOpen T := isOpen_ball.inter (isOpen_ball.preimage hl.continuous)
  have hTS : T ⊆ S := inter_subset_inter ball_subset_closedBall
    (preimage_mono ball_subset_closedBall)
  have hx : x ∈ S := by
    have hR := (norm_nonneg v).trans hr.le
    simp [S,l,hR]
  let g := fun z => u z - (F z).re
  have hg : Continuous g := hu.sub hF'.continuous
  have hb (z : E) (hz : z ∈ S) (hn : z ∉ T) (hz' : q z = 0) : g z < g x := by
    have he : z = x + l z • v := hqz z hz'
    have h₀ : dist (l z) 0 ≤ 1 := mem_closedBall.mp hz.2
    have h₁ : z ∈ ball x R := by
      rw [he,mem_ball,dist_eq_norm_sub,add_sub_cancel_left,norm_smul]
      rw [dist_zero_right] at h₀
      exact (mul_le_of_le_one_left (norm_nonneg _) h₀).trans_lt hr
    have h₂ : l z ∈ sphere (0:ℂ) 1 := mem_sphere.mpr
      (h₀.antisymm (le_of_not_gt fun h => hn ⟨h₁,mem_ball.mpr h⟩))
    have h₃ := hbad _ h₂
    rw [← he] at h₃
    have h₄ : F x = P 0 := by simp [F,l]
    unfold g
    rw [h₄]
    exact h₃
  obtain ⟨M,z,hz,hm⟩ := penalize hS hT hx hg hq.continuous hqn hqx hb hTS
  let H := (fun y => (F y).re) + M • q
  have hm' : IsLocalMax (u - H) z := by
    have heq : u - H = fun y => g y - M * q y := by
      ext y
      simp only [H,g,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sub_add_eq_sub_sub]
    rw [heq]
    exact hm
  have hMq : ContDiff ℝ ∞ (M • q) := contDiff_const.smul hq
  have h := hs z (hsub (hTS hz).1) H (hF'.add hMq) hm' v hv
  unfold H at h
  rw [leviForm_add (hF'.of_le two_le_infty).contDiffAt
      (hMq.of_le two_le_infty).contDiffAt,
    leviForm_smul (hq.of_le two_le_infty).contDiffAt,hql,line_re_levi hF] at h
  simp at h

/-- Normalized unit-circle submean. Entire harmonic polynomials approximate
the boundary values on the line, so comparison implies the average bound. -/
theorem StrictOn.unit_submean {u : E → ℝ} (hu : Continuous u)
    {U : Set E} (hs : StrictOn u U) {x v : E} {R : ℝ}
    (hr : ‖v‖ < R) (hsub : closedBall x R ⊆ U) :
    u x ≤ Real.circleAverage (fun t : ℂ => u (x + t • v)) 0 1 := by
  by_cases hv : v = 0
  · simp [hv,Real.circleAverage_const]
  let f := fun t : ℂ => u (x + t • v)
  have hf : Continuous f := by unfold f; fun_prop
  change u x ≤ Real.circleAverage f 0 1
  by_contra! hn
  let δ := (u x - Real.circleAverage f 0 1) / 3
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨P,hP,happrox⟩ := RealInverse.approximate hf.continuousOn hδ
  obtain ⟨t,ht,ht'⟩ := hs.line_comparison hu hr hsub hv hP
  have h₁ := (abs_lt.mp (happrox t ht)).1
  change u x - (P 0).re ≤ f t - (P t).re at ht'
  have hh : InnerProductSpace.HarmonicOnNhd (fun t => (P t).re) (closedBall (0:ℂ) |(1:ℝ)|) :=
    fun t _ => (hP.analyticAt t).harmonicAt_re
  have h₂ : Real.circleAverage (fun t => (P t).re) 0 1 ≤
      Real.circleAverage (fun t => f t + δ) 0 1 := by
    apply Real.circleAverage_mono ((Complex.continuous_re.comp hP.continuous).continuousOn.circleIntegrable')
      ((hf.add continuous_const).continuousOn.circleIntegrable')
    intro z hz
    rw [abs_one] at hz
    exact (sub_lt_iff_lt_add'.mp (abs_lt.mp (happrox z hz)).2).le
  rw [hh.circleAverage_eq,Real.circleAverage_fun_add (hf.continuousOn.circleIntegrable')
    (continuous_const.continuousOn.circleIntegrable'),Real.circleAverage_const] at h₂
  unfold δ at h₁ h₂
  linarith only [h₁,h₂,ht',hn]

theorem StrictOn.submean {u : E → ℝ} (hu : Continuous u)
    {U : Set E} (hs : StrictOn u U) {x v : E} {R r : ℝ}
    (hr : ‖(r:ℂ) • v‖ < R) (hsub : closedBall x R ⊆ U) :
    u x ≤ Real.circleAverage (fun t : ℂ => u (x + t • v)) 0 r := by
  rw [Real.circleAverage_eq_circleAverage_zero_one]
  simpa only [add_zero,smul_smul,mul_comm] using hs.unit_submean hu hr hsub

end KahlerRigidity.Liu.ParallelComplexStructure.LocalPSH
