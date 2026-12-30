import KahlerRigidity.LocalPSHBounds
import KahlerRigidity.LiuLog

/-!
# Regularized logarithmic poles

The Hessian identity for the logarithm gives two estimates. In a
holomorphic chart the squared norm of the coordinate vector gives a
nonnegative trace by Cauchy–Schwarz. Away from the pole any fixed lower
trace bound for the logarithm survives positive regularization.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Filter PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "J₀" => 𝓘(ℝ, Fin n → ℂ)
local notation "J₁" => 𝓘(ℂ, Fin n → ℂ)
local notation "TX" => TangentSpace (𝓡 m)

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

open ParallelTranslation LocalPSH PshLines


theorem pole_shift_trace {Q : X → ℝ} {U : Set X} {x : X} (hU : IsOpen U)
    (hx : x ∈ U) (hQ : ContMDiffOn Iᵣ R ∞ Q U)
    {ε : ℝ} (hp : 0 < ε + Q x) (v : TX x) :
    (ε + Q x)^2 * K.planeTrace (fun y => Real.log (ε + Q y)) x v =
    (ε + Q x) * K.planeTrace Q x v - (mvfderiv Iᵣ Q x v)^2 -
      (mvfderiv Iᵣ Q x (K.J x v))^2 := by
  let F := fun y => ε + Q y
  have hs := hQ.contMDiffAt (hU.mem_nhds hx)
  have hh : ContMDiffOn Iᵣ R ∞ F U := contMDiffOn_const.add hQ
  have ht := hessian_log D hU hx hh hp
  have hd (w : TX x) : mvfderiv Iᵣ F x w = mvfderiv Iᵣ Q x w := by
    unfold F
    rw [mvfderiv_fun_add mdifferentiableAt_const (hs.mdifferentiableAt (by simp)),
      add_apply,mvfderiv_const,zero_apply,zero_add]
  change (F x)^2 * K.planeTrace (Real.log ∘ F) x v = _
  rw [planeTrace,mul_add,ht,ht,hd,hd]
  unfold F planeTrace
  rw [D.hessian_const_add_at hs,D.hessian_const_add_at hs]
  ring

theorem pole_shift_lower {Q : X → ℝ} (hQ : ContMDiff Iᵣ R ∞ Q)
    {x : X} (hx : 0 < Q x) {ε : ℝ} (hε : 0 < ε) (v : TX x)
    {A : ℝ} (hA : 0 ≤ A) (h : -A ≤ K.planeTrace (Real.log ∘ Q) x v) :
    -A ≤ K.planeTrace (fun y => Real.log (ε + Q y)) x v := by
  have h₀ := K.pole_shift_trace isOpen_univ (mem_univ x) hQ.contMDiffOn
    (ε:=0) (by simpa using hx) v
  simp only [zero_add,← Function.comp_def] at h₀
  have h₁ := K.pole_shift_trace isOpen_univ (mem_univ x) hQ.contMDiffOn (add_pos hε hx) v
  have h₂ : Q x * K.planeTrace (Real.log ∘ Q) x v ≤ K.planeTrace Q x v := by
    apply le_of_mul_le_mul_left _ hx
    rw [← mul_assoc,← pow_two,h₀]
    exact (sub_le_self _ (sq_nonneg _)).trans (sub_le_self _ (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (add_pos hε hx))
  linarith! only [h₁,h₀,mul_le_mul_of_nonneg_left h₂ hε.le,
    mul_le_mul_of_nonneg_left h (show 0 ≤ (ε + Q x)*Q x by positivity),
    show 0 ≤ A * ε * (ε + Q x) by positivity]

variable {c : OpenPartialHomeomorph X (Fin n → ℂ)}

private theorem translated_levi (a z v : E) :
    leviForm (fun y => quadratic (y-a)) z v = quadratic v := by
  have he (w : E) : realHessian (fun y => quadratic (y-a)) z w w =
      realHessian quadratic (z-a) w w := by
    simpa only [ContinuousLinearMap.id_apply,sub_eq_neg_add] using
      realHessian_comp_affine (quadratic_smooth.of_le two_le_infty)
        (ContinuousLinearMap.id ℝ E) (-a) z w w
  rw [← quadratic_levi (z-a) v,leviForm,he,he,← leviForm]

theorem pole_chart_trace (ha : K.AtlasCompatible n)
    (hc : c ∈ atlas E X) {x : X} (hx : x ∈ c.source) (a : E)
    {ε : ℝ} (hε : 0 < ε) (v : TX x) :
    0 ≤ K.planeTrace (fun y => Real.log (ε + quadratic (c y - a))) x v := by
  let e := euclidean n
  let A := e.toContinuousLinearMap.restrictScalars ℝ
  let q := fun z => quadratic (z-a)
  let Q := q ∘ c
  have hq : ContDiff ℝ ∞ q := quadratic_smooth.comp (contDiff_id.sub contDiff_const)
  have hQ : ContMDiffOn Iᵣ R ∞ Q c.source := fun z hz =>
    (hq.contMDiff.contMDiffAt.comp z (K.localChart_differential ha hc hz).1).contMDiffWithinAt
  have hp : 0 < ε + Q x := add_pos_of_pos_of_nonneg hε (quadratic_nonneg _)
  have hh := K.pole_shift_trace c.open_source hx hQ hp v
  have ht : K.planeTrace Q x v = 4 * quadratic (mvfderiv Iᵣ c x v) := by
    rw [K.planeTrace_coordinates ha hc hx hq,translated_levi]
  let z := e (c x - a)
  let w := e (mvfderiv Iᵣ c x v)
  have hd (b : TX x) : mvfderiv Iᵣ Q x b =
      2 * inner ℝ z (e (mvfderiv Iᵣ c x b)) := by
    have hq' : HasFDerivAt (fun y => A (y-a)) A (c x) := by
      have h := A.hasFDerivAt.comp (c x) ((hasFDerivAt_id (c x)).sub_const a)
      rw [ContinuousLinearMap.comp_id] at h
      exact h
    have hs := (K.localChart_differential ha hc hx).1
    unfold Q mvfderiv
    rw [mfderiv_comp x (hq.differentiable (by simp) _).mdifferentiableAt
      (hs.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,ContinuousLinearMap.comp_apply]
    have he : fderiv ℝ q (c x) = 2 • (innerSL ℝ z).comp A := hq'.norm_sq.fderiv
    rw [he]
    simp only [two_smul,two_mul]
    rfl
  rw [ht,hd,hd,(K.localChart_differential ha hc hx).2 v,map_smul] at hh
  have hbound : (inner ℝ z w)^2 + (inner ℝ z (Complex.I • w))^2 ≤ ‖z‖^2 * ‖w‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm z w (𝕜:=ℂ)) 2
    rw [mul_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h
    have hr (u : EuclideanSpace ℂ (Fin n)) : inner ℝ z u = (inner ℂ z u).re := by
      rw [PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
      rfl
    rw [hr,hr,inner_smul_right,Complex.I_mul_re,neg_sq,pow_two,pow_two (inner ℂ z w).im]
    exact h
  change 0 ≤ K.planeTrace (fun y => Real.log (ε + Q y)) x v
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hp)
  rw [hh]
  change 0 ≤ (ε + ‖z‖^2) * (4 * ‖w‖^2) - (2 * inner ℝ z w)^2 -
    (2 * inner ℝ z (Complex.I • w))^2
  linarith only [hbound,mul_nonneg hε.le (sq_nonneg ‖w‖)]

end KahlerRigidity.Liu.ParallelComplexStructure
