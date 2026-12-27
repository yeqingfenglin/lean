import PDEWeak.RoughGreenMatrix
import PDEWeak.RoughContactExtension
import PshLines.SmoothPlurisubharmonic

/-!
# The Green lemma of Section 2 with a rough right hand side

The pointwise deficit uses the upper semicontinuous representative of
the density root. The final assertion uses f itself almost everywhere,
on one full measure set for all the radii.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Filter Metric Set MeasureTheory InteriorCMA InteriorCMA.Density
open scoped Topology ComplexOrder ContDiff MatrixOrder ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian complexHessian_add complexHessian_smul)
noncomputable section
namespace PDEWeak.RoughContact
variable {n : ℕ} {o x p : ComplexModel n} {u f g : ComplexModel n → ℝ}
  {a b c h t r m K κ θ M G D L I α δ A : ℝ}
local notation "X" => ComplexModel n
open PshLines
open PshLines.FirstPass.MongeAmpere (coordinateVector)
open PshLines.FirstPass (complexHessian_dotProduct_mulVec_eq_leviForm)

private theorem sphere_congr {v : X → ℝ} (he : EqOn u v (closedBall x t)) (ht : 0 < t) :
    sphereMean u t x = sphereMean v t x := by
  unfold sphereMean
  congr 1
  funext y
  have hnorm : ‖t • (y:X)‖ = t := by
    rw [norm_smul,Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp y.property,mul_one]
  have ha : x + t • (y:X) ∈ closedBall x t := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,hnorm]
  have hb : x - t • (y:X) ∈ closedBall x t := by
    rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,hnorm]
  rw [he ha,he hb]

theorem green_psh (hd : ContDiffOn ℝ 1 u (ball o 2))
    (ht : 0 < t) (ht' : t ≤ 1/2)
    (hp : ∀ z ∈ ball o 1, (averageHessian u t z).PosSemidef) :
    ContDiffOn ℝ 2 (green u t) (ball o 1) ∧
    PlurisubharmonicOn (fun z => (green u t z : EReal)) (ball o 1) := by
  constructor
  · intro z hz
    obtain ⟨v,hv,he⟩ := local_green_two hd ht (interior_inclusion (ball_subset_closedBall hz) ht')
    exact (hv.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt
  intro z hz
  obtain ⟨v,hv,he⟩ := local_green_two hd ht (interior_inclusion (ball_subset_closedBall hz) ht')
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (he.and (isOpen_ball.eventually_mem hz))
  have hp' : PlurisubharmonicOn (fun x => (v x : EReal)) (ball z r) := by
    apply plurisubharmonicOn_of_levi_nonneg hv isOpen_ball
    intro x hx a
    have he' : green u t =ᶠ[𝓝 x] v := (isOpen_ball.eventually_mem hx).mono (fun _ hy =>
      (hsub hy).1)
    have hpv : (complexHessian v x).PosSemidef := by
      rw [← complexPart_eq, ← he'.fderiv.fderiv_eq, complexPart_eq]
      exact hp x (hsub hx).2
    -- The coordinate convention in PshLines tests the conjugate vector.
    let b : Fin n → ℂ := fun i => star (a i)
    let w : X := ∑ i, ((b i).re • coordinateVector i -
      (b i).im • (Complex.I • coordinateVector i))
    have hw : w = a := by
      ext i
      simp [w,b,coordinateVector,Pi.single_apply,mul_ite,Complex.real_smul]
    have h := hpv.dotProduct_mulVec_nonneg b
    rw [complexHessian_dotProduct_mulVec_eq_leviForm hv.contDiffAt b] at h
    change 0 ≤ (leviForm v x w : ℂ) at h
    rw [hw] at h
    exact (Complex.nonneg_iff.mp h).1
  apply (hp' z (mem_ball_self hr)).congr
  filter_upwards [he] with x hx
  rw [hx]

/-- Combined statement of the Green estimates. The representative g
is specified in the application to a Bedford–Taylor solution below. -/
structure GreenEstimate (o : X) (u f g : X → ℝ) (α m D K κ : ℝ) : Prop where
  regular : ∀ t, 0 < t → t ≤ 1/2 →
    ContDiffOn ℝ 2 (green u t) (ball o 1) ∧
      PlurisubharmonicOn (fun z => (green u t z : EReal)) (ball o 1)
  point : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1,
    let H := averageHessian u t z
    0 ≤ error u (green u) t z ∧ error u (green u) t z ≤ K*t^(2-(1-α)) ∧
    error u (green u) t z ≤ sphereMean u t z - u z ∧
    sphereMean u t z - u z = t^2/(n:ℝ) * H.trace.re ∧
    (κ*t^(((n:ℝ)-1)*(1-α))) • (1 : Herm n) ≤ H ∧ H ≤ (K*t^(-(1-α))) • (1 : Herm n) ∧
    H.PosDef ∧ IsLeast (traceValues H) (H.det.re ^ (n:ℝ)⁻¹) ∧
    H.det.re ^ (n:ℝ)⁻¹ = sInf (traceValues H) ∧
    m ≤ g z ∧ m ≤ green (root f) t z ∧ g z - D*t^2 ≤ green (root f) t z ∧
    g z ^ n - K*t^2 ≤ (green (root f) t z)^n ∧
    (green (root f) t z)^n ≤ H.det.re ∧ κ ≤ H.det.re
  deficit : ∀ᵐ z ∂volume.restrict (closedBall o 1),
    ∀ t, 0 < t → t ≤ 1/2 → f z - K*t^2 ≤ (green (root f) t z)^n

theorem Bounds.green_estimate (P : Bounds n α m G D K κ)
    {v : X → ℝ} (s : Prepared o v g α m G D K)
    (hd : ContDiffOn ℝ 1 u (ball o 2)) (he : EqOn u v (ball o 2))
    (hg : root f =ᵐ[volume.restrict (ball o 2)] g)
    (hf : ∀ᵐ z ∂volume.restrict (ball o 2), g z ^ n = f z) :
    GreenEstimate o u f g α m D (max K (D*n*G^(n-1))) κ := by
  let N := max K (D*n*G^(n-1))
  have hK : K ≤ N := le_max_left _ _
  have hD : D*n*G^(n-1) ≤ N := le_max_right _ _
  have data := P.scales s.laws s.grad s.estimate
  have same {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) {z : X} (hz : z ∈ closedBall o 1) :
      averageHessian u t z = averageHessian v t z := by
    unfold averageHessian
    rw [← complexPart_eq, (green_germ he ht (interior_inclusion hz ht')).fderiv.fderiv_eq,
      complexPart_eq]
  have lower {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) {z : X} (hz : z ∈ closedBall o 1) :
      g z ^ n - N*t^2 ≤ (green (root f) t z)^n := by
    rw [(green_germ_ae hg ht (interior_inclusion hz ht')).eq_of_nhds]
    obtain ⟨_,_,_,_,_,_,_,h,_⟩ := P.green_matrix s ht ht' hz
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hD (sq_nonneg t)) _).trans h
  constructor
  · intro t ht ht'
    apply green_psh hd ht ht'
    intro z hz
    rw [same ht ht' (ball_subset_closedBall hz)]
    exact s.laws.positive t ht ht' z (ball_subset_closedBall hz)
  · intro t ht ht' z hz
    have hi := interior_inclusion hz ht'
    have h := lower ht ht' hz
    have hge := (green_germ_ae hg ht hi).eq_of_nhds
    dsimp only
    rw [same ht ht' hz,error_eq he ht ht' hz,sphere_congr (he.mono hi) ht,
      he (hi (mem_closedBall_self ht.le)),hge]
    rw [hge] at h
    obtain ⟨hn,hq,_,_,_,_,htr⟩ := data.point t ht ht' z hz
    obtain ⟨hp,hlo,hhi,hmin,hinf,_,hdet,_,_,_,hl⟩ := P.green_matrix s ht ht' hz
    obtain ⟨hm,hg'⟩ := s.estimate.lower t ht ht' z hz
    rw [Real.rpow_two] at hg'
    have htrace := s.laws.trace_identity t ht ht' z hz
    exact ⟨hn,hq.trans (mul_le_mul_of_nonneg_right hK (by positivity)),
      htr.trans_eq htrace.symm,htrace,hlo,
      hhi.trans (by
        rw [Matrix.le_iff,← sub_smul]
        exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr
          (mul_le_mul_of_nonneg_right hK (by positivity)))),
      hp,hmin,hinf,s.floor z hz,hm,hg',h,hdet,hl⟩
  · have hin : closedBall o 1 ⊆ ball o 2 := closedBall_subset_ball (by norm_num)
    filter_upwards [ae_mono (Measure.restrict_mono hin le_rfl) hf,
      ae_restrict_mem measurableSet_closedBall] with z hz hz'
    intro t ht ht'
    rw [← hz]
    exact lower ht ht' hz'

/-- The Green lemma for the original open-ball hypotheses of Theorem 1.2. -/
theorem rough_green_lemma (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α)
    (hα1 : α ≤ 1) (V : ℝ) (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) :
    ∃ K κ : ℝ, 1 ≤ K ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ (o : X) (u f : X → ℝ),
      BTSolution (interiorBall o) u f → GradientBound u (ball o 2) α V →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M →
        GreenEstimate o u f (representative o (root f) L) α m (Rough.correction n L) K κ := by
  let _ : NeZero n := ⟨by omega⟩
  let I := volume.real (ball (0:X) 2)*M
  let G := max 1 (rootUpper n (1/2) L I)
  let D := Rough.correction n L
  have P := bounds hn hα hα1 hm (zero_lt_one.trans_le (le_max_left 1 (rootUpper n (1/2) L I)))
    (Rough.correction_nonneg n hL) (le_max_left 1 ((n:ℝ)*V))
  refine ⟨_,_,P.size.trans (le_max_left _ (D*n*G^(n-1))), P.floor_pos,P.floor_le,?_⟩
  intro o u f hs grad hf hflo hl hav
  have hpos := alpha_positive hn hα
  obtain ⟨v,hv,he⟩ := extend hpos grad
  have s := prepare hv hn hpos hm hL (hs.congr_potential he)
    (gradient_congr isOpen_ball he grad) hf hflo hl (mass_of_mean hav)
  obtain ⟨d,heq⟩ := density_root_data hf hs.nonnegative hflo hL hl
  exact P.green_estimate s (grad.one hpos) he d.ae_eq.symm heq

end PDEWeak.RoughContact
