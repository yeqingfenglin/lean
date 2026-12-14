import KahlerRigidity.CheegerColding.BallMean
import KahlerRigidity.CheegerColding.Difference
import KahlerRigidity.CheegerColding.Moments
import KahlerRigidity.CheegerColding.RankBound

/-!
# The sharp dimension estimate on real Euclidean limits

Ball means for the functions and their pairwise products imply a vanishing
bilinear pairing of gradients. This argument does not require a limit
complex structure, a chosen real direction, or a parity assumption on k.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open MeasureTheory Metric MvPolynomial

variable {k d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)
variable {F G : EuclideanSpace ℝ (Fin k) → ℂ}

theorem BallMeanValue.sub (hf : BallMeanValue F) (hg : BallMeanValue G) :
    BallMeanValue (F-G) := by
  refine (ballMeanValue_iff (hf.1.sub hg.1)).mpr ?_
  intro x r hr
  have h (f : E → ℂ) (hc : Continuous f) : IntegrableOn f (ball x r) volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  simp only [Pi.sub_apply]
  rw [integral_sub (h F hf.1) (h G hg.1), (ballMeanValue_iff hf.1).mp hf x r hr,
    (ballMeanValue_iff hg.1).mp hg x r hr,smul_sub]

theorem BallMeanValue.const_mul (hf : BallMeanValue F) (c : ℂ) :
    BallMeanValue (fun z => c * F z) := by
  refine ⟨continuous_const.mul hf.1,fun x r hr => ?_⟩
  simp only [← mul_sub, integral_const_mul]
  rw [hf.2 x r hr,mul_zero]

theorem BallMeanValue.centered (hf : BallMeanValue F) (hg : BallMeanValue G)
    (hp : BallMeanValue (F*G)) (x : E) :
    BallMeanValue (fun z => (F x - F z) * (G x - G z)) := by
  have hc : BallMeanValue (fun _ : E => F x * G x) :=
    ⟨continuous_const,by simp⟩
  have he : (fun z => (F x - F z) * (G x - G z)) =
      ((fun _ : E => F x * G x) - (fun z => F x * G z)) -
      ((fun z => G x * F z) - F*G) := by
    funext z
    simp only [Pi.sub_apply,Pi.mul_apply]
    ring
  rw [he]
  exact (hc.sub (hg.const_mul _)).sub ((hf.const_mul _).sub hp)

/-- Orthogonality for the complex bilinear form, derived from scalar ball
means by passing two first differences to zero scale under a radial integral. -/
theorem orthogonal_of_ball_means {P Q : MvPolynomial (Fin k) ℂ}
    (hp : ∀ x, realEval x P = F x) (hq : ∀ x, realEval x Q = G x)
    (hf : BallMeanValue F) (hg : BallMeanValue G) (hfg : BallMeanValue (F*G)) :
    ∑ j, pderiv j P * pderiv j Q = 0 := by
  obtain ⟨χ,hχ,hs,hNN,hpos,hrad,_,hball⟩ := exists_ball_kernel k
  obtain ⟨c,hc,hm⟩ := radial_covariance hχ.continuous hs hpos hNN hrad
  apply eq_zero_of_realEval
  intro x
  rw [map_sum]
  simp only [map_mul]
  obtain ⟨H,hH,he,hz⟩ := polynomial_difference P x
  obtain ⟨U,hU,ue,uz⟩ := polynomial_difference Q x
  refine kernel_gradient_pairing hχ.continuous hs hc hm _ _ H U hH hU hz uz ?_
  intro r hr
  have hv := hball _ (hf.centered hg hfg x) x r hr
  have ha (t : E) :
      χ t • ((F x - F (x - r • t)) * (G x - G (x - r • t))) =
      (r : ℂ)^2 * (χ t • (H r t * U r t)) := by
    rw [← hp,← hp,← hq,← hq,he,ue,Complex.real_smul,Complex.real_smul]
    ring
  simp only [sub_self,zero_mul,ha,integral_const_mul] at hv
  exact (mul_eq_zero.mp hv.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hr.ne'))

/-- An estimate for a linearly independent finite family of entire functions.
The mean-value property for the products is essential. -/
theorem ball_mean_family_bound {ι : Type*} [Fintype ι] {f : ι → E → ℂ}
    (hi : LinearIndependent ℂ f)
    (hb : ∀ l, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f l x‖ ≤ M * (2+‖x‖)^d)
    (hm : ∀ l, BallMeanValue (f l)) (hp : ∀ l m, BallMeanValue (f l * f m)) :
    Fintype.card ι ≤ (k/2+d).choose d := by
  choose P hd he using fun l => (hm l).polynomial (hb l)
  have he' (l : ι) (x : E) : realEval x (P l) = f l x := he l x
  have hind : LinearIndependent ℂ P := by
    apply linearIndependent_iff'.mpr
    intro s a hs l hl
    apply linearIndependent_iff'.mp hi s a _ l hl
    funext x
    have hv := congrArg (realEval x) hs
    simpa only [map_sum,map_smul,he',map_zero,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using hv
  simpa only [Fintype.card_fin] using isotropic_family_bound hind hd
    (fun l m => orthogonal_of_ball_means (he' l) (he' m) (hm l) (hm m) (hp l m))

end KahlerRigidity.CheegerColding
