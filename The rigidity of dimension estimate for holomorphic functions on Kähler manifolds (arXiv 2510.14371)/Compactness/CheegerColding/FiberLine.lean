import CheegerColding.ConeSpine
import CheegerColding.HalfCoordinates

/-!
# Coordinate projections of complete lines in a Euclidean splitting

The line identity forces the Euclidean projection to be linear. The
other projection therefore runs at constant speed. Positive speed
would give a larger flat through the same origin.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] {k : ℕ} {o : Y}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → Y} {γ : ℝ → Y}

theorem SplitsLines.flat_coordinate (h : SplitsLines Y) (hf : Isometry f)
    (e : Y ≃ᵢ WithLp 2 (E × Z)) (z : Z)
    (he : ∀ a, e (f a) = WithLp.toLp 2 (a,z))
    (hγ : Isometry γ) (h₀ : γ 0 = f 0) (t : ℝ) (a : E) :
    inner ℝ a (e (γ t)).fst = t * busemann γ (f a) := by
  have h₁ := h.line_formula hγ (f a) t
  rw [h₀,hf.dist_eq,dist_zero_right,← e.dist_eq,he,prod_dist_sq] at h₁
  have h₂ := prod_dist_sq (e (f 0)) (e (γ t))
  rw [e.dist_eq,← h₀,hγ.dist_eq,Real.dist_eq,zero_sub,abs_neg,sq_abs,h₀,he] at h₂
  change dist a (e (γ t)).fst ^2 + dist z (e (γ t)).snd^2 =
    ‖a‖^2 + t^2 - 2*t*busemann γ (f a) at h₁
  change t^2 = dist (0:E) (e (γ t)).fst ^2 + dist z (e (γ t)).snd^2 at h₂
  rw [dist_zero_left] at h₂
  rw [dist_eq_norm a,norm_sub_sq_real] at h₁
  linarith only [h₁,h₂]

theorem SplitsLines.fiber_speed (h : SplitsLines Y) (hf : Isometry f)
    (e : Y ≃ᵢ WithLp 2 (E × Z)) (z : Z)
    (he : ∀ a, e (f a) = WithLp.toLp 2 (a,z))
    (hγ : Isometry γ) (h₀ : γ 0 = f 0) (s t : ℝ) :
    dist (e (γ s)).snd (e (γ t)).snd = dist s t * dist (e (γ 1)).snd z := by
  let d := (e (γ 1)).fst
  have hlin (t : ℝ) : (e (γ t)).fst = t • d := by
    have hq (a : E) : inner ℝ a (e (γ t)).fst = inner ℝ a (t • d) := by
      unfold d
      rw [real_inner_smul_right,h.flat_coordinate hf e z he hγ h₀ t,
        h.flat_coordinate hf e z he hγ h₀ 1,one_mul]
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [inner_sub_right,hq,sub_self]
  have hs := prod_dist_sq (e (γ s)) (e (γ t))
  rw [e.dist_eq,hγ.dist_eq,hlin,hlin,dist_eq_norm (s • d),← sub_smul,norm_smul,
    Real.norm_eq_abs,← Real.dist_eq] at hs
  have h₁ := prod_dist_sq (e (γ 1)) (e (γ 0))
  rw [e.dist_eq,hγ.dist_eq,h₀,he] at h₁
  change dist (1:ℝ) 0 ^2 = dist d 0 ^2 + dist (e (γ 1)).snd z ^2 at h₁
  rw [dist_zero_right,dist_zero_right,Real.norm_eq_abs,abs_one,one_pow] at h₁
  rw [← sq_eq_sq₀ dist_nonneg (by positivity)]
  linarith only [hs,congrArg (fun x => (dist s t)^2 * x) h₁]

theorem hasFlat_of_fiber (e : Y ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × Z))
    {u : ℝ → Z} (hu : Isometry u) (ho : e o = WithLp.toLp 2 (0,u 0)) :
    HasFlat (k+1) o := by
  let g (x : EuclideanSpace ℝ (Fin (k+1))) := WithLp.toLp 2 ((splitFirst k x).2,u (x 0))
  refine ⟨e.symm ∘ g,e.symm.isometry.comp (Isometry.of_dist_eq fun x y => ?_),?_⟩
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq,first_dist_sq]
    change _ + dist (u (x 0)) (u (y 0)) ^2 = _
    rw [hu.dist_eq,add_comm]
    rfl
  · apply e.injective
    rw [Function.comp_apply,e.apply_symm_apply,ho]
    simp [g]

end CheegerColding
