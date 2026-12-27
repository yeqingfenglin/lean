import PDEWeak.RoughCofactor
import InteriorCMA.OriginalData

/-!
# Fixed density constants for the contact argument

All balls used before and after rescaling lie inside the ball of radius
7/4. The mass estimate at radius 1/4 thus gives one upper bound for
every chart. The quadratic loss decreases under rescaling.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Metric Set InteriorCMA InteriorCMA.Density
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughContact

variable {n : ℕ} [NeZero n] {o : ComplexModel n} {g : ComplexModel n → ℝ}
  {m L I : ℝ}
local notation "X" => ComplexModel n

private theorem values (d : Data o g m L) (hm : 0 < m) (hi : (∫ z in ball o 2, g z) ≤ I)
    {x : X} (hx : dist x o < 7/4) :
    0 ≤ representative o g L x ∧ representative o g L x ≤ max 1 (rootUpper n (1/2) L I) := by
  have hd := d.toRootMean hm.le hi (1/2)
  exact ⟨hd.nonnegative _ (mem_ball.mpr (by linarith)),
    (hd.upper (by norm_num) _ (mem_ball.mpr (by linarith))).trans (le_max_right _ _)⟩

private theorem green_bounds (d : Data o g m L) (hm : 0 < m)
    (hi : (∫ z in ball o 2, g z) ≤ I) {x : X} {t : ℝ} (ht : 0 < t)
    (hx : dist x o + t < 7/4) :
    m ≤ green (representative o g L) t x ∧
      representative o g L x - Rough.correction n L * t^2 ≤
        green (representative o g L) t x := by
  have hd := d.toRootMean hm.le hi (1/2)
  have hin {s : ℝ} (hs : s ≤ t) : closedBall x s ⊆ ball o 2 :=
    contained (by linarith)
  have hlow {s : ℝ} (hs : 0 < s) (hst : s ≤ t) :
      m ≤ ballMean (representative o g L) s x :=
    le_ballMean_of_ae hs (hin hst) hd.integrable hd.lower
  have hr : IntervalIntegrable (fun s => s * ballMean (representative o g L) s x)
      volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    apply IntegrableOn.of_bound measure_Ioc_lt_top
      (measurable_id.mul (measurable_ballMean hd.measurable x)).aestronglyMeasurable
      (t * rootUpper n (1/2) L I)
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro s hs
    have hl := hm.le.trans (hlow hs.1 hs.2)
    have hu := ballMean_le_on_ball hs.1 (hin hs.2) hd.integrable (rootUpper n (1/2) L I)
      (fun z hz => hd.upper (by norm_num) z
        (mem_ball.mpr (by linarith [dist_triangle z x o,mem_closedBall.mp hz,hs.2])))
    change ‖s * ballMean (representative o g L) s x‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg hs.1.le hl)]
    exact mul_le_mul hs.2 hu hl ht.le
  refine ⟨green_lower ht hr (fun _ hs => hlow hs.1 hs.2.le), ?_⟩
  have hdim : Module.finrank ℝ X = 2*n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp [ComplexModel]
  apply le_trans _ (green_quadratic_lower ht hr (L := L/(4*((n:ℝ)+1))) ?_)
  · exact le_of_eq (by unfold Rough.correction; field_simp; ring)
  intro s hs
  have h := d.ball_lower hs.1 (show dist x o + s < 2 by linarith [hs.2])
  rw [hdim,Nat.cast_mul,Nat.cast_ofNat,
    show 2*(2*(n:ℝ)+2) = 4*((n:ℝ)+1) by ring] at h
  rwa [div_mul_eq_mul_div]

theorem root_unit (d : Data o g m L) (hm : 0 < m) (hi : (∫ z in ball o 2, g z) ≤ I) :
    RootBound o (representative o g L) m (max 1 (rootUpper n (1/2) L I))
      2 (Rough.correction n L) := by
  refine ⟨fun x hx => values d hm hi (by linarith [mem_closedBall.mp hx]), ?_⟩
  intro t ht ht' x hx
  rw [Real.rpow_two]
  exact green_bounds d hm hi ht (by linarith [mem_closedBall.mp hx])

theorem root_scaled {a : ℝ} {p : X} (d : Data o g m L) (hm : 0 < m)
    (hi : (∫ z in ball o 2, g z) ≤ I) (ha : 0 < a) (ha' : a ≤ 1/2)
    (hp : p ∈ ball o 1) :
    RootBound 0 (pull p a (representative o g L)) m (max 1 (rootUpper n (1/2) L I))
      2 (Rough.correction n L) ∧
      (∀ z ∈ closedBall (0 : X) 1, m ≤ pull p a (representative o g L) z) := by
  have hin (x : X) (hx : x ∈ closedBall 0 1) : dist (p+a • x) o < 3/2 := by
    have hdist : dist (p+a • x) p ≤ a := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le]
      exact mul_le_of_le_one_right ha.le (mem_closedBall_zero_iff.mp hx)
    linarith [dist_triangle (p+a • x) p o,mem_ball.mp hp]
  refine ⟨⟨fun x hx => values d hm hi (x := p+a • x) (by linarith [hin x hx]), ?_⟩,
    fun x hx => d.pointwise (x := p+a • x) (mem_ball.mpr (by linarith [hin x hx]))⟩
  intro t ht ht' x hx
  have hs : a*t ≤ 1/4 := by linarith [mul_le_mul_of_nonneg_left ht' ha.le]
  obtain ⟨h₁,h₂⟩ := green_bounds d hm hi (x := p+a • x) (mul_pos ha ht)
    (by linarith [hin x hx])
  rw [green_pull _ p x ha,Real.rpow_two]
  refine ⟨h₁,le_trans (sub_le_sub_left ?_ _) h₂⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos ha ht).le
    (mul_le_of_le_one_left ht.le (by linarith : a ≤ 1)) 2) (Rough.correction_nonneg n d.nonneg)

end PDEWeak.RoughContact
