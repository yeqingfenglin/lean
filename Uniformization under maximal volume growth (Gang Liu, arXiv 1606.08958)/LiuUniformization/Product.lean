import KahlerRigidity.LiuApplications
import KahlerRigidity.CheegerColding.Holomorphic

/-!
# A lower estimate for the maximum modulus of a product

Maximize the modulus of the first factor times a power of the distance
to the boundary. The interior gradient estimate gives a whole ball
where the first factor is large. Three circles applied to the second
factor on that ball pays exactly the power used in the auxiliary maximum.
No growth condition is placed on the first factor.
-/

noncomputable section
set_option autoImplicit false
open Metric
namespace KahlerRigidity.Liu
open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X] [ProperSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {f g : X → ℂ} {p : X} {d : ℕ}

private theorem interior_peak (hf : Continuous f) {R : ℝ} (hR : 0 < R)
    (hp : 0 < maxModulus p f R) (k : ℕ) (hk : k ≠ 0) :
    ∃ (z : X) (t : ℝ), 0 < t ∧ dist p z + 4*t = 2*R ∧ 0 < ‖f z‖ ∧
      maxModulus p f R * R^k ≤ ‖f z‖ * (4*t)^k ∧
      ∀ y, dist z y ≤ 2*t → ‖f y‖ ≤ 2^k * ‖f z‖ := by
  let w := fun x => ‖f x‖ * (2*R - dist p x)^k
  have hw : Continuous w := hf.norm.mul ((continuous_const.sub
    (continuous_const.dist continuous_id)).pow _)
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall p (2*R)).exists_isMaxOn
    ⟨p,mem_closedBall_self (by positivity)⟩ hw.continuousOn
  have hz' : dist p z ≤ 2*R := by rwa [dist_comm, ← mem_closedBall]
  obtain ⟨x,hx,he⟩ := (maxModulus_spec p hf hR).1
  have hl : maxModulus p f R * R^k ≤ w z := by
    rw [he]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le
      (show R ≤ 2*R - dist p x by linarith) k) (norm_nonneg _)).trans
      (hm (show x ∈ closedBall p (2*R) by rw [mem_closedBall,dist_comm]; linarith))
  have hwz := (mul_pos hp (pow_pos hR k)).trans_le hl
  have hzlt : dist p z < 2*R := hz'.lt_of_ne fun heq => by
    simp [w,heq,zero_pow hk] at hwz
  let t := (2*R - dist p z)/4
  have ht : 0 < t := by unfold t; linarith
  have heq : 2*R - dist p z = 4*t := by unfold t; ring
  have hpos : 0 < ‖f z‖ := by
    exact pos_of_mul_pos_left hwz (pow_nonneg (sub_nonneg.mpr hz') k)
  refine ⟨z,t,ht,by linarith,hpos,by unfold w at hl; rwa [heq] at hl,fun y hy => ?_⟩
  have hpy : 2*t ≤ 2*R - dist p y := by linarith [dist_triangle p z y]
  have hh := hm (show y ∈ closedBall p (2*R) by rw [mem_closedBall,dist_comm]; linarith)
  apply le_of_mul_le_mul_right _ (pow_pos (by positivity : 0 < 2*t) k)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpy k)
    (norm_nonneg _)).trans (hh.trans_eq ?_)
  unfold w
  rw [heq, show 4*t = 2*(2*t) by ring, mul_pow 2 (2*t)]
  ring

/-- Quantitative multiplication, uniform in the first function and in
all second functions of a bounded growth degree. -/
theorem maxModulus_product_lower (h : ∀ z, ThreeCircle z A) (hl : UniformGradient A)
    (p : X) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : X → ℂ, f ∈ A → Continuous f → f ≠ 0 →
      g ∈ growthSpace A p d → Continuous g → g ≠ 0 →
      ∀ R : ℝ, 0 < R → maxModulus p f R * maxModulus p g R ≤
        C * maxModulus p (f*g) (2*R) := by
  obtain ⟨B,hB,hgrad⟩ := hl
  let k := d+1
  let δ := min 1 (1 / (2*B*2^k))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hd : δ ≤ 1 := min_le_left _ _
  have hd' : δ * (2*B*2^k) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨2 * (12/δ)^k,by positivity,fun f g hf hcf hnf hg hcg hng R hR => ?_⟩
  have hpf := maxModulus_pos (h p) hf hcf hnf hR
  obtain ⟨z,t,ht,hzt,hz,hpeak,hnear⟩ := interior_peak hcf hR hpf k (Nat.succ_ne_zero _)
  have hδt : δ*t ≤ t := mul_le_of_le_one_left ht.le hd
  have hdt : 0 < δ*t := by positivity
  obtain ⟨y,hy,hey⟩ := (maxModulus_spec z hcg hdt).1
  have hfy : ‖f z‖ ≤ 2 * ‖f y‖ := by
    have hdist := hgrad z f hf t (2^k * ‖f z‖) ht (by positivity) hnear
      z y (by simpa using ht.le) (hy.trans hδt)
    have hle : dist (f z) (f y) ≤ ‖f z‖ / 2 := by
      refine hdist.trans ((mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mpr hy)
        (by positivity : 0 ≤ B * (2^k * ‖f z‖))).trans ?_)
      linarith only [mul_le_mul_of_nonneg_right hd' hz.le]
    linarith [norm_sub_norm_le (f z) (f y), dist_eq_norm (f z) (f y)]
  have hgy : maxModulus p g R ≤ ‖g y‖ * (3*R/(δ*t))^k := by
    obtain ⟨x,hx,hex⟩ := (maxModulus_spec p hcg hR).1
    have hg' : g ∈ growthSpace A z k := by
      rw [growthSpace_center_eq A z p]
      exact growth_mono (Nat.le_succ _) hg
    have hzx : dist z x ≤ 3*R := by
      have htri := dist_triangle z p x
      rw [dist_comm z p] at htri
      linarith
    have hge : 1 ≤ 3*R/(δ*t) :=
      (one_le_div hdt).mpr (by linarith [dist_nonneg (x := p) (y := z)])
    rw [hex,← hey]
    refine (h z).rescale hg' hdt (maxModulus_pos (h z) hg'.1 hcg hng hdt)
      (maxModulus_spec z hcg hdt).2 hge ?_
    rwa [mul_div_cancel₀ _ hdt.ne']
  have hprod : ‖f y‖ * ‖g y‖ ≤ maxModulus p (f*g) (2*R) := by
    rw [← norm_mul]
    exact (maxModulus_spec p (hcf.mul hcg) (by positivity : 0 < 2*R)).2 y
      (by linarith [dist_triangle p z y])
  have hpf' : maxModulus p f R ≤ ‖f z‖ * (4*t/R)^k := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact hpeak
  calc
    _ ≤ (‖f z‖ * (4*t/R)^k) * (‖g y‖ * (3*R/(δ*t))^k) :=
      mul_le_mul hpf' hgy (maxModulus_pos (h p) hg.1 hcg hng hR).le (by positivity)
    _ = (12/δ)^k * (‖f z‖ * ‖g y‖) := by
      rw [mul_mul_mul_comm, ← mul_pow, show 4*t/R * (3*R/(δ*t)) = 12/δ by field_simp; ring,
        mul_comm]
    _ ≤ (12/δ)^k * (2 * maxModulus p (f*g) (2*R)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_right hfy (norm_nonneg _)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (by norm_num))
    _ = _ := by ring

end KahlerRigidity.Liu

