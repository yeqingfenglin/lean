import LiuUniformization.Doubling

/-!
# Additivity of growth degrees and cancellation in Liu's Lemma 6.1

A scale-independent comparison between the maximum of a product and
the product of the two maxima determines the growth degree exactly.
If the latter degrees added to a strictly larger number, a bounded
positive quotient would increase by a fixed factor at every dyadic step.
-/

noncomputable section
set_option autoImplicit false

open Real Filter Set
open scoped Topology

namespace KahlerRigidity.Liu

variable {X : Type*} [MetricSpace X] [ProperSpace X] {p : X}
  {A : Subalgebra ℂ (X → ℂ)} {f g : X → ℂ} {d e C : ℝ}

omit [ProperSpace X] in
/-- Admissible real exponents pass to larger orders. -/
theorem exponent_mono (h : d ∈ exponents p f) (hde : d ≤ e) :
    e ∈ exponents p f := by
  obtain ⟨hd,M,hM,hm⟩ := h
  refine ⟨hd.trans hde,M,hM,fun x => (hm x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right dist_nonneg) hde) hM

omit [ProperSpace X] in
/-- The sum of admissible exponents is an admissible exponent of the product. -/
theorem exponent_mul (h : d ∈ exponents p f) (h' : e ∈ exponents p g) :
    d+e ∈ exponents p (f*g) := by
  obtain ⟨hd,M,hM,hm⟩ := h
  obtain ⟨he,N,hN,hn⟩ := h'
  refine ⟨add_nonneg hd he,M*N,mul_nonneg hM hN,fun x => ?_⟩
  rw [Pi.mul_apply,norm_mul,Real.rpow_add (by positivity : 0 < 1 + dist p x),mul_mul_mul_comm]
  exact mul_le_mul (hm x) (hn x) (norm_nonneg _) (by positivity)

/-- The infimum is itself an admissible growth exponent. -/
theorem degree_mem_exponents (ht : ThreeCircle p A) (hf : f ∈ A)
    (hc : Continuous f) (hn : f ≠ 0) (hg : (exponents p f).Nonempty) :
    sInf (exponents p f) ∈ exponents p f := by
  refine ⟨le_csInf hg fun t h => h.1,maxModulus p f 1,
    (maxModulus_pos ht hf hc hn one_pos).le,fun x => ?_⟩
  have hx : 1 ≤ 1 + dist p x := le_add_of_nonneg_right dist_nonneg
  have hpos := one_pos.trans_le hx
  have h := ratio_antitone_degree ht hf hc hn hg (one_pos : (0:ℝ) < 1) hpos hx
  dsimp only at h
  rw [one_rpow,div_one,div_le_iff₀ (Real.rpow_pos_of_pos hpos _)] at h
  exact ((maxModulus_spec p hc hpos).2 x (le_add_of_nonneg_left one_pos.le)).trans h

private theorem bounded_doubling {u : ℝ → ℝ} {b : ℝ}
    (hp : ∀ r : ℝ, 0 < r → 0 < u r)
    (hu : ∀ r : ℝ, 0 < r → u r ≤ C)
    (ht : Tendsto (fun r => u (2*r) / u r) atTop (𝓝 b)) : b ≤ 1 := by
  by_contra! h
  obtain ⟨a,ha,hab⟩ := exists_between h
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds hab))
  let r := max 1 R
  have hr : 0 < r := one_pos.trans_le (le_max_left _ _)
  have hlarge (k : ℕ) : r ≤ 2^k*r :=
    le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
  have hstep (k : ℕ) : a^k * u r ≤ u (2^k*r) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hR _ ((le_max_right _ _).trans (hlarge k))
      have hl := (lt_div_iff₀ (hp _ (hr.trans_le (hlarge k)))).mp hs
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (one_pos.trans ha).le).trans hl.le
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C / u r) ha
  exact ((div_lt_iff₀ (hp _ hr)).mp hk).not_ge
    ((hstep k).trans (hu _ (hr.trans_le (hlarge k))))

/-- A reverse comparison at twice the radius forces exact additivity. -/
theorem degree_mul_of_maxModulus (ht : ThreeCircle p A)
    (hf : f ∈ A) (hc : Continuous f) (hn : f ≠ 0) (hg : (exponents p f).Nonempty)
    (hf' : g ∈ A) (hc' : Continuous g) (hn' : g ≠ 0) (hg' : (exponents p g).Nonempty)
    (hC : 0 < C) (hcomp : ∀ r : ℝ, 0 < r →
      maxModulus p f r * maxModulus p g r ≤ C * maxModulus p (f*g) (2*r)) :
    sInf (exponents p (f*g)) = sInf (exponents p f) + sInf (exponents p g) := by
  have hprod := exponent_mul (degree_mem_exponents ht hf hc hn hg)
    (degree_mem_exponents ht hf' hc' hn' hg')
  refine le_antisymm (csInf_le ⟨0,fun t h => h.1⟩ hprod) ?_
  have hfg : Continuous (f*g) := hc.mul hc'
  have hnum (r : ℝ) (hr : 0 < r) : 0 < maxModulus p f r * maxModulus p g r :=
    mul_pos (maxModulus_pos ht hf hc hn hr) (maxModulus_pos ht hf' hc' hn' hr)
  have hden (r : ℝ) (hr : 0 < r) : 0 < maxModulus p (f*g) (2*r) :=
    pos_of_mul_pos_right ((hnum r hr).trans_le (hcomp r hr)) hC.le
  have hne : f*g ≠ 0 := by
    obtain ⟨x,_,he⟩ := (maxModulus_spec p hfg (mul_pos zero_lt_two one_pos)).1
    intro h
    have hp := hden 1 one_pos
    rw [he,h,Pi.zero_apply,norm_zero] at hp
    exact hp.false
  let u := fun r : ℝ => maxModulus p f r * maxModulus p g r / maxModulus p (f*g) (2*r)
  have hu : Tendsto (fun r => u (2*r) / u r) atTop
      (𝓝 (((2:ℝ) ^ sInf (exponents p f) * 2 ^ sInf (exponents p g)) /
        2 ^ sInf (exponents p (f*g)))) := by
    have h₁ := growth_ratio_tendsto ht hf hc hn hg one_lt_two
    have h₂ := growth_ratio_tendsto ht hf' hc' hn' hg' one_lt_two
    have h₃ := (growth_ratio_tendsto ht (A.mul_mem hf hf') hfg hne ⟨_,hprod⟩ one_lt_two).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    apply ((h₁.mul h₂).div h₃ (Real.rpow_pos_of_pos zero_lt_two _).ne').congr'
    exact Eventually.of_forall fun r => by
      simp only [Function.comp_def,id_eq,u,Pi.div_apply]
      rw [div_mul_div_comm,div_div_div_comm]
  have hle := bounded_doubling (u := u) (C := C) (fun r hr => div_pos (hnum r hr) (hden r hr))
    (fun r hr => (div_le_iff₀ (hden r hr)).mpr (hcomp r hr)) hu
  rw [div_le_one (Real.rpow_pos_of_pos zero_lt_two _),← Real.rpow_add zero_lt_two] at hle
  exact le_of_not_gt fun h => hle.not_gt (Real.rpow_lt_rpow_of_exponent_lt one_lt_two h)

/-- Cancel a factor at its exact growth degree, retaining the endpoint. -/
theorem exponent_of_mul_of_maxModulus (ht : ThreeCircle p A)
    (hf : f ∈ A) (hc : Continuous f) (hn : f ≠ 0) (hg : (exponents p f).Nonempty)
    (hf' : g ∈ A) (hc' : Continuous g) (hn' : g ≠ 0) (hg' : (exponents p g).Nonempty)
    (hC : 0 < C) (hcomp : ∀ r : ℝ, 0 < r →
      maxModulus p f r * maxModulus p g r ≤ C * maxModulus p (f*g) (2*r))
    (hprod : d + sInf (exponents p g) ∈ exponents p (f*g)) :
    d ∈ exponents p f := by
  have hle := csInf_le (show BddBelow (exponents p (f*g)) from ⟨0,fun t h => h.1⟩) hprod
  rw [degree_mul_of_maxModulus ht hf hc hn hg hf' hc' hn' hg' hC hcomp] at hle
  exact exponent_mono (degree_mem_exponents ht hf hc hn hg) (le_of_add_le_add_right hle)

/-- A holomorphic quotient inherits any real growth bound for the numerator
from the comparison alone. The denominator only has to be nonzero. -/
theorem exponent_of_product_bound (ht : ThreeCircle p A)
    (hc : Continuous f) (hf' : g ∈ A) (hc' : Continuous g) (hn' : g ≠ 0)
    (hC : 0 < C) (hcomp : ∀ r : ℝ, 0 < r →
      maxModulus p f r * maxModulus p g r ≤ C * maxModulus p (f*g) (2*r))
    (hprod : e ∈ exponents p (f*g)) :
    e ∈ exponents p f := by
  obtain ⟨he,M,hM,h⟩ := hprod
  have hpos := maxModulus_pos ht hf' hc' hn' one_pos
  obtain ⟨z,hz,heq⟩ := (maxModulus_spec p hc' one_pos).1
  refine ⟨he,(C * M * (3:ℝ)^e) / maxModulus p g 1,by positivity,fun y => ?_⟩
  let r := 1 + dist p y
  have hr : 1 ≤ r := le_add_of_nonneg_right dist_nonneg
  have hr' := one_pos.trans_le hr
  have hfg : Continuous (f*g) := hc.mul hc'
  obtain ⟨x,hx,hmax⟩ := (maxModulus_spec p hfg (mul_pos zero_lt_two hr')).1
  have hg : maxModulus p g 1 ≤ maxModulus p g r :=
    heq.trans_le ((maxModulus_spec p hc' hr').2 z (hz.trans hr))
  have hf : ‖f y‖ ≤ maxModulus p f r :=
    (maxModulus_spec p hc hr').2 y (le_add_of_nonneg_left one_pos.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ hpos]
  refine (mul_le_mul hf hg hpos.le ((norm_nonneg _).trans hf)).trans ((hcomp r hr').trans ?_)
  rw [hmax]
  have hx' : 1 + dist p x ≤ 3*r := by linarith only [hx,hr]
  have hu := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + dist p x) hx' he
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hr'.le] at hu
  refine (mul_le_mul_of_nonneg_left
    ((h x).trans (mul_le_mul_of_nonneg_left hu hM)) hC.le).trans_eq ?_
  simp only [r,mul_assoc]

/-- The sharp quotient estimate needs no preliminary growth assumption
on the holomorphic quotient. The zero quotient is handled separately. -/
theorem cancel_growth_exponent (ht : ThreeCircle p A)
    (hf : f ∈ A) (hc : Continuous f)
    (hf' : g ∈ A) (hc' : Continuous g) (hn' : g ≠ 0) (hg' : (exponents p g).Nonempty)
    (hC : 0 < C) (hcomp : ∀ r : ℝ, 0 < r →
      maxModulus p f r * maxModulus p g r ≤ C * maxModulus p (f*g) (2*r))
    (hd : 0 ≤ d) (hprod : d + sInf (exponents p g) ∈ exponents p (f*g)) :
    d ∈ exponents p f := by
  by_cases hn : f = 0
  · exact ⟨hd,0,le_rfl,fun x => by simp [hn]⟩
  have hg := exponent_of_product_bound ht hc hf' hc' hn' hC hcomp hprod
  exact exponent_of_mul_of_maxModulus ht hf hc hn ⟨_,hg⟩ hf' hc' hn' hg' hC hcomp hprod

end KahlerRigidity.Liu

