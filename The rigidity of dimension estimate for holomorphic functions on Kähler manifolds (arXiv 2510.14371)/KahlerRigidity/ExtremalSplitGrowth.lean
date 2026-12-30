import KahlerRigidity.ExtremalSplitBasic

/-!
# Sharp zeroth-order and auxiliary first-order heat bounds

The sharp power control for an extremal gives the same heat exponent
at all positive times. A concentric Cheng–Yau estimate also gives
uniform control of the error weight on each finite time slab.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit

open PoincareMT PoincareMT.LeviCivitaData MeasureTheory
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 m)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 m)


section Gradient

variable {j : ℕ} {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin (j+1))) Y] [IsManifold (𝓡 (j+1)) ∞ Y]
  {g' : RiemannianMetric (j+1) Y} {D' : LeviCivitaData g'}

theorem energy_bound (hj : 0 < j) (hc : MetricComplete g')
    (hd : ∀ x y, dist x y = (g'.edist x y).toReal)
    (hRic : ∀ x w, 0 ≤ D'.ricci x w w) {u : Y → ℝ} {p : Y} {d : ℕ} {C : ℝ}
    (hu : ContMDiff (𝓡 (j+1)) R ∞ u) (hΔ : ∀ x, D'.laplacian u x = 0)
    (hC : 0 < C) (hb : ∀ x, |u x| ≤ C * dist p x ^ d) :
    ∃ M : ℝ, 0 < M ∧ ∀ x,
      energy D' u x ≤ M * (1 + dist p x ^ (2*d)) := by
  have hpos := ChengYau.C_pos j
  refine ⟨(ChengYau.C j * C * 2^d)^2,by positivity,?_⟩
  intro x
  let r := max 1 (dist p x)
  have hr : 1 ≤ r := le_max_left _ _
  have hr' := zero_lt_one.trans_le hr
  have hj' := le_max_right (1:ℝ) (dist p x)
  have h₁ := ChengYau.gradient_le_of_abs_le D' hj hc hRic (p:=p) (x:=x) hr'
    (show 0 < C * (2*r)^d by positivity) hu.contMDiffOn (fun z _ => hΔ z)
    (fun z hz => (hb z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (by rw [hd]; exact hz.le) _) hC.le)) (by rwa [← hd])
  have h₂ : g'.tangentNorm x (D'.gradient u x) ≤ ChengYau.C j*C*2^d*r^d := by
    apply h₁.trans
    rw [mul_pow]
    exact (div_le_self (by positivity) hr).trans_eq (by ring)
  have h₃ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂ 2
  rw [Real.sq_sqrt (inner_nonneg _ _ _),mul_pow,← pow_mul,mul_comm d 2] at h₃
  apply h₃.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold r
  rcases le_total (dist p x) 1 with h|h
  · rw [max_eq_left h,one_pow]
    exact le_add_of_nonneg_right (by positivity)
  rw [max_eq_right h]
  exact le_add_of_nonneg_left zero_le_one

end Gradient

variable [MeasurableSpace X] [BorelSpace X]
  {H : ℝ × X → ℝ} {p : X} {u : X → ℝ} {d : ℕ} {C M : ℝ}

/-- Uniform bounds for all cutoff choices, including time-independent
cutoffs that expand as the time slab expands. -/
theorem HeatDensity.cutoff_bounds (h : HeatDensity D p H)
    (hu : ContMDiff IR R ∞ u) (hC : 0 < C) (hb : ∀ x, |u x| ≤ C*dist p x ^ d)
    (hM : 0 < M) (he : ∀ x, energy D u x ≤ M*(1+dist p x ^ (2*d))) :
    ∃ B : ℝ, 0 < B ∧ ∀ t, 0 < t → ∀ χ : X → ℝ, Continuous χ → (∀ x, χ x ∈ Icc 0 1) →
      |∫ x, χ x * (u x)^2 * H (t,x) ∂g.volumeMeasure| ≤ B*t^d ∧
      |∫ x, χ x * ((u x)^2 + energy D u x) * H (t,x) ∂g.volumeMeasure| ≤
        B*(1 + t^d) := by
  obtain ⟨B₀,hB₀,h₀⟩ := h.moment_even 0
  obtain ⟨B,hB,h'⟩ := h.moment_even d
  refine ⟨M*B₀ + (C ^ 2+M)*B,by positivity,?_⟩
  intro t ht χ hχ hχ'
  obtain ⟨hi,hb'⟩ := h' t ht
  have hi' : Integrable (fun x => H (t,x)) g.volumeMeasure ∧
      (∫ x, H (t,x) ∂g.volumeMeasure) ≤ B₀ := by simpa using h₀ t ht
  have hsq (x : X) : u x ^ 2 ≤ C ^ 2 * dist p x^(2*d) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
    rwa [sq_abs,mul_pow,← pow_mul,mul_comm d] at hh
  have hH := (h.slice ht).continuous
  have hu' := hu.continuous
  have he' := (energy_smooth D hu).continuous
  constructor
  · let f := fun x => χ x * u x^2 * H (t,x)
    have hf : Continuous f := (hχ.mul (hu'.pow _)).mul hH
    have hbound (x : X) : ‖f x‖ ≤ C ^ 2 * (dist p x^(2*d) * H (t,x)) := by
      rw [← mul_assoc,Real.norm_of_nonneg (by
        unfold f
        exact mul_nonneg (mul_nonneg (hχ' x).1 (sq_nonneg _)) (h.positive t ht x).le)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (sq_nonneg _) (hχ' x).2).trans (hsq x)) (h.positive t ht x).le
    have hj := hi.const_mul (C ^ 2)
    have hfi := hj.mono' hf.aestronglyMeasurable (Eventually.of_forall hbound)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono hfi.norm hj hbound).trans ?_)
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hb' (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    gcongr
    nlinarith
  let f := fun x => χ x * (u x^2 + energy D u x) * H (t,x)
  have hf : Continuous f := (hχ.mul ((hu'.pow _).add he')).mul hH
  have hbound (x : X) : ‖f x‖ ≤ M*H (t,x) + (C ^ 2+M)*(dist p x^(2*d)*H (t,x)) := by
    have hn := energy_nonneg D u x
    rw [Real.norm_of_nonneg (by
      unfold f
      exact mul_nonneg (mul_nonneg (hχ' x).1 (by positivity)) (h.positive t ht x).le),
      ← mul_assoc (C ^ 2+M),← add_mul]
    apply mul_le_mul_of_nonneg_right _ (h.positive t ht x).le
    apply (mul_le_of_le_one_left (by positivity) (hχ' x).2).trans
    linarith [hsq x,he x]
  have hj := (hi'.1.const_mul M).add (hi.const_mul (C ^ 2+M))
  have hfi := hj.mono' hf.aestronglyMeasurable (Eventually.of_forall hbound)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hfi.norm hj hbound).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add (hi'.1.const_mul M) (hi.const_mul (C ^ 2+M)),integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hi'.2 hM.le)
    (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ C ^ 2+M))).trans ?_
  nlinarith [show 0 ≤ M*B₀*t^d by positivity,show 0 ≤ (C ^ 2+M)*B by positivity]

end KahlerRigidity.ExtremalSplit
