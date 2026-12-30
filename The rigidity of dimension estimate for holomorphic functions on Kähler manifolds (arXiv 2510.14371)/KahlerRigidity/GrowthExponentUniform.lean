import KahlerRigidity.GrowthExponentBasic

/-!
# Uniform growth ratios on a single degree

If the lower bound at an outer annulus fails arbitrarily far out,
normalize these failures on the unit ball. The three-circle inequality
propagates the lower exponent inwards. Compactness and closedness of
the finite-dimensional summand then give a contradiction.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter Real
open scoped Topology

namespace KahlerRigidity.Liu.GrowthApproximation
open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}

variable [ProperSpace X] {V : Submodule ℂ (X → ℂ)} {R t : ℝ}

theorem modulus_zero (p : X) (hR : 0 < R) :
    maxModulus p (0 : X → ℂ) R = 0 := by
  obtain ⟨x,_,hx⟩ := (maxModulus_spec p (f := (0:X → ℂ)) continuous_const hR).1
  simpa using hx

theorem modulus_mono (p : X) (hc : Continuous f) (ht : 0 < t) (htR : t ≤ R) :
    maxModulus p f t ≤ maxModulus p f R := by
  obtain ⟨x,hx,he⟩ := (maxModulus_spec p hc ht).1
  exact he.trans_le ((maxModulus_spec p hc (ht.trans_le htR)).2 x (hx.trans htR))

theorem realGrowth_ratio (ht : ThreeCircle p A) (hc : ∀ g ∈ A, Continuous g)
    (ha : 0 ≤ α) (hf : f ∈ realGrowth A p α) (hR : 0 < R) (ht' : 1 ≤ t) :
    maxModulus p f (t*R) ≤ t^α * maxModulus p f R := by
  have ht₀ := zero_lt_one.trans_le ht'
  have htR := mul_pos ht₀ hR
  by_cases hn : f = 0
  · rw [hn,modulus_zero p htR,modulus_zero p hR,mul_zero]
  obtain ⟨hf,he⟩ := (mem_realGrowth ha).mp hf
  have h := ratio_antitone ht hf (hc _ hf) hn he (mem_Ioi.mpr hR) (mem_Ioi.mpr htR)
    (le_mul_of_one_le_left hR.le ht')
  dsimp only at h
  rw [div_le_iff₀ (rpow_pos_of_pos htR _),Real.mul_rpow ht₀.le hR.le] at h
  apply h.trans_eq
  field_simp

theorem uniform_lower_ratio (hg : UniformGradient A) (ht : ThreeCircle p A)
    (hc : ∀ g ∈ A, Continuous g) [FiniteDimensional ℂ V]
    (hV : V ≤ growthSpace A p d)
    (hdeg : ∀ f ∈ V, f ≠ 0 → sInf (exponents p f) = α)
    (had : α ≤ (d:ℝ)) (hb : 0 ≤ β) (hba : β < α) (ht' : 1 < t) :
    ∀ᶠ R : ℝ in atTop, ∀ f ∈ V, t^β * maxModulus p f R ≤ maxModulus p f (R*t) := by
  rw [eventually_atTop]
  by_contra! h
  choose R hR F hF hm using fun i : ℕ => h ((i:ℝ)+1)
  have hr (i) : 1 ≤ R i := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (hR i)
  have hr₀ (i) := zero_lt_one.trans_le (hr i)
  have ht₀ := zero_lt_one.trans ht'
  have hA (i) : F i ∈ A := (hV (hF i)).1
  have hn (i) : F i ≠ 0 := by
    intro hi
    have hh := hm i
    rw [hi,modulus_zero p (mul_pos (hr₀ i) ht₀),modulus_zero p (hr₀ i),mul_zero] at hh
    exact (lt_irrefl _ hh)
  let z := fun i => ((maxModulus p (F i) 1 : ℝ) : ℂ)⁻¹
  let G := fun i => z i • F i
  have hGV (i) : G i ∈ V := V.smul_mem _ (hF i)
  have hG (i) : G i ∈ A := (hV (hGV i)).1
  have h₁ (i) : maxModulus p (G i) 1 = 1 := by
    have hu := maxModulus_pos ht (hA i) (hc _ (hA i)) (hn i) zero_lt_one
    rw [show G i = z i • F i by rfl,modulus_smul p (hc _ (hA i)) zero_lt_one]
    simp [z,abs_of_pos hu,hu.ne']
  have hg' (i) : G i ≠ 0 := by
    intro hz
    have hh := h₁ i
    rw [hz,modulus_zero p zero_lt_one] at hh
    exact zero_ne_one hh
  have hbound (s : ℝ) (hs : 1 ≤ s) : ∀ᶠ i in atTop,
      ∀ x, dist p x ≤ s → ‖G i x‖ ≤ s^β := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s)]
      with i hi
    intro x hx
    have hs' : s ≤ R i * t := (hi.trans ((le_add_of_nonneg_right zero_le_one).trans
      (hR i))).trans (le_mul_of_one_le_right (hr₀ i).le ht'.le)
    apply ((maxModulus_spec p (hc _ (hG i)) (zero_lt_one.trans_le hs)).2 x hx).trans
    apply inward_ratio ht (hG i) (hc _ (hG i)) (hg' i) (h₁ i) (hr i) ht' _ hs hs'
    unfold G
    rw [modulus_smul p (hc _ (hA i)) (mul_pos (hr₀ i) ht₀),
      modulus_smul p (hc _ (hA i)) (hr₀ i),mul_left_comm _ ‖z i‖]
    exact mul_le_mul_of_nonneg_left (hm i).le (norm_nonneg _)
  have hbound' (s : ℝ) (hs : 1 ≤ s) : ∀ᶠ i in atTop,
      ∀ x, dist p x ≤ s → ‖G i x‖ ≤ s^((d:ℝ)+(0:ℝ)) :=
    (hbound s hs).mono fun i hi x hx => (hi x hx).trans
      (rpow_le_rpow_of_exponent_le hs (by rw [add_zero]; exact hba.le.trans had))
  obtain ⟨σ,g,hσ,hne,_,hlim⟩ := compact_normalized hg hc hG h₁
    (tendsto_const_nhds (x := (0:ℝ))) hbound'
  have htG : Tendsto (G ∘ σ) atTop (𝓝 g) :=
    tendsto_pi_nhds.mpr fun x => hlim.tendsto_at (mem_univ x)
  have hmV : g ∈ V := V.closed_of_finiteDimensional.mem_of_tendsto htG
    (Eventually.of_forall fun i => hGV (σ i))
  apply hba.not_ge
  rw [← hdeg g hmV hne]
  apply degree_le
  refine ⟨hb,1,zero_le_one,fun y => ?_⟩
  rw [one_mul]
  exact le_of_tendsto (hlim.tendsto_at (mem_univ y)).norm
    ((hσ.tendsto_atTop.eventually (hbound _ (le_add_of_nonneg_right dist_nonneg))).mono
      fun i hi => hi y (le_add_of_nonneg_left zero_le_one))

/-- Uniformity on the entire summand. The multiplicative loss can be
chosen arbitrarily close to one, once the dilation has been fixed. -/
theorem uniform_growth_ratio (hg : UniformGradient A) (ht : ThreeCircle p A)
    (hc : ∀ g ∈ A, Continuous g) [FiniteDimensional ℂ (growthSpace A p d)]
    (hV : V ≤ realGrowth A p α)
    (hdeg : ∀ f ∈ V, f ≠ 0 → sInf (exponents p f) = α)
    (ha : 0 ≤ α) (had : α ≤ (d:ℝ)) (ht' : 0 < t) {c : ℝ} (hc' : 1 < c) :
    ∀ᶠ R : ℝ in atTop, ∀ f ∈ V, maxModulus p f (t*R) ≤ c * t^α * maxModulus p f R := by
  rcases le_or_gt 1 t with hlo|hlo
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    intro f hf
    have h := realGrowth_ratio ht hc ha (hV hf) hR hlo
    rw [mul_assoc]
    exact h.trans (le_mul_of_one_le_left ((modulus_nonneg p (hc _ (hV hf).1)
      (mul_pos ht' hR)).trans h) hc'.le)
  rcases ha.eq_or_lt with hzero|ha'
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    intro f hf
    rw [← hzero,rpow_zero,mul_one]
    exact (modulus_mono p (hc _ (hV hf).1) (mul_pos ht' hR)
      (mul_le_of_le_one_left hR.le hlo.le)).trans
      (le_mul_of_one_le_left (modulus_nonneg p (hc _ (hV hf).1) hR) hc'.le)
  have htcont : Continuous fun b : ℝ => t^b :=
    continuous_const.rpow continuous_id (fun _ => .inl ht'.ne')
  have hbnd : t^α < c * t^α := lt_mul_of_one_lt_left (rpow_pos_of_pos ht' α) hc'
  obtain ⟨β,hba,hb,hβ⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ha')).and
      ((htcont.continuousWithinAt (s := Iio α)).tendsto.eventually (gt_mem_nhds hbnd)))).exists
  change β < α at hba
  have hV' : V ≤ growthSpace A p d := by
    rw [← realGrowth_nat]
    exact hV.trans (realGrowth_mono A p had)
  let _ := Submodule.finiteDimensional_of_le hV'
  have h := uniform_lower_ratio hg ht hc hV' hdeg had hb.le hba (one_lt_inv₀ ht' |>.mpr hlo)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop ht').eventually h] with R hR hr
  intro f hf
  have hh := hr _ hf
  simp only [id_eq] at hh
  rw [show (t*R)*t⁻¹ = R by field_simp,Real.inv_rpow ht'.le,inv_mul_le_iff₀
    (rpow_pos_of_pos ht' _)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hβ.le (modulus_nonneg p (hc _ (hV hf).1) hR))

end KahlerRigidity.Liu.GrowthApproximation
