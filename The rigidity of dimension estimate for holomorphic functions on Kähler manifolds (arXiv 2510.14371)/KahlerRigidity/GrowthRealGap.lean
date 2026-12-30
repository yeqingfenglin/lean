import KahlerRigidity.GrowthApproximation
import KahlerRigidity.GrowthExponentComparison

/-!
# The gap above a real growth degree

The dilation is chosen so that its extra power dominates a factor of
two. The argument takes place on the whole kernel of a fixed projection,
including functions with no polynomial bound.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Metric Filter Real
open scoped Topology

namespace KahlerRigidity.Liu.GrowthApproximation
open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X] [ProperSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α : ℝ}


theorem real_projection (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A)
    (hc : ∀ f ∈ A, Continuous f) (p : X) (α : ℝ) :
    ∃ P : Module.End ℂ (X → ℂ), Continuous P ∧
      (∀ f, P f ∈ realGrowth A p α) ∧ ∀ f ∈ realGrowth A p α, P f = f := by
  obtain ⟨d,hd⟩ := exists_nat_gt α
  let _ := finite_growth hg ht hc p d
  have hs : realGrowth A p α ≤ growthSpace A p d := by
    rw [← realGrowth_nat]
    exact realGrowth_mono A p hd.le
  obtain ⟨Q,hQ,hQm,hQe⟩ := projection hg ht hc p d
  let F := Q.codRestrict (growthSpace A p d) hQm
  have hF : Continuous F := hQ.subtype_mk _
  obtain ⟨L,hL⟩ := (Submodule.inclusion hs).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective hs))
  let P := (realGrowth A p α).subtype.comp (L.comp F)
  refine ⟨P,continuous_subtype_val.comp (L.continuous_of_finiteDimensional.comp hF),
    fun f => (L (F f)).property,fun f hf => ?_⟩
  have he : F f = Submodule.inclusion hs ⟨f,hf⟩ := Subtype.ext (hQe f (hs hf))
  exact congrArg Subtype.val ((congrArg L he).trans (DFunLike.congr_fun hL ⟨f,hf⟩))

theorem kernel_real_gap (hg : UniformGradient A) (ht : ThreeCircle p A)
    (hc : ∀ f ∈ A, Continuous f)
    (hl : ∀ {F : ℕ → X → ℂ} {g : X → ℂ}, (∀ i, F i ∈ A) →
      TendstoLocallyUniformlyOn F g atTop univ → g ∈ A)
    {P : (X → ℂ) →ₗ[ℂ] (X → ℂ)} (hP : Continuous P)
    (_ha : 0 ≤ α) (he : ∀ f ∈ realGrowth A p α, P f = f) :
    ∃ δ T : ℝ, 0 < δ ∧ 1 < T ∧ 2 ≤ T^δ ∧
      ∀ R : ℝ, 1 ≤ R → ∀ f ∈ A, P f = 0 →
        T^(α+δ) * maxModulus p f R ≤ maxModulus p f (R*T) := by
  by_contra! h
  let δ := fun i : ℕ => 1/((i:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (i) : 0 < δ i := by unfold δ; positivity
  choose T hT ht' hs using fun i : ℕ =>
    ((eventually_gt_atTop (1:ℝ)).and ((eventually_gt_atTop (i:ℝ)).and
      ((tendsto_rpow_atTop (hp i)).eventually (eventually_ge_atTop 2)))).exists
  choose R hR F hF hz hm using fun i => h (δ i) (T i) (hp i) (hT i) (hs i)
  have hR₀ (i) := zero_lt_one.trans_le (hR i)
  have hT₀ (i) := zero_lt_one.trans (hT i)
  have hn (i) : F i ≠ 0 := by
    intro hi
    have h₀ := hm i
    obtain ⟨x,_,hx⟩ := (maxModulus_spec p (hc _ (hF i)) (hR₀ i)).1
    obtain ⟨y,_,hy⟩ := (maxModulus_spec p (hc _ (hF i))
      (mul_pos (hR₀ i) (hT₀ i))).1
    rw [hx,hy] at h₀
    simp [hi] at h₀
  let a := fun i => ((maxModulus p (F i) 1 : ℝ) : ℂ)⁻¹
  let G := fun i => a i • F i
  have hG (i) : G i ∈ A := A.smul_mem (hF i) _
  have h₁ (i) : maxModulus p (G i) 1 = 1 := by
    have hu := maxModulus_pos ht (hF i) (hc _ (hF i)) (hn i) zero_lt_one
    rw [show G i = a i • F i by rfl,modulus_smul p (hc _ (hF i)) zero_lt_one]
    simp [a,abs_of_pos hu,hu.ne']
  have hg' (i) : G i ≠ 0 := by
    intro hzero
    obtain ⟨x,_,he'⟩ := (maxModulus_spec p (hc _ (hG i)) zero_lt_one).1
    have h₀ := h₁ i
    rw [he'] at h₀
    simp [hzero] at h₀
  have hb (s : ℝ) (hs₀ : 1 ≤ s) : ∀ᶠ i in atTop,
      ∀ x, dist p x ≤ s → ‖G i x‖ ≤ s^(α+δ i) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s)]
      with i hi
    intro x hx
    have hsT : s ≤ R i * T i := hi.trans ((ht' i).le.trans
      (le_mul_of_one_le_left (hT₀ i).le (hR i)))
    apply ((maxModulus_spec p (hc _ (hG i)) (zero_lt_one.trans_le hs₀)).2 x hx).trans
    apply inward_ratio ht (hG i) (hc _ (hG i)) (hg' i) (h₁ i) (hR i) (hT i) _ hs₀ hsT
    unfold G
    rw [modulus_smul p (hc _ (hF i)) (mul_pos (hR₀ i) (hT₀ i)),
      modulus_smul p (hc _ (hF i)) (hR₀ i),mul_left_comm _ ‖a i‖]
    exact mul_le_mul_of_nonneg_left (hm i).le (norm_nonneg _)
  obtain ⟨d,hd⟩ := exists_nat_gt α
  have hb' (s : ℝ) (hs : 1 ≤ s) : ∀ᶠ i in atTop,
      ∀ x, dist p x ≤ s → ‖G i x‖ ≤ s^((d:ℝ)+δ i) :=
    (hb s hs).mono fun i hi x hx => (hi x hx).trans
      (rpow_le_rpow_of_exponent_le hs (by linarith))
  obtain ⟨σ,g,hσ,hne,_,hlim⟩ := compact_normalized hg hc hG h₁ hδ hb'
  have hpg : P g = g := by
    apply he
    refine ⟨hl (fun _ => hG _) hlim,1,zero_le_one,fun x => ?_⟩
    rw [one_mul]
    let s := 1 + dist p x
    have hs : 1 ≤ s := le_add_of_nonneg_right dist_nonneg
    have ht' : Tendsto (fun i => s^(α+δ i)) atTop (𝓝 (s^α)) := by
      have he : Continuous fun b : ℝ => s^b :=
        continuous_const.rpow continuous_id (fun _ => .inl (zero_lt_one.trans_le hs).ne')
      simpa only [Function.comp_def,add_zero] using
        (he.tendsto _).comp (hδ.const_add α)
    exact le_of_tendsto_of_tendsto (hlim.tendsto_at (mem_univ x)).norm
      (ht'.comp hσ.tendsto_atTop) ((hσ.tendsto_atTop.eventually (hb _ hs)).mono
        fun i hi => hi x (le_add_of_nonneg_left zero_le_one))
  have htG : Tendsto (G ∘ σ) atTop (𝓝 g) :=
    tendsto_pi_nhds.mpr fun x => hlim.tendsto_at (mem_univ x)
  have hz' : P g = 0 := isClosed_singleton.mem_of_tendsto
    ((hP.tendsto g).comp htG) (Eventually.of_forall fun i => by
      simp [G,hz])
  exact hne (hpg.symm.trans hz')


end KahlerRigidity.Liu.GrowthApproximation
