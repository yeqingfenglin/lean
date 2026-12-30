import KahlerRigidity.GrowthNormal
import KahlerRigidity.GrowthProjection
import KahlerRigidity.GrowthMontel

/-!
# The growth gap off a finite-dimensional space

Project using a fixed finite collection of values. If an arbitrarily
long outer annulus failed to detect growth faster than the given
degree on the kernel, its normalized functions would limit to a
nonzero polynomial-growth function in the kernel.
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
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ}

theorem growth_gap (hg : UniformGradient A) (ht : ThreeCircle p A)
    (hc : ∀ f ∈ A, Continuous f)
    (hl : ∀ {F : ℕ → X → ℂ} {g : X → ℂ}, (∀ i, F i ∈ A) →
      TendstoLocallyUniformlyOn F g atTop univ → g ∈ A)
    {P : (X → ℂ) →ₗ[ℂ] (X → ℂ)} (hP : Continuous P)
    (he : ∀ f ∈ growthSpace A p d, P f = f) (C : ℝ) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, 1 ≤ R → ∀ f ∈ A, P f = 0 →
      C * T^d * maxModulus p f R ≤ maxModulus p f (R*T) := by
  by_contra! h
  let δ := fun i : ℕ => 1/((i:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose T hT ht' hs using fun i : ℕ =>
    outer_scale d C i (by unfold δ; positivity : 0 < δ i)
  choose R hR F hF hz hm using fun i => h (T i) (hT i)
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
      ∀ x, dist p x ≤ s → ‖G i x‖ ≤ s^((d:ℝ)+δ i) := by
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
    exact mul_le_mul_of_nonneg_left ((hm i).le.trans (mul_le_mul_of_nonneg_right (hs i)
      (modulus_nonneg p (hc _ (hF i)) (hR₀ i)))) (norm_nonneg _)
  obtain ⟨σ,g,_,hne,hgrow,hlim⟩ := compact_normalized hg hc hG h₁ hδ hb
  have hpg : P g = g := he _ ⟨hl (fun _ => hG _) hlim,hgrow⟩
  have htG : Tendsto (G ∘ σ) atTop (𝓝 g) :=
    tendsto_pi_nhds.mpr fun x => hlim.tendsto_at (mem_univ x)
  have hz' : P g = 0 := isClosed_singleton.mem_of_tendsto
    ((hP.tendsto g).comp htG) (Eventually.of_forall fun i => by
      simp [G,hz])
  exact hne (hpg.symm.trans hz')

end KahlerRigidity.Liu.GrowthApproximation
