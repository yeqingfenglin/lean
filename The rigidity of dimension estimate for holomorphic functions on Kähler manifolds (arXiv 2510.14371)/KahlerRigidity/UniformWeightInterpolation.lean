import KahlerRigidity.UniformWeightGrowth
import KahlerRigidity.UniformWeightError

/-!
# Removing the smoothing parameter on the entire fiber

A uniform weighted L² error bound forces convergence of the values of
holomorphic approximants at every point of the fiber, including critical
points. The evaluation image of the fixed growth space is closed in the
product topology. Thus a single function interpolates all these values
exactly, without a finiteness assumption on the fiber.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter Metric MeasureTheory
open scoped Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

open KahlerRigidity.CheegerColding

variable {n : ℕ} {X : Type*} [MetricSpace X] [ProperSpace X]
  {A : Subalgebra ℂ (X → ℂ)}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]

local notation "E" => (Fin n → ℂ)

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] [IsLocallyFiniteMeasure μ] in
private theorem local_exponential {F : X → E} {a : E} {q : X}
    (ha : F q = a) (hl : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 q, dist (F z) (F q) ≤ L * dist q z) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ ball q r,
      Real.exp (potential (shift F a) (n+1) (r^2) z) ≤ C * r^(2*(n+1)) := by
  obtain ⟨L,hL,hl⟩ := hl
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hl
  let B := (n:ℝ) * L^2
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨(1+B)^(n+2),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hδ),
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with r hr hrδ hr'
  change 0 < r at hr
  change r < 1 at hr'
  intro z hz
  have hb := hδ' (ball_subset_ball (le_of_lt hrδ) hz)
  change dist (F z) (F q) ≤ L * dist q z at hb
  rw [ha,dist_eq_norm] at hb
  have hd : dist q z < r := (dist_comm _ _).trans_lt (mem_ball.mp hz)
  let s := squareSum (shift F a z)
  have hs : 0 ≤ s := squareSum_nonneg _
  have hsz : s ≤ B*r^2 := by
    calc
      _ ≤ ∑ _j : Fin n, (L*r)^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (F z-a) i).trans
          (hb.trans (mul_le_mul_of_nonneg_left hd.le hL))) _
      _ = _ := by simp [B,mul_pow,mul_assoc]
  have hsz' : s ≤ B := hsz.trans (mul_le_of_le_one_right hB
    (pow_le_one₀ hr.le hr'.le))
  rw [exp_potential _ (sq_pos_of_pos hr),pow_succ' (1+B) (n+1),pow_mul r, mul_assoc,← mul_pow]
  exact mul_le_mul (add_le_add_right hsz' _) (pow_le_pow_left₀ (by positivity)
    (by change r^2 + s ≤ _; linarith only [hsz]) _) (by positivity) (by positivity)

theorem tendsto_on_fiber {F : X → E} {a : E} {q : X} {ψ : X → ℂ} {c : ℂ}
    (hm : MeanBound A μ n) (hc : ∀ f ∈ A, Continuous f)
    (ha : F q = a) (hl : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 q, dist (F z) (F q) ≤ L * dist q z)
    (hψ : Continuous ψ) (he : ψ =ᶠ[𝓝 q] fun _ => c)
    {M : ℝ} (hM : 0 ≤ M) {H : ℝ → X → ℂ}
    (hh : ∀ᶠ r : ℝ in 𝓝[>] 0, H r ∈ A ∧
      WeightedBound μ (H r-ψ) (potential (shift F a) (n+1) (r^2)) M) :
    Tendsto (fun r => H r q) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨C,hC,h⟩ := local_exponential ha hl
  obtain ⟨B,hB,hb⟩ := hm
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp he
  have hout : Tendsto (fun r : ℝ => Real.sqrt (B*C*M) * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.sqrt (B*C*M))).mul
      (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hout
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hδ),h,hh]
    with r hr hrδ h₁ h₂
  change 0 < r at hr
  have hmass := h₂.2.local_mass ((hc _ h₂.1).sub hψ) q r (by positivity) h₁
  have hc' : (fun _ : X => c) ∈ A := A.algebraMap_mem c
  have hmean := hb _ (A.sub_mem h₂.1 hc') q r hr
  have heq : (∫ z in ball q r, ‖(H r - (fun _ : X => c)) z‖^2 ∂μ) =
      ∫ z in ball q r, ‖(H r-ψ) z‖^2 ∂μ := by
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : ψ z = c := hδ' (ball_subset_ball (le_of_lt hrδ) hz)
    simp only [Pi.sub_apply,hz']
  rw [heq] at hmean
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos hr (2*n))
  refine (hmean.trans (mul_le_mul_of_nonneg_left hmass hB.le)).trans_eq ?_
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity),mul_add,pow_add]
  ring

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] [IsLocallyFiniteMeasure μ] [MetricSpace X] in
theorem interpolate_of_tendsto {S : Set X} {P : Submodule ℂ (X → ℂ)}
    (hf : FiniteDimensional ℂ P) {ψ : X → ℂ} {H : ℝ → X → ℂ}
    (hh : ∀ᶠ r : ℝ in 𝓝[>] 0, H r ∈ P)
    (ht : ∀ q ∈ S, Tendsto (fun r => H r q) (𝓝[>] 0) (𝓝 (ψ q))) :
    ∃ f ∈ P, EqOn f ψ S := by
  let L : P →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun u q => u.val q.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc := L.range.closed_of_finiteDimensional
  have hlim : Tendsto (fun r : ℝ => fun q : S => H r q.val) (𝓝[>] 0)
      (𝓝 fun q : S => ψ q.val) := tendsto_pi_nhds.mpr fun q => ht q.val q.property
  have hmem : (fun q : S => ψ q.val) ∈ L.range := hc.mem_of_tendsto hlim
    (hh.mono fun r hr => ⟨⟨H r,hr⟩,rfl⟩)
  obtain ⟨u,hu⟩ := hmem
  exact ⟨u.val,u.property,fun q hq => congrFun hu ⟨q,hq⟩⟩

theorem exact_interpolation {F : X → E} {a : E} {p : X} {d : ℕ} {ψ : X → ℂ}
    (hm : MeanBound A μ n) (hc : ∀ f ∈ A, Continuous f)
    (hfin : FiniteDimensional ℂ (growthSpace A p (d*(n+2)-n)))
    (hg : ∀ j, HasGrowth p d (fun z => F z j))
    (hl : ∀ q, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 q, dist (F z) (F q) ≤ L * dist q z)
    (hψ : Continuous ψ) (hcomp : HasCompactSupport ψ)
    (he : ∀ q, F q = a → ψ =ᶠ[𝓝 q] fun _ => ψ q)
    {M : ℝ} (hM : 0 ≤ M) {H : ℝ → X → ℂ}
    (hh : ∀ᶠ r : ℝ in 𝓝[>] 0, H r ∈ A ∧
      WeightedBound μ (H r-ψ) (potential (shift F a) (n+1) (r^2)) M) :
    ∃ f ∈ growthSpace A p (d*(n+2)-n), ∀ q, F q = a → f q = ψ q := by
  obtain ⟨N,hN,h⟩ := potential_growth hg a (n+1)
  have hH : ∀ᶠ r : ℝ in 𝓝[>] 0, H r ∈ growthSpace A p (d*(n+2)-n) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),hh]
      with r hr hr' hh'
    change 0 < r at hr
    have hb := h (r^2) (sq_pos_of_pos hr) (pow_le_one₀ hr.le (le_of_lt hr'))
    rw [mul_assoc] at hb
    exact mem_growthSpace.mpr ⟨hh'.1,polynomial_of_weighted hm hh'.1 (hc _ hh'.1)
      hψ hcomp hh'.2 hM hN hb⟩
  obtain ⟨f,hf,hf'⟩ := interpolate_of_tendsto (S := {q | F q = a}) hfin hH
    (fun q hq => tendsto_on_fiber hm hc hq (hl q) hψ (he q hq) hM hh)
  exact ⟨f,hf,fun _ hq => hf' hq⟩

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
