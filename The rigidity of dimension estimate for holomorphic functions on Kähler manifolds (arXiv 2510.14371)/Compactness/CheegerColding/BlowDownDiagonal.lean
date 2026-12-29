import CheegerColding.BlowDownCompactness
import CheegerColding.BlowDownIteration
import CheegerColding.BlowDownGrowth
import CheegerColding.BlowDownWeakVolume

/-!
# The two scales in a collapsed Euclidean blow-down

First fix the sequence converging at infinity. A tangent at a point
of this limit is obtained by resampling that sequence, with its
original maps, at a strictly increasing sequence of indices. We keep
track of both scales and of the unnormalized volume ratio.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

open PoincareMT RiemannianMetric

universe u
variable {m j : ℕ} {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] {p : X} {o q : Z} {y : Y}
    {r : ℕ → Ioi (0 : ℝ)} {f : ℕ → Z → X}

/-- In a Euclidean limit the normalized measure is unique. In particular
the whole sequence converges to the same measure, also in rank zero. -/
theorem Approximates.euclidean_measured {F : ℕ → Flat j → X}
    (h : Approximates (0 : Flat j) r F) (M : RicciModel m 0 X) :
    NormalizedLimit 0 M.volume (unitVolume j) r F := by
  choose W d b hB N e hm he hv using fun i => scaled_normalized M (r i)
  let _ : ∀ i, MetricSpace (W i) := d
  let _ : ∀ i, MeasurableSpace (W i) := b
  let _ : ∀ i, BorelSpace (W i) := hB
  let _ : ∀ i, ProperSpace (W i) := fun i => (N i).proper
  let L := h.pointed e he
  obtain ⟨A⟩ := L.exists_borelInverse
  have H : MeasuredLimit L (fun i => (N i).normalizedVolume (e i (F i 0))) (unitVolume j) :=
    ⟨A,inferInstance,renormalized_convergence N tendsto_const_nhds A⟩
  have hu := H.normalized_unit N (K := 0) (fun _ => le_rfl)
  have hp (s : ℝ) (hs : 0 < s) := modelVolume_pos (by omega : 1 ≤ m+1) (sq_nonneg (0:ℝ)) hs
  have hb := Eventually.of_forall (f := atTop)
    fun i => (N i).normalized_comparison le_rfl (e i (F i 0))
  have hc := continuous_modelVolume (m+1) ((0:ℝ)^2)
  have hpos := (H.relative_comparison hc hp hb).full_support (o := (0 : Flat j)) hp
    (by rw [unitVolume_ball _ zero_lt_one,one_pow]; exact zero_lt_one)
  have htest := normalizedLimit_of_pointed (c := fun i => F i 0) e he hm N
    (fun i => hv i _) L H hpos hu (fun z R hR => H.sphere_null hc hp hb z hR)
  simpa only [L,Approximates.pointed,Equiv.symm_apply_apply] using htest

/-- For each fixed secondary scale the volume ratio tends to zero even
at the samples of a point away from the first basepoint. -/
theorem Approximates.shifted_collapse (h : Approximates o r f)
    (M : RicciModel m 0 X) (hz : asymptoticRatio M p = 0)
    (hc : ∀ i, f i o = p) (hr : Tendsto (fun i => (r i).val) atTop atTop)
    (q : Z) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun i => ratio M (f i q) ((r i).val * s)) atTop (𝓝 0) := by
  let C := dist q o + 1 + s
  have hC : 0 < C := by unfold C; positivity
  have ht := ((ratio_tendsto M p).comp (hr.const_mul_atTop hC)).const_mul ((C/s)^(m+1))
  rw [hz,mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (Eventually.of_forall fun i =>
      ratio_nonneg M _ (mul_pos (r i).property hs)) ?_
  filter_upwards [h (dist q o + 1) (by positivity) 1 zero_lt_one] with i hi
  have hdist := (abs_le.mp (hi.distortion q o (lt_add_one _).le (by simp; positivity))).2
  rw [hc] at hdist
  have hi' : 0 < (r i).val := (r i).property
  have hd : dist (f i q) p ≤ (dist q o + 1) * (r i).val :=
    (div_le_iff₀ hi').mp (by linarith only [hdist])
  have hb := ratio_shift_bound M (f i q) p (mul_pos hi' hs) (mul_pos hC hi')
    (by unfold C; rw [add_mul,mul_comm s]; linarith only [hd])
  rw [show C * (r i).val / ((r i).val * s) = C/s by field_simp] at hb
  exact hb

/-- Dividing distances first by the outer scale and then by the tangent
scale divides them by this product. -/
def productScale (a b : Ioi (0 : ℝ)) : Ioi (0 : ℝ) :=
  ⟨a.val * b.val,show 0 < a.val * b.val from mul_pos a.property b.property⟩

/-- The two independent limits must be diagonalized. The outer index
can be taken strictly increasing while the product scale diverges and
the unnormalized volume ratio tends to zero. -/
theorem Approximates.collapsing_diagonal (h : Approximates o r f)
    (M : RicciModel m 0 X) (hz : asymptoticRatio M p = 0)
    (hc : ∀ i, f i o = p) (hr : Tendsto (fun i => (r i).val) atTop atTop)
    (ht : TangentAt q y) :
    ∃ (ψ : ℕ → ℕ) (s : ℕ → Ioi (0 : ℝ)) (g : ℕ → Y → Z),
      StrictMono ψ ∧ Tendsto (fun i => (s i).val) atTop (𝓝 0) ∧
      (∀ i, g i y = q) ∧ Approximates y s g ∧
      Tendsto (fun i => (r (ψ i)).val * (s i).val) atTop atTop ∧
      Approximates y (fun i => productScale (r (ψ i)) (s i)) (fun i => f (ψ i) ∘ g i) ∧
      Tendsto (fun i => ratio M (f (ψ i) q) ((r (ψ i)).val * (s i).val)) atTop (𝓝 0) := by
  let ε (i : ℕ) := 1 / ((i : ℝ)+1)
  let δ (i : ℕ) := ε i / 3
  have he (i : ℕ) : 0 < ε i := by unfold ε; positivity
  have hd (i : ℕ) : 0 < δ i := div_pos (he i) (by norm_num)
  choose t g ht₁ ht₂ hq hg using fun i : ℕ => ht (i+1+3*δ i)
    (by have := hd i; positivity) (δ i) (hd i) (ε i) (he i)
  let s : ℕ → Ioi (0 : ℝ) := fun i => ⟨t i,ht₁ i⟩
  have hs : Tendsto (fun i => (s i).val) atTop (𝓝 0) :=
    squeeze_zero (fun i => (ht₁ i).le) (fun i => (ht₂ i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Approximates y s g := by
    apply Approximates.of_diagonal
    intro i
    have := he i
    exact (hg i).mono (by have := hd i; linarith)
      (show δ i ≤ ε i by unfold δ; linarith)
  have hstep (i : ℕ) : ∀ᶠ j in atTop, (i:ℝ) < (r j).val * t i ∧
      BallApprox y (f j ∘ g i) ((r j).val * t i) (i+1) (ε i) ∧
      ratio M (f j q) ((r j).val * t i) < ε i := by
    have hi := ht₁ i
    have hδ := hd i
    filter_upwards [hr.eventually (eventually_gt_atTop ((i:ℝ) / t i)),
      h (dist (g i y) o + ((i+1) + 4*δ i)*t i) (by positivity) (δ i*t i) (by positivity),
      (h.shifted_collapse M hz hc hr q hi).eventually (gt_mem_nhds (he i))] with j hj hj' hv
    exact ⟨(div_lt_iff₀ hi).mp hj,
      (BallApprox.comp (r j).property hi (by positivity) hδ hj' (hg i)).mono
        le_rfl (by unfold δ; linarith),hv⟩
  obtain ⟨ψ,hψ,hψ'⟩ := extraction_forall_of_eventually hstep
  exact ⟨ψ,s,g,hψ,hs,hq,ha,tendsto_atTop_mono (fun i => (hψ' i).1.le)
    tendsto_natCast_atTop_atTop,Approximates.of_diagonal (fun i => (hψ' i).2.1),
    squeeze_zero (fun i => ratio_nonneg M _ (mul_pos (r (ψ i)).property (ht₁ i)))
      (fun i => (hψ' i).2.2.le) tendsto_one_div_add_atTop_nhds_zero_nat⟩

end CheegerColding.BlowDown
