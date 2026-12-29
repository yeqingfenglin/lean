import CheegerColding.ConeSpine
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Packing cone vertices by their Euclidean rank

Use the induced Euclidean metric on the spine. Disjoint balls of
half the separation fit in the ball of radius two, also in rank zero.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open scoped Function

variable {N j k : ℕ} {t : ℝ}

theorem euclidean_packing (u : Fin N → EuclideanSpace ℝ (Fin j))
    (ht : t ∈ Ioo (0:ℝ) 1) (hb : ∀ a, dist (u a) 0 ≤ 1)
    (hs : ∀ a b, a ≠ b → t ≤ dist (u a) (u b)) : (N:ℝ) ≤ (4/t)^j := by
  borelize (EuclideanSpace ℝ (Fin j))
  let ν : Measure (EuclideanSpace ℝ (Fin j)) := Measure.addHaar
  let B (a : Fin N) := ball (u a) (t/2)
  have hdisj : Pairwise (Disjoint on B) := fun a b hab =>
    ball_disjoint_ball ((add_halves t).trans_le (hs a b hab))
  have hsub : (⋃ a, B a) ⊆ ball 0 2 := by
    refine iUnion_subset fun a => ball_subset_ball' ?_
    linarith only [hb a,ht.2]
  have hv (x : EuclideanSpace ℝ (Fin j)) {r : ℝ} (hr : 0 < r) :
      ν.real (ball x r) = r^j * ν.real (ball 0 1) := by
    rw [Measure.real,ν.addHaar_ball_of_pos _ hr,finrank_euclideanSpace_fin,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    rfl
  have hvol := measureReal_mono (μ := ν) hsub measure_ball_lt_top.ne
  rw [measureReal_iUnion_fintype hdisj (fun _ => measurableSet_ball)
    (fun _ => measure_ball_lt_top.ne),hv _ (by norm_num)] at hvol
  simp only [B,hv _ (half_pos ht.1),Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_assoc] at hvol
  have hp : 0 < ν.real (ball 0 1) := ENNReal.toReal_pos
    (isOpen_ball.measure_ne_zero _ (nonempty_ball.mpr zero_lt_one)) measure_ball_lt_top.ne
  rw [show 4/t = 2/(t/2) by ring,div_pow,le_div_iff₀ (pow_pos (half_pos ht.1) _)]
  exact le_of_mul_le_mul_right hvol hp

theorem rank_packing_scale {d : ℝ≥0} (hd : (k:ℝ) < d) :
    ∃ (t : ℝ) (N : ℕ), t ∈ Ioo (0:ℝ) 1 ∧ (N:ℝ)*t^(d:ℝ) ≤ 1 ∧ (4/t)^k < (N+1:ℕ) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (h.rpow_const_nhds_zero (sub_pos.mpr hd)).const_mul ((4:ℝ)^k)
  rw [mul_zero] at hl
  obtain ⟨t,ht,ht',he⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((h.eventually (gt_mem_nhds zero_lt_one)).and (hl.eventually (gt_mem_nhds zero_lt_one)))).exists
  refine ⟨t,⌊(4/t)^k⌋₊,⟨ht,ht'⟩,?_,by simpa using Nat.lt_floor_add_one ((4/t)^k)⟩
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ (4/t)^k))
    (by positivity : 0 ≤ t^(d:ℝ))).trans ?_
  rw [Real.rpow_sub ht,Real.rpow_natCast] at he
  rw [div_pow]
  exact le_of_eq_of_le (by ring) he.le

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}

theorem SplitsLines.pack_vertices (h : SplitsLines Y) (ho : RadialCone o)
    (hk : ¬HasFlat (k+1) o) (ht : t ∈ Ioo (0:ℝ) 1) (u : Fin N → Y)
    (hu : ∀ a, RadialCone (u a)) (hb : ∀ a, dist (u a) o ≤ 1)
    (hs : ∀ a b, a ≠ b → t ≤ dist (u a) (u b)) : (N:ℝ) ≤ (4/t)^k := by
  obtain ⟨j,hj,f,hf,h₀,he⟩ := h.spine ho hk
  have hc (a) : ∃ x, f x = u a := by
    change u a ∈ range f
    rw [he]
    exact hu a
  choose v hv using hc
  refine (euclidean_packing v ht (fun a => ?_) (fun a b hab => ?_)).trans
    (pow_le_pow_right₀ ((one_le_div ht.1).mpr (by linarith only [ht.2])) hj)
  · rw [← hf.dist_eq,hv,h₀]
    exact hb a
  · rw [← hf.dist_eq,hv,hv]
    exact hs a b hab

end CheegerColding