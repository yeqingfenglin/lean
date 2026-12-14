import KahlerRigidity.Walk

/-!
# Completeness of the metric in §5

The conformal density tends to zero at infinity. A uniform lower bound
holds on bounded sets. Short curves cannot leave a slightly larger set.
These observations transfer Cauchy sequences to the Euclidean product.
-/

noncomputable section
namespace KahlerRigidity.ExampleMetric

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {lam : ℝ} {x y : ℂ × E} {l R : ℝ}

private theorem large_length (hl : 0 < lam) (hu : lam < 1) (hR : 1 ≤ R) :
    R ^ lam ≤ 3 * (density lam (2*R) * R) := by
  have hpos := zero_lt_one.trans_le hR
  have hc : (3 * R) ^ (lam - 1) ≤ density lam (2 * R) := by
    unfold density
    rw [show (3 * R) ^ (lam - 1) = ((3 * R)^2)^((lam - 1) / 2) by
      rw [← Real.rpow_natCast_mul (by positivity)]; norm_num; ring_nf]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  have h₀ := hl.le
  calc
      _ ≤ (3 * R) ^ lam := Real.rpow_le_rpow hpos.le (by linarith) h₀
      _ = (3 * R) ^ (lam - 1) * (3 * R) := by rw [Real.rpow_sub_one (by positivity)]; field_simp
      _ ≤ density lam (2 * R) * (3 * R) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring

theorem pathDist_tail [CompleteSpace E] (lam : ℝ) (x y : ℂ × E) :
    ‖y.2 - x.2‖ ≤ pathDist lam x y := le_pathDist fun _ h => h.tail

theorem pathDist_head (hl : 0 < lam) (hu : lam < 1) (y : ℂ × E) :
    ‖y.1‖ ^ lam ≤ 1 + 3 * pathDist lam 0 y := by
  suffices hh : (‖y.1‖ ^ lam - 1) / 3 ≤ pathDist lam 0 y by linarith
  apply le_pathDist
  intro l h
  obtain ⟨M,hM,hb⟩ := h.head hu
  simp only [Prod.fst_zero, sub_zero, norm_zero] at hM hb
  have hM₀ := (norm_nonneg _).trans hM
  have hm := Real.rpow_le_rpow (norm_nonneg _) hM hl.le
  rcases le_total M 1 with h₁ | h₁
  · linarith [h.nonneg, Real.rpow_le_one hM₀ h₁ hl.le]
  · linarith [large_length hl hu h₁,hb (2*M) (.inl (by linarith))]

/-- Short-path control, uniform for initial points in a bounded cylinder. -/
theorem pathDist_local_head (hl : 0 < lam) (hu : lam < 1) (hR : 1 ≤ R)
    (hx : ‖x.1‖ ≤ R) (hxy : pathDist lam x y < 1/3) :
    density lam (2*R) * ‖y.1 - x.1‖ ≤ pathDist lam x y := by
  have hh : min (1/3) (density lam (2*R) * ‖y.1-x.1‖) ≤ pathDist lam x y := by
    apply le_pathDist
    intro l h
    obtain ⟨M,hM,hb⟩ := h.head hu
    rcases le_total M R with h₁|h₁
    · exact min_le_of_right_le ((mul_le_mul_of_nonneg_left hM (density_pos ..).le).trans
        (hb (2*R) (.inl (by linarith))))
    · apply min_le_of_left_le
      have hM₁ := hR.trans h₁
      linarith [large_length hl hu hM₁, hb (2*M) (.inl (by linarith)),
        Real.one_le_rpow hM₁ hl.le]
  exact (min_le_iff.mp hh).resolve_left hxy.not_ge

theorem pathDist_local [CompleteSpace E] (hl : 0 < lam) (hu : lam < 1) (hR : 1 ≤ R)
    (hx : ‖x.1‖ ≤ R) (hxy : pathDist lam x y < 1/3) :
    density lam (2*R) * dist x y ≤ pathDist lam x y := by
  rw [Prod.dist_eq, mul_max_of_nonneg _ _ (density_pos ..).le]
  apply max_le
  · rw [dist_comm,dist_eq_norm]
    exact pathDist_local_head hl hu hR hx hxy
  · rw [dist_comm,dist_eq_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (density_le_one hu (by linarith))).trans
      (pathDist_tail ..)

/-- A uniform Euclidean radius for short paths beginning in a given cylinder. -/
theorem pathDist_local_bound (hl : 0 < lam) (hu : lam < 1) (hR : 1 ≤ R)
    (hx : ‖x.1‖ ≤ R) (hxy : pathDist lam x y < 1/3) : ‖y.1‖ ≤ 2*R := by
  have hh := pathDist_local_head hl hu hR hx hxy
  have hb : 1 ≤ 3 * (density lam (2*R) * R) :=
    (Real.one_le_rpow hR hl.le).trans (large_length hl hu hR)
  have hd : ‖y.1-x.1‖ ≤ R := by
    apply le_of_mul_le_mul_left _ (density_pos lam (2*R))
    linarith
  linarith [norm_sub_norm_le y.1 x.1]

variable [CompleteSpace E]

theorem pathDist_eq_zero (hl : 0 < lam) (hu : lam < 1) (h : pathDist lam x y = 0) : x = y := by
  apply dist_eq_zero.mp
  have hh := pathDist_local hl hu (le_max_left 1 ‖x.1‖) (le_max_right _ _)
    (y := y) (by rw [h]; norm_num)
  rw [h] at hh
  exact le_antisymm (le_of_mul_le_mul_left (hh.trans_eq (mul_zero _).symm)
    (density_pos ..)) dist_nonneg

/-- The product carrying its conformal length distance. -/
@[ext] structure Space (lam : ℝ) (E : Type*) where
  coords : ℂ × E

variable [Fact (0 < lam)] [Fact (lam < 1)]

instance : MetricSpace (Space lam E) where
  dist a b := pathDist lam a.coords b.coords
  dist_self a := pathDist_self Fact.out a.coords
  dist_comm a b := pathDist_comm lam a.coords b.coords
  dist_triangle a b c := pathDist_triangle lam a.coords b.coords c.coords
  eq_of_dist_eq_zero h := Space.ext (pathDist_eq_zero Fact.out Fact.out h)

/-- Coordinate convergence for Cauchy sequences in the path distance. -/
theorem cauchy_coords {u : ℕ → Space lam E} (h : CauchySeq u) :
    CauchySeq (fun n => (u n).coords) := by
  have hl : 0 < lam := Fact.out
  have hu : lam < 1 := Fact.out
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h (1/3) (by norm_num)
  let R := max 1 ‖(u N).coords.1‖
  have hR : 1 ≤ R := le_max_left ..
  have hb (n : ℕ) (hn : N ≤ n) : ‖(u n).coords.1‖ ≤ 2*R :=
    pathDist_local_bound hl hu hR (x := (u N).coords) (le_max_right ..) (hN N le_rfl n hn)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hc := density_pos lam (2*(2*R))
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp h _ (mul_pos hc hε)
  refine ⟨max N M,fun m hm n hn => ?_⟩
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  apply lt_of_mul_lt_mul_left _ hc.le
  exact (pathDist_local hl hu (by linarith : 1 ≤ 2*R) (hb m hm₁)
    (y := (u n).coords) (hN m hm₁ n hn₁)).trans_lt (hM m hm₂ n hn₂)

theorem continuous_mk : Continuous (Space.mk (lam := lam) (E := E)) := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  refine ⟨ε/2,by positivity,fun y hy => ?_⟩
  exact (pathDist_upper (lam := lam) Fact.out y x).trans_lt (by linarith)

/-- The product of the weighted line and a complete normed space is complete. -/
instance complete : CompleteSpace (Space lam E) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchy_coords hu)
  exact ⟨⟨x⟩, (continuous_mk (lam := lam)).continuousAt.tendsto.comp hx⟩

theorem continuous_coords : Continuous (Space.coords (lam := lam) (E := E)) := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  let R := max 1 ‖x.coords.1‖
  have hc := density_pos lam (2*R)
  refine ⟨min (1/3) (density lam (2*R) * ε),lt_min (by norm_num) (mul_pos hc hε),
    fun y hy => ?_⟩
  rw [dist_comm] at hy ⊢
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hy
  apply lt_of_mul_lt_mul_left _ hc.le
  exact (pathDist_local Fact.out Fact.out (le_max_left 1 ‖x.coords.1‖)
    (x := x.coords) (y := y.coords) (le_max_right ..) ha).trans_lt hb

/-- The length metric induces the ordinary product topology. -/
def coordinateHomeomorph : Space lam E ≃ₜ (ℂ × E) where
  toFun := Space.coords
  invFun := Space.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_coords
  continuous_invFun := continuous_mk

end KahlerRigidity.ExampleMetric
