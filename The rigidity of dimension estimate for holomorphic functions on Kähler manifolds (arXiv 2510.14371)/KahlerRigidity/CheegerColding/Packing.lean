import KahlerRigidity.CheegerColding.VolumeComparison
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Dimension of a Euclidean tangent

A grid of side `m` in a Euclidean limit gives `m^k` separated points in
a rescaled ball of radius proportional to `m`. The Bishop–Gromov packing
estimate bounds this by a constant times `m^(2*n)`. Volume convergence
is only needed to exclude equality when maximal volume growth fails.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter MeasureTheory Metric
open scoped Topology

variable {X Z : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MetricSpace Z] {μ : Measure X} {n k : ℕ}

/-- A family of disjoint radius-`r` balls with centers in a radius-`R` ball.
The comparison at each small center controls the ambient ball of radius `2*R`. -/
theorem packing_bound {ι : Type*} [Fintype ι]
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (p : X) (z : ι → X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hz : ∀ i, dist (z i) p ≤ R) (hsep : ∀ i j, i ≠ j → r + r ≤ dist (z i) (z j)) :
    (Fintype.card ι : ℝ) ≤ (3*R / r)^(2*n) := by
  have hR := hr.trans_le hrR
  let B := fun i => ball (z i) r
  let U := ball p (2*R)
  let c := (3*R / r)^(2*n)
  have hU : 0 < μ.real U := ENNReal.toReal_pos
    (hpos p _ (by positivity : 0 < 2*R)).ne' (hf p _ (by positivity : 0 < 2*R))
  have lower (i : ι) : μ.real U ≤ c * μ.real (B i) := by
    have hsub : U ⊆ ball (z i) (3*R) := by
      apply ball_subset_ball'
      rw [dist_comm]
      linarith [hz i]
    have hratio : μ.real U / (3*R)^(2*n) ≤ μ.real (B i) / r^(2*n) :=
      (div_le_div_of_nonneg_right (measureReal_mono hsub (hf _ _ (by positivity)))
        (by positivity)).trans
        (bg (z i) hr (show 0 < 3*R by positivity) (by linarith))
    unfold c
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (μ.real (B i))]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mp hratio
  have hsub : (⋃ i, B i) ⊆ U := Set.iUnion_subset fun i =>
    ball_subset_ball' (by linarith [hz i])
  have hdis : Pairwise (Function.onFun Disjoint B) :=
    fun i j hij => ball_disjoint_ball (hsep i j hij)
  apply le_of_mul_le_mul_right _ hU
  calc
    (Fintype.card ι : ℝ) * μ.real U = ∑ _ : ι, μ.real U := by simp
    _ ≤ ∑ i, c * μ.real (B i) := Finset.sum_le_sum fun i _ => lower i
    _ = c * μ.real (⋃ i, B i) := by
      rw [measureReal_iUnion_fintype hdis (fun _ => measurableSet_ball)
        (fun i => hf (z i) r hr), Finset.mul_sum]
    _ ≤ c * μ.real U := mul_le_mul_of_nonneg_left
      (measureReal_mono hsub (hf p _ (by positivity : 0 < 2*R))) (by unfold c; positivity)

variable {y : EuclideanSpace ℝ (Fin k)} {m : ℕ}

private def grid (y : EuclideanSpace ℝ (Fin k)) (a : Fin k → Fin m) :
    EuclideanSpace ℝ (Fin k) :=
  y + WithLp.toLp 2 (fun i => ((a i).val : ℝ))

private theorem grid_radius (a : Fin k → Fin m) :
    dist (grid y a) y ≤ √(k : ℝ) * m := by
  rw [grid, dist_eq_norm, add_sub_cancel_left, PiLp.norm_eq_of_L2]
  calc
    _ ≤ √(∑ _ : Fin k, (m : ℝ)^2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      change ‖((a i).val : ℝ)‖^2 ≤ (m : ℝ)^2
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (a i).isLt.le) _
    _ = _ := by
      simp [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq (Nat.cast_nonneg m)]

private theorem grid_separated (a b : Fin k → Fin m) (hab : a ≠ b) :
    1 ≤ dist (grid y a) (grid y b) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  rw [grid, grid, dist_eq_norm, add_sub_add_left_eq_sub, ← dist_eq_norm]
  refine le_trans ?_ (PiLp.dist_apply_le _ _ i)
  change 1 ≤ dist ((a i).val : ℝ) ((b i).val : ℝ)
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne (show (a i).val ≠ (b i).val from fun h => hi (Fin.ext h)) with h | h
  · have h' : ((a i).val : ℝ) + 1 ≤ (b i).val := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_trans (by linarith) (neg_le_abs _)
  · have h' : ((b i).val : ℝ) + 1 ≤ (a i).val := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_trans (by linarith) (le_abs_self _)

/-- Packing a separated integer grid through a single sufficiently accurate
ball approximation. Centers may vary along the blow-down. -/
theorem BlowDown.grid_bound_of_isometry {e : EuclideanSpace ℝ (Fin k) → Z}
    (he : Isometry e) (D : BlowDown X (e y))
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (m : ℕ) (hm : 1 ≤ (m : ℝ)) :
    (m : ℝ)^k ≤ (12 * (√(k : ℝ) + 1))^(2*n) * (m : ℝ)^(2*n) := by
  let S := (√(k : ℝ) + 1) * m
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hm
  obtain ⟨i, hi⟩ := (D.approx S (zero_lt_one.trans_le hS) (1/2) (by norm_num)).exists
  let r := D.scale i
  have hr : 0 < r := D.pos i
  let z := fun a : Fin k → Fin m => D.sample i (e (grid y a))
  have hg (a : Fin k → Fin m) : dist (e (grid y a)) (e y) ≤ S := by
    rw [he.dist_eq]
    unfold S
    rw [add_mul, one_mul]
    exact (grid_radius a).trans (le_add_of_nonneg_right (by positivity))
  have hz (a : Fin k → Fin m) : dist (z a) (D.center i) ≤ S*r := by
    apply (div_le_iff₀ hr).mp
    have hu := (abs_le.mp (hi.distortion (e (grid y a)) (e y) (hg a) (by simp; linarith))).2
    rw [he.dist_eq] at hu
    unfold z BlowDown.center r S
    linarith only [hu, grid_radius (y := y) a, hm]
  have hsep (a b : Fin k → Fin m) (hab : a ≠ b) :
      r/4 + r/4 ≤ dist (z a) (z b) := by
    have hl := (abs_le.mp (hi.distortion (e (grid y a)) (e (grid y b)) (hg a) (hg b))).1
    rw [he.dist_eq] at hl
    rw [show r/4 + r/4 = (1/2)*r by ring, ← le_div_iff₀ hr]
    unfold z r
    linarith only [hl, grid_separated (y := y) a b hab]
  have hcard := packing_bound bg hf hpos (D.center i) z (by positivity : 0 < r/4)
    (by linarith [le_mul_of_one_le_left hr.le hS]) hz hsep
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    show 3 * (S*r) / (r/4) = 12 * (√(k : ℝ) + 1) * m by unfold S; field_simp; ring,
    mul_pow] at hcard
  exact hcard

/-- Euclidean space as the entire model. -/
theorem BlowDown.grid_bound (D : BlowDown X y)
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (m : ℕ) (hm : 1 ≤ (m : ℝ)) :
    (m : ℝ)^k ≤ (12 * (√(k : ℝ) + 1))^(2*n) * (m : ℝ)^(2*n) :=
  BlowDown.grid_bound_of_isometry (y := y) isometry_id D bg hf hpos m hm

/-- The real dimension bound for an isometrically embedded Euclidean space. -/
theorem BlowDown.dimension_le_of_isometry {e : EuclideanSpace ℝ (Fin k) → Z}
    (he : Isometry e) (D : BlowDown X (e y))
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r)) :
    k ≤ 2*n := by
  by_contra! hk
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 ((12 * (√(k : ℝ) + 1))^(2*n)))
  obtain ⟨hm₁, hm₂⟩ := max_lt_iff.mp hm
  have hpow := pow_le_pow_right₀ hm₁.le (show 2*n + 1 ≤ k from hk)
  rw [pow_succ, mul_comm] at hpow
  exact hm₂.not_ge (le_of_mul_le_mul_right
    (hpow.trans (BlowDown.grid_bound_of_isometry he D bg hf hpos m hm₁.le))
    (pow_pos (zero_lt_one.trans hm₁) _))

/-- The real dimension bound needs no volume convergence theorem. -/
theorem BlowDown.dimension_le (D : BlowDown X y)
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r)) :
    k ≤ 2*n :=
  BlowDown.dimension_le_of_isometry (y := y) isometry_id D bg hf hpos

variable {p : X} {o q : Z}

/-- The dimension drop at a Euclidean regular tangent of a collapsed
limit at infinity, using quantitative volume comparison. -/
theorem euclidean_tangent_dimension_lt
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (h : ¬MaximalVolumeGrowth μ n) (hlim : AtInfinity p o) (ht : TangentAt q y)
    (hvol : k = 2*n → EuclideanVolumeLower μ n y) : k < 2*n := by
  obtain ⟨D⟩ := diagonal hlim ht
  exact dimension_lt_of_tangent (bg p) (hf p) h hlim ht (D.dimension_le bg hf hpos) hvol

/-- The same conclusion using the sequential volume convergence theorem. -/
theorem euclidean_tangent_dimension_lt_of_convergence
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (h : ¬MaximalVolumeGrowth μ n) (hlim : AtInfinity p o) (ht : TangentAt q y)
    (hvol : k = 2*n → ∀ D : BlowDown X y, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun i => volumeRatio μ n (D.center i) (D.scale i)) atTop (𝓝 c)) :
    k < 2*n := by
  obtain ⟨D⟩ := diagonal hlim ht
  exact dimension_lt_of_volume_convergence (bg p) (hf p) h hlim ht
    (D.dimension_le bg hf hpos) hvol

end KahlerRigidity.CheegerColding
