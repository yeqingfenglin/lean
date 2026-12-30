import KahlerRigidity.HolomorphicPolarization
import PoincareLib.Geometry.Riemannian.Curvature.IntrinsicCalculus

/-!
# The Jacobi operator at a holomorphic sectional null direction

Nonnegative bisectional curvature applied to the two vectors `t u + w`
and `t u - w` bounds the sectional numerator in the rotated plane by
half of the bisectional curvature. Rotation and the first Bianchi identity
give equality. Polarization makes the corresponding Jacobi operator
complex linear.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "T" => TangentSpace (𝓡 n)
local notation "I₀" => 𝓡 n

variable (x : X)

local notation "J" => K.J x
local notation "R" => D.curvatureTensor x
local notation "A" => D.curvature x

private theorem nonneg_quadratic_coeff {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ a * t^2 + b) : 0 ≤ a := by
  by_contra! ha
  have hp : 0 ≤ (b+1)/(-a) := div_nonneg (by linarith) (by linarith)
  have hh := h (Real.sqrt ((b+1)/(-a)))
  rw [Real.sq_sqrt hp] at hh
  have he : a * ((b+1)/(-a)) = -(b+1) := by
    rw [div_neg,mul_neg,mul_div_cancel₀ _ ha.ne]
  linarith

private theorem vanishing_linear_coeff {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a * t + b) : a = 0 := by
  by_contra ha
  have hh := h (-(b+1)/a)
  rw [mul_div_cancel₀ _ ha] at hh
  linarith

/-- The bisectional form in the null direction annihilates its own
complex line. -/
theorem null_curvature_action (hb : K.NonnegativeBisectional)
    {u : T x} (hu : R u (J u) u (J u) = 0) : A u (J u) u = 0 := by
  have hz : A u (J u) (J u) = 0 := by
    apply (g.inner_isInvertible x).injective
    ext v
    rw [map_zero, zero_apply]
    change R u (J u) v (J u) = 0
    suffices h : 2 * R u (J u) v (J u) = 0 by linarith
    apply vanishing_linear_coeff (b := R u (J u) v (J v))
    intro t
    have h := hb x u (t • u + v)
    simp only [map_add,map_smul,D.curvatureTensor_add_third,D.curvatureTensor_add_last,
      D.curvatureTensor_smul_third,D.curvatureTensor_smul_last,hu,K.swap_J_last x _ _ u v] at h
    linarith
  rw [K.curvature_J] at hz
  have ht := congrArg (K.J x) hz
  rwa [K.sq,map_zero,neg_eq_zero] at ht

/-- The leading term of the bisectional form on symmetric perturbations
of the null direction is nonnegative. -/
theorem null_rotated_le (hb : K.NonnegativeBisectional)
    {u : T x} (hu : R u (J u) u (J u) = 0) (w : T x) :
    2 * R u (J w) u (J w) ≤ R u (J u) w (J w) := by
  have h := nonneg_quadratic_coeff (a := 2 * R u (J u) w (J w) - 4 * R u (J w) u (J w))
    (hb x w w) (by
      intro t
      have hp := hb x (t • u + w) (t • u + (-1 : ℝ) • w)
      simp only [map_add,map_smul,D.curvatureTensor_add_first,D.curvatureTensor_add_second,
        D.curvatureTensor_add_third,D.curvatureTensor_add_last,D.curvatureTensor_smul_first,
        D.curvatureTensor_smul_second,D.curvatureTensor_smul_third,D.curvatureTensor_smul_last,
        hu] at hp
      simp only [K.swap_J_first x w u,K.swap_J_last x _ _ w u,
        D.curvatureTensor_pair_swap x w (J w) u (J u),
        D.curvatureTensor_pair_swap x u (J w) u (J u),
        D.curvatureTensor_pair_swap x w (J w) u (J w)] at hp
      linarith only [hp])
  linarith

/-- In a null direction each of the two real sectional terms is exactly
half the holomorphic bisectional curvature. -/
theorem null_sectional_eq (hb : K.NonnegativeBisectional)
    {u : T x} (hu : R u (J u) u (J u) = 0) (w : T x) :
    2 * R u w u w = R u (J u) w (J w) := by
  have ha := K.null_rotated_le x hb hu w
  have hb' := K.null_rotated_le x hb hu (J w)
  rw [K.rotate_pair, K.sq, ← neg_one_smul ℝ w, D.curvatureTensor_smul_second,
    D.curvatureTensor_smul_last] at hb'
  have h := K.bisectional_eq_sum x u w
  rw [D.curvatureTensor_swap_first x (J u), D.curvatureTensor_swap_last x w (J u) (J u),
    neg_neg, K.swap_J_first x w u, K.swap_J_last x u (J w) w u] at h
  linarith only [h,ha,hb']

/-- Polarization in the transverse vector. -/
theorem null_sectional_polarization (hb : K.NonnegativeBisectional)
    {u : T x} (hu : R u (J u) u (J u) = 0) (v w : T x) :
    2 * R u v u w = R u (J u) v (J w) := by
  have h := K.null_sectional_eq x hb hu (v+w)
  simp only [map_add, D.curvatureTensor_add_second, D.curvatureTensor_add_last,
    D.curvatureTensor_add_third, D.curvatureTensor_pair_swap x u w u v,
    K.swap_J_last x _ _ w v] at h
  linarith only [h, K.null_sectional_eq x hb hu v, K.null_sectional_eq x hb hu w]

/-- The Jacobi operator of a null holomorphic direction commutes with J. -/
theorem null_jacobi_complex (hb : K.NonnegativeBisectional)
    {u : T x} (hu : R u (J u) u (J u) = 0) (w : T x) :
    A u (J w) u = J (A u w u) := by
  apply (g.inner_isInvertible x).injective
  ext v
  rw [K.skew]
  change R u (J w) v u = - R u w (J v) u
  rw [D.curvatureTensor_swap_last x u (J w) v u,
    D.curvatureTensor_swap_last x u w (J v) u]
  have h := K.null_sectional_polarization x hb hu w (J v)
  rw [K.sq, ← neg_one_smul ℝ v, D.curvatureTensor_smul_last] at h
  have h' := K.null_sectional_polarization x hb hu (J w) v
  rw [K.rotate_pair] at h'
  linarith only [h,h']

end KahlerRigidity.Liu.ParallelComplexStructure
