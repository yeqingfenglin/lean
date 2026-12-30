import KahlerRigidity.ContactBianchiSecond
import KahlerRigidity.ContactBianchiNull

/-!
# Contact inequality from the second Bianchi identity

We exchange the two complex lines in the second covariant derivative.
The four commutators measure the failure of the exchange to preserve
the trace. At a null holomorphic sectional direction their sum is sixteen
times the squared length of the transverse Jacobi operator applied to
the unit direction.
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
local notation "S" => ddR D x

/-- Simultaneous rotation of the first pair preserves the curvature operator. -/
theorem contact_curvature_rotate (u w v : T x) : A (J u) (J w) v = A u w v := by
  apply (g.inner_isInvertible x).injective
  ext z
  change R (J u) (J w) z v = R u w z v
  rw [D.curvatureTensor_pair_swap,K.rotate_pair,D.curvatureTensor_pair_swap]

private theorem contact_curvature_skew (u w v : T x) : A (J u) w v = -A u (J w) v := by
  apply (g.inner_isInvertible x).injective
  ext z
  rw [map_neg]
  change R (J u) w z v = -R u (J w) z v
  rw [D.curvatureTensor_swap_first,K.swap_J_first]

/-- At a null direction, polarization determines the curvature action
on the first slot, while the second slot contributes zero. -/
theorem contact_commutator (hb : K.NonnegativeBisectional)
    {u : T x} (hu : R u (J u) u (J u) = 0) (a b v : T x) :
    S a b u v u (J u) - S b a u v u (J u) =
      4 * g.inner x (A u v u) (J (A a b u)) := by
  have hz (w : T x) : R u w u (J u) = 0 := by
    rw [D.curvatureTensor_pair_swap, D.curvatureTensor_swap_last x u (J u) u w]
    unfold curvatureTensor
    rw [K.null_curvature_action x hb hu, map_zero, zero_apply, neg_zero]
  have h₁ (q : T x) : R q v u (J u) = -2 * g.inner x (A u v u) (J q) := by
    rw [D.curvatureTensor_pair_swap]
    have h := K.null_sectional_polarization x hb hu q (J v)
    rw [K.sq, ← neg_one_smul ℝ v,D.curvatureTensor_smul_last,
      D.curvatureTensor_pair_swap x u q u (J v), D.curvatureTensor_swap_last x u (J v) u q] at h
    unfold curvatureTensor at h ⊢
    rw [K.null_jacobi_complex x hb hu, K.skew] at h
    linarith only [h]
  rw [ddR_commutator, h₁, hz, K.curvature_J, K.swap_J_last x u v (A a b u),
    D.curvatureTensor_swap_last x u v u (J (A a b u))]
  unfold curvatureTensor
  ring

private theorem contact_diff (a u w y : T x) :
    S a u w (J w) y (J y) =
      S a w u (J w) y (J y) - S a (J w) u w y (J y) := by
  have h := ddR_bianchi D x a u w (J w) y (J y)
  rw [ddR_skew_first D x a w (J w) u] at h
  linarith only [h]

/-- The difference of the two transverse traces is a sum of squares. -/
theorem contact_bianchi_identity (hb : K.NonnegativeBisectional)
    (u w : T x) (hu : R u (J u) u (J u) = 0) :
    S u u u (J u) w (J w) + S (J u) (J u) u (J u) w (J w) -
      S w w u (J u) u (J u) - S (J w) (J w) u (J u) u (J u) =
      16 * g.inner x (A u w u) (A u w u) := by
  rw [ddR_pair_swap D x u u, ddR_pair_swap D x (J u) (J u)]
  have h₁ := K.contact_diff x u u w u
  have h₂ := K.contact_diff x (J u) (J u) w u
  rw [K.ddR_rotate_first, ddR_skew_first D x (J u) (J w) (J u) w,
    K.ddR_swap_J_first x (J u) (J w) w u] at h₂
  have h₃ := K.contact_diff x w w u u
  rw [K.ddR_swap_J_first x w u w u,ddR_skew_first D x w (J u) w u] at h₃
  have h₄ := K.contact_diff x (J w) (J w) u u
  rw [K.ddR_rotate_first,ddR_skew_first D x (J w) u w u,
    ddR_skew_first D x (J w) (J u) (J w) u] at h₄
  have c₁ := K.contact_commutator x hb hu u w (J w)
  have c₂ := K.contact_commutator x hb hu u (J w) w
  have c₃ := K.contact_commutator x hb hu (J u) w w
  have c₄ := K.contact_commutator x hb hu (J u) (J w) (J w)
  rw [K.null_jacobi_complex x hb hu, K.isometry] at c₁
  rw [K.null_jacobi_complex x hb hu, K.sq,map_neg] at c₂
  rw [K.contact_curvature_skew,K.null_jacobi_complex x hb hu,map_neg,K.sq,neg_neg] at c₃
  rw [K.contact_curvature_rotate,K.null_jacobi_complex x hb hu,K.isometry] at c₄
  linarith only [h₁,h₂,h₃,h₄,c₁,c₂,c₃,c₄]

private theorem contact_cauchy (v w : T x) (hw : g.inner x w w = 1) :
    (g.inner x v w)^2 ≤ g.inner x v v := by
  have h (z : T x) : 0 ≤ g.inner x z z := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (g.pos x z hz).le
  have h' := h (v - g.inner x v w • w)
  simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,g.symm x w v,hw] at h'
  linarith only [h']

variable {x}

/-- The second Bianchi bound at a zero of the holomorphic sectional curvature. -/
theorem contact_bianchi (hb : K.NonnegativeBisectional) (x : X)
    (u w : T x) (hu : D.curvatureTensor x u (K.J x u) u (K.J x u) = 0)
    (hw : g.inner x w w = 1) :
    2 * (D.curvatureTensor x u (K.J x u) w (K.J x w))^2 ≤
      ddR D x u u u (K.J x u) w (K.J x w) +
      ddR D x (K.J x u) (K.J x u) u (K.J x u) w (K.J x w) -
      ddR D x w w u (K.J x u) u (K.J x u) -
      ddR D x (K.J x w) (K.J x w) u (K.J x u) u (K.J x u) := by
  rw [K.contact_bianchi_identity x hb u w hu, ← K.null_sectional_eq x hb hu,
    D.curvatureTensor_swap_last x u w u w]
  unfold curvatureTensor
  nlinarith only [contact_cauchy x (D.curvature x u w u) w hw,
    sq_nonneg (g.inner x (D.curvature x u w u) w)]

end KahlerRigidity.Liu.ParallelComplexStructure
