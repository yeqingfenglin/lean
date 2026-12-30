import KahlerRigidity.LiuRicci

/-!
# Pointwise polarization of holomorphic sectional curvature

Use the even part of the holomorphic sectional numerator along the two
directions v and Jv. The first Bianchi identity then recovers the
bisectional form. Two quadratic polarizations recover the whole tensor.
No sign condition or global hypothesis is needed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open PoincareMT
open scoped Manifold ContDiff Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    {g : RiemannianMetric n X} {D : LeviCivitaData g}
    (K : ParallelComplexStructure D) (p : X)

local notation "T" => TangentSpace (𝓡 n) p
local notation "R" => D.curvatureTensor p
local notation "J" => K.J p

private theorem cyclic_four (a b c d : T) :
    R a b c d + R b c a d + R c a b d = 0 := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p
  have hv : D.curvature p a b c + D.curvature p b c a + D.curvature p c a b = 0 :=
    D.curvatureOnFields_bianchi e.open_baseSet _ _ _
      (LeviCivitaData.contMDiffOn_extend_baseSet p a)
      (LeviCivitaData.contMDiffOn_extend_baseSet p b)
      (LeviCivitaData.contMDiffOn_extend_baseSet p c)
      (FiberBundle.mem_baseSet_trivializationAt _ _ p)
  rw [D.curvatureTensor_swap_last p a, D.curvatureTensor_swap_last p b,
    D.curvatureTensor_swap_last p c, ← neg_add, ← neg_add, neg_eq_zero]
  unfold LeviCivitaData.curvatureTensor
  simpa only [map_add, add_apply, map_zero, zero_apply] using
    congrArg (fun w => g.inner p w d) hv

private theorem interchange (a b c d : T) : R a b c d = R c d a b := by
  have h₁ := cyclic_four (D := D) p a b c d
  have h₂ := cyclic_four (D := D) p b c d a
  have h₃ := cyclic_four (D := D) p c d a b
  have h₄ := cyclic_four (D := D) p d a b c
  rw [D.curvatureTensor_swap_first p c a, D.curvatureTensor_swap_last p a c] at h₁
  rw [D.curvatureTensor_swap_last p b c, D.curvatureTensor_swap_first p d b,
    D.curvatureTensor_swap_last p b d] at h₂
  rw [D.curvatureTensor_swap_last p c d] at h₂
  rw [D.curvatureTensor_swap_last p d a, D.curvatureTensor_swap_last p a b] at h₄
  linarith

theorem swap_J_last (a b u v : T) : R a b u (J v) = R a b v (J u) := by
  rw [D.curvatureTensor_swap_last p a b u]
  unfold LeviCivitaData.curvatureTensor
  rw [K.curvature_J, K.skew]

theorem swap_J_first (a b u v : T) : R a (J b) u v = R b (J a) u v := by
  rw [interchange (D := D) p a, interchange (D := D) p b, K.swap_J_last]

theorem rotate_pair (a b u v : T) : R a b (J u) (J v) = R a b u v := by
  unfold LeviCivitaData.curvatureTensor
  rw [K.curvature_J, K.isometry]

/-- The even mixed coefficient of the diagonal quartic. -/
theorem holomorphic_even_part (u v : T) :
    let H := fun w : T => R w (J w) w (J w)
    H (u + v) + H (u + (-1 : ℝ) • v) =
      2 * H u + 2 * H v + 4 * R u (J u) v (J v) + 8 * R u (J v) u (J v) := by
  simp only [map_add, map_smul, D.curvatureTensor_add_first, D.curvatureTensor_add_second,
    D.curvatureTensor_add_third, D.curvatureTensor_add_last, D.curvatureTensor_smul_first,
    D.curvatureTensor_smul_second, D.curvatureTensor_smul_third, D.curvatureTensor_smul_last]
  simp only [K.swap_J_first p v u, K.swap_J_last p _ _ v u,
    interchange (D := D) p v (J v) u (J u)]
  ring

private theorem rotate_mixed (u v : T) : R u (J (J v)) u (J (J v)) = R u v u v := by
  rw [K.sq, ← neg_one_smul ℝ v, D.curvatureTensor_smul_second, D.curvatureTensor_smul_last]
  ring

/-- Polarization identity for a Kähler curvature tensor in real coordinates. -/
theorem holomorphic_polarization (u v : T) :
    let H := fun w : T => R w (J w) w (J w)
    16 * R u (J u) v (J v) =
      H (u + v) + H (u + (-1 : ℝ) • v) +
      H (u + J v) + H (u + (-1 : ℝ) • J v) - 4 * H u - 4 * H v := by
  have h₁ := K.holomorphic_even_part p u v
  have h₂ := K.holomorphic_even_part p u (J v)
  dsimp only at h₁ h₂ ⊢
  rw [K.rotate_pair p (J v) (J (J v)) v (J v), interchange (D := D) p (J v),
    K.rotate_pair p v (J v) v (J v), K.rotate_pair p u (J u) v (J v), K.rotate_mixed] at h₂
  have h₃ := K.bisectional_eq_sum p u v
  rw [D.curvatureTensor_swap_first p (J u), D.curvatureTensor_swap_last p v (J u) (J u),
    neg_neg, K.swap_J_first p v u, K.swap_J_last p u (J v) v u] at h₃
  linarith only [h₁, h₂, h₃]

theorem bisectional_zero_of_holomorphic_sectional_zero
    (h : ∀ u : T, D.sectionalCurvature p u (J u) = 0) (u v : T) :
    R u (J u) v (J v) = 0 := by
  have hz (w : T) : R w (J w) w (J w) = 0 := by
    by_cases hw : w = 0
    · subst w
      rw [map_zero, D.curvatureTensor_zero_first]
    have hperp : g.inner p w (J w) = 0 := by
      have hs := K.skew p w w
      rw [g.symm p (J w)] at hs
      linarith
    have hs := h w
    unfold LeviCivitaData.sectionalCurvature at hs
    rw [hperp, K.isometry, zero_pow (by decide : 2 ≠ 0), sub_zero] at hs
    exact (div_eq_zero_iff.mp hs).resolve_right
      (mul_ne_zero (g.pos p w hw).ne' (g.pos p w hw).ne')
  have hp := K.holomorphic_polarization p u v
  simp only [hz] at hp
  linarith

/-- At any point where every holomorphic sectional curvature vanishes,
the entire real curvature tensor vanishes. -/
theorem curvatureTensor_zero_of_holomorphic_sectional_zero
    (h : ∀ u : T, D.sectionalCurvature p u (J u) = 0) (u v w z : T) :
    R u v w z = 0 := by
  have hb := K.bisectional_zero_of_holomorphic_sectional_zero p h
  have h₁ (a b d : T) : R a (J b) d (J d) = 0 := by
    have hs := hb (a + b) d
    rw [map_add, D.curvatureTensor_add_first, D.curvatureTensor_add_second,
      D.curvatureTensor_add_second, K.swap_J_first p b a, hb, hb] at hs
    linarith
  have h₂ (a b d e : T) : R a (J b) d (J e) = 0 := by
    have hs := h₁ a b (d + e)
    rw [map_add, D.curvatureTensor_add_third, D.curvatureTensor_add_last,
      D.curvatureTensor_add_last, K.swap_J_last p a (J b) e d, h₁, h₁] at hs
    linarith
  have hs := h₂ u (J v) w (J z)
  rw [K.sq, K.sq, ← neg_one_smul ℝ v, ← neg_one_smul ℝ z, D.curvatureTensor_smul_second,
    D.curvatureTensor_smul_last] at hs
  linarith

end KahlerRigidity.Liu.ParallelComplexStructure
