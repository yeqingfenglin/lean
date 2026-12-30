import KahlerRigidity.FiniteCoordinatesAlgebra

/-!
# Proper projection off one divisor

The square of each generator is a linear combination of the generators
after inverting the common denominator. On any compact set avoiding that
denominator the coefficient sums are uniformly bounded. This bounds the
whole joint value set over the compact set, including its closure.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter Set
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.CheegerColding

variable {n k d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ,E)

namespace GrowthFieldGenerators

variable (B : GrowthFieldGenerators n d p)

open MvPolynomial

private theorem norm_of_squares (v : Fin k → ℂ) (a : Fin k → Fin k → ℂ)
    (h : ∀ i, v i * v i = ∑ j, a i j * v j) :
    ‖v‖ ≤ ∑ i, ∑ j, ‖a i j‖ := by
  let L := ∑ i, ∑ j, ‖a i j‖
  have hL : 0 ≤ L := by unfold L; positivity
  have hpos := mul_nonneg hL (norm_nonneg v)
  have hsq (i) : ‖v i‖^2 ≤ L * ‖v‖ := by
    rw [pow_two,← norm_mul,h i]
    refine (norm_sum_le _ _).trans ?_
    have hle : ∑ j, ‖a i j‖ ≤ L := Finset.single_le_sum
      (f := fun i => ∑ j, ‖a i j‖) (fun _ _ => by positivity) (Finset.mem_univ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
  have hle : ‖v‖ ≤ Real.sqrt (L * ‖v‖) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
      (Real.le_sqrt (norm_nonneg _) hpos).mpr (hsq i)
  have h' := (Real.le_sqrt (norm_nonneg _) hpos).mp hle
  change ‖v‖ ≤ L
  nlinarith [norm_nonneg v]

omit [IsManifold Iₙ 1 X] in
theorem proper_off_divisor {K : Set E} (hk : IsCompact K)
    (hs : ∀ z ∈ K, eval z B.divisor ≠ 0) :
    IsCompact (B.projection ⁻¹' K) := by
  let Q := B.denominator (B.b+B.b)
  have hQ (z) (hz : z ∈ K) : eval z Q ≠ 0 := by
    have h := hs z hz
    rw [divisor,map_mul] at h
    exact right_ne_zero_of_mul h
  choose P hP using fun t => B.hull_product t t
  let a (z : E) (t i : Fin B.k) := eval z (P t i) / eval z Q
  let L (z : E) := ∑ t, ∑ i, ‖a z t i‖
  have hc : ContinuousOn L K := by
    refine continuousOn_finsetSum _ fun t _ => continuousOn_finsetSum _ fun i _ => ?_
    exact ((MvPolynomial.continuous_eval _).continuousOn.div (MvPolynomial.continuous_eval Q).continuousOn hQ).norm
  obtain ⟨M,hM⟩ := hk.bddAbove_image hc
  have hbound (x : B.hull) (hx : B.projection x ∈ K) : ‖x.val.2‖ ≤ M := by
    have hv (t) : x.val.2 t * x.val.2 t =
        ∑ i, a (B.projection x) t i * x.val.2 i := by
      apply mul_left_cancel₀ (hQ _ hx)
      rw [Finset.mul_sum,hP t x]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold a
      rw [← mul_assoc,mul_div_cancel₀ _ (hQ _ hx)]
    exact (norm_of_squares x.val.2 (a (B.projection x)) hv).trans
      (hM (mem_image_of_mem L hx))
  have he : Topology.IsClosedEmbedding (Subtype.val : B.hull → _) :=
    isClosed_closure.isClosedEmbedding_subtypeVal
  apply (he.isCompact_preimage (hk.prod (isCompact_closedBall (0 : Fin B.k → ℂ) M))).of_isClosed_subset
    (hk.isClosed.preimage B.projection_continuous)
  intro x hx
  exact ⟨hx,by simpa only [Metric.mem_closedBall,dist_zero_right] using hbound x hx⟩

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
