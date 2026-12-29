/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Distance/LipschitzApproximation.lean.
Both the approximation error and the derivative loss can be chosen freely.
-/
import CheegerColding.SharpLocalSmoothing
import PoincareLib.Geometry.Riemannian.Distance.LipschitzApproximation

/-! # Smooth Lipschitz approximations to distances with prescribed losses -/

set_option autoImplicit false

open PoincareMT
open scoped Manifold ContDiff Bundle BigOperators NNReal Topology

namespace CheegerColding

private theorem sum_geometric_encode_le_two {ι : Type*} [Encodable ι] (s : Finset ι) :
    ∑ i ∈ s, (1 / (2 : ℝ)) ^ Encodable.encode i ≤ 2 := by
  classical
  have h := (summable_geometric_two.sum_le_tsum
    (s.map ⟨Encodable.encode, Encodable.encode_injective⟩) (fun _ _ ↦ by positivity)).trans_eq
      tsum_geometric_two
  simpa only [Finset.sum_map, Function.Embedding.coeFn_mk] using h

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- Construct a global approximation from local approximations and a countable
smooth partition. The derivative terms from the partition receive a summable
error allowance, chosen explicitly from the bounds on its derivatives. -/
theorem sharp_partition {ι : Type*} [Countable ι]
    (g : RiemannianMetric n M) (r : M → ℝ) {L δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (ρ : SmoothPartitionOfUnity ι (𝓡 n) M)
    (B : ι → ℝ) (hBnonneg : ∀ i, 0 ≤ B i)
    (hB : ∀ i x v, |mvfderiv (𝓡 n) (ρ i) x v| ≤ B i * g.tangentNorm x v)
    (hlocal : ∀ i (ε : ℝ), 0 < ε → ∃ f : M → ℝ,
      (∀ x ∈ tsupport (ρ i), ContMDiffAt (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f x) ∧
      (∀ x ∈ tsupport (ρ i), |f x - r x| ≤ ε) ∧
      (∀ x ∈ tsupport (ρ i), ∀ v,
        |mvfderiv (𝓡 n) f x v| ≤ L * g.tangentNorm x v)) :
    ∃ u : M → ℝ, ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞ u ∧
      (∀ x, |u x - r x| ≤ η) ∧
      (∀ x v, |mvfderiv (𝓡 n) u x v| ≤ (L + δ) * g.tangentNorm x v) := by
  classical
  let : Encodable ι := Encodable.ofCountable ι
  let ε : ι → ℝ := fun i ↦ min η (δ * (1 / 2 : ℝ) ^ Encodable.encode i / (2 * (B i + 1)))
  have hεpos : ∀ i, 0 < ε i := by
    intro i
    dsimp [ε]
    exact lt_min hη (div_pos (by positivity) (by have := hBnonneg i; positivity))
  choose f hsmooth herr hgrad using (fun i ↦ hlocal i (ε i) (hεpos i))
  refine ⟨fun x ↦ ∑ᶠ i, ρ i x * f i x, ?_, ?_, ?_⟩
  · simpa only [smul_eq_mul] using ρ.contMDiff_finsum_smul hsmooth
  · intro x
    apply Poincare.abs_partition_mul_sub_le ρ f x (r x) η
    intro i hi
    exact (herr i x hi).trans (min_le_left _ _)
  · intro x v
    have hN : 0 ≤ g.tangentNorm x v := Real.sqrt_nonneg _
    apply (Poincare.abs_mvfderiv_partition_mul_le ρ f x v (r x) L
      (g.tangentNorm x v)
      (fun i hi ↦ (hsmooth i x hi).mdifferentiableAt (by simp))
      (fun i hi ↦ hgrad i x hi v)).trans
    have heach : ∀ i ∈ ρ.fintsupport x,
        |f i x - r x| * |mvfderiv (𝓡 n) (ρ i) x v| ≤
          (δ * (1 / 2 : ℝ) ^ Encodable.encode i / 2) * g.tangentNorm x v := by
      intro i hi
      have hbudget : ε i * B i ≤ δ * (1 / 2 : ℝ) ^ Encodable.encode i / 2 := by
        have hle := min_le_right η
          (δ * (1 / 2 : ℝ) ^ Encodable.encode i / (2 * (B i + 1)))
        have hden : 0 < 2 * (B i + 1) := by have := hBnonneg i; positivity
        have hmul := (le_div_iff₀ hden).mp hle
        change ε i * (2 * (B i + 1)) ≤ δ * (1 / 2 : ℝ) ^ Encodable.encode i at hmul
        have := hεpos i
        nlinarith
      calc
        |f i x - r x| * |mvfderiv (𝓡 n) (ρ i) x v|
          ≤ ε i * (B i * g.tangentNorm x v) :=
            mul_le_mul (herr i x ((ρ.mem_fintsupport_iff x i).mp hi)) (hB i x v)
              (abs_nonneg _) (hεpos i).le
        _ ≤ (δ * (1 / 2 : ℝ) ^ Encodable.encode i / 2) * g.tangentNorm x v := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hbudget hN
    have hsum := Finset.sum_le_sum heach
    rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum] at hsum
    have hgeom := sum_geometric_encode_le_two (ρ.fintsupport x)
    have htotal := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom hδ.le) (by norm_num : (0 : ℝ) ≤ 2)) hN
    linarith only [hsum,htotal]

/-- Construct the partition and all its derivative bounds from local smooth
approximations. Compact support makes each error allowance a finite choice. -/
theorem sharp_local_to_global [T2Space M] [SigmaCompactSpace M]
    (g : RiemannianMetric n M) (r : M → ℝ) {L δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hlocal : ∀ p : M, ∃ U : Set M, U ∈ 𝓝 p ∧ ∀ ε : ℝ, 0 < ε → ∃ f : M → ℝ,
      (∀ x ∈ U, ContMDiffAt (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f x) ∧
      (∀ x ∈ U, |f x - r x| ≤ ε) ∧
      (∀ x ∈ U, ∀ v,
        |mvfderiv (𝓡 n) f x v| ≤ L * g.tangentNorm x v)) :
    ∃ u : M → ℝ, ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞ u ∧
      (∀ x, |u x - r x| ≤ η) ∧
      (∀ x v, |mvfderiv (𝓡 n) u x v| ≤ (L + δ) * g.tangentNorm x v) := by
  classical
  choose U hU hf using hlocal
  obtain ⟨ι, fs, hfs⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 n)
    isClosed_univ (fun p _ ↦ hU p)
  let : Encodable ι := fs.locallyFinite.encodable (fun i ↦ (fs i).nonempty_support)
  let ρ := fs.toSmoothPartitionOfUnity
  have hc (i : ι) : HasCompactSupport (ρ i) :=
    (fs i).hasCompactSupport.mono (fs.support_toSmoothPartitionOfUnity_subset i)
  choose B hB hBd using fun i ↦
    g.exists_metric_derivative_bound_of_hasCompactSupport (ρ i).contMDiff (hc i)
  apply sharp_partition g r hδ hη ρ B hB hBd
  intro i ε hε
  obtain ⟨f, hsm, he, hd⟩ := hf (fs.c i) ε hε
  have hs : tsupport (ρ i) ⊆ U (fs.c i) := hfs.toSmoothPartitionOfUnity i
  exact ⟨f, fun x hx ↦ hsm x (hs hx), fun x hx ↦ he x (hs hx),
    fun x hx ↦ hd x (hs hx)⟩

theorem sharp_distance_approx [T3Space M] [PreconnectedSpace M]
    (g : RiemannianMetric n M) (O : M) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ u : M → ℝ, ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞ u ∧
      (∀ x, |u x - (g.edist O x).toReal| ≤ η) ∧
      (∀ x v, |mvfderiv (𝓡 n) u x v| ≤ (1 + δ) * g.tangentNorm x v) := by
  let _ : SecondCountableTopology M := g.secondCountableTopology
  let _ : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let c : ℝ≥0 := ⟨Real.sqrt (1 + δ/2), Real.sqrt_nonneg _⟩
  have hc : 1 < (c : ℝ) := by
    change 1 < Real.sqrt (1 + δ/2)
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + δ/2),Real.sqrt_nonneg (1 + δ/2)]
  have he : 1 + δ = (c : ℝ) * c + δ/2 := by
    rw [← sq,show (c : ℝ)^2 = 1 + δ/2 from Real.sq_sqrt (by positivity)]
    ring
  rw [he]
  exact sharp_local_to_global g _ (half_pos hδ) hη (sharp_local_distance_approx hc g O)

end CheegerColding
