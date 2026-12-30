import KahlerRigidity.HolomorphicPolarization

/-!
# Real polarization and the curvature correction for tangent-valued forms

The fourth moment inequality below uses only paired points x+v and x-v.
At each step two extra copies of the nonnegative diagonal term give
the three pairings of a fourth moment. No integral on a sphere is needed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

private theorem quartic_average {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : E → ℝ) (C : E → E → ℝ)
    (hn : ∀ x, 0 ≤ Q x) (hz : Q 0 = 0) (hc : ∀ x, C x 0 + C 0 x = 0)
    (hd : ∀ x, C x x = 3 * Q x)
    (hQ : ∀ x y, Q (x+y) + Q (x+(-1:ℝ) • y) =
      2 * Q x + 2 * Q y + 2 * (C x y + C y x))
    (hC : ∀ x y z, C (x+y) z + C z (x+y) + (C (x+(-1:ℝ) • y) z + C z (x+(-1:ℝ) • y)) =
      2 * (C x z + C z x) + 2 * (C y z + C z y))
    (e : ι → E) (s : Finset ι) : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, C (e i) (e j) := by
  classical
  let L := fun x y => C x y + C y x
  have ht (s : Finset ι) (x : E) :
      0 ≤ Q x + (∑ i ∈ s, L x (e i)) + ∑ i ∈ s, ∑ j ∈ s, C (e i) (e j) := by
    induction s using Finset.induction_on generalizing x with
    | empty => simpa using hn x
    | @insert i s hi ih =>
      have ha := add_nonneg (ih (x + e i)) (ih (x + (-1:ℝ) • e i))
      have hL : (∑ j ∈ s, L (x + e i) (e j)) +
          (∑ j ∈ s, L (x + (-1:ℝ) • e i) (e j)) =
          2 * (∑ j ∈ s, L x (e j)) + 2 * (∑ j ∈ s, L (e i) (e j)) := by
        rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => hC _ _ _
      have hL' : (∑ j ∈ s, L (e i) (e j)) =
          (∑ j ∈ s, C (e i) (e j)) + ∑ j ∈ s, C (e j) (e i) := Finset.sum_add_distrib
      simp only [Finset.sum_insert hi,Finset.sum_add_distrib,hd]
      have he : L x (e i) = C x (e i) + C (e i) x := rfl
      linarith only [ha,hL,hL',hQ x (e i),hn (e i),he]
  have hl (i : ι) : L 0 (e i) = 0 := (add_comm _ _).trans (hc (e i))
  simpa only [hz,hl,Finset.sum_const_zero,zero_add] using ht s 0

def curvaturePair (x : X) (L : TX x →ₗ[ℝ] TX x) (a b : TX x) : ℝ :=
  D.curvatureTensor x (L a) (K.J x (L a)) b (K.J x b) +
    2 * D.curvatureTensor x (L a) (K.J x (L b)) a (K.J x b)

theorem curvaturePair_nonneg (hb : K.NonnegativeBisectional) (x : X)
    (L : TX x →ₗ[ℝ] TX x) {ι : Type*} (e : ι → TX x) (s : Finset ι) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, curvaturePair K x L (e i) (e j) := by
  let Q := fun a => D.curvatureTensor x (L a) (K.J x (L a)) a (K.J x a)
  apply quartic_average Q _ (fun a => hb x (L a) a) _ _ _ _ _ e s
  · simp [Q,D.curvatureTensor_zero_first]
  · intro a
    simp only [curvaturePair,map_zero,D.curvatureTensor_zero_first,
      D.curvatureTensor_zero_last,zero_add]
    rw [D.curvatureTensor_swap_last x (L a) 0 a 0]
    simp [LeviCivitaData.curvatureTensor]
  · intro a
    unfold curvaturePair Q
    ring
  · intro a b
    simp only [Q,curvaturePair,map_add,map_smul,D.curvatureTensor_add_first,
      D.curvatureTensor_add_second,D.curvatureTensor_add_third,D.curvatureTensor_add_last,
      D.curvatureTensor_smul_first,D.curvatureTensor_smul_second,
      D.curvatureTensor_smul_third,D.curvatureTensor_smul_last]
    simp only [K.swap_J_first x (L b) (L a),K.swap_J_last x _ _ b a]
    ring
  · intro a b c
    simp only [curvaturePair,map_add,map_smul,D.curvatureTensor_add_first,
      D.curvatureTensor_add_second,D.curvatureTensor_add_third,D.curvatureTensor_add_last,
      D.curvatureTensor_smul_first,D.curvatureTensor_smul_second,
      D.curvatureTensor_smul_third,D.curvatureTensor_smul_last]
    ring

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
