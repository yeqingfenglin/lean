import KahlerRigidity.VectorBochnerAverage
import KahlerRigidity.VectorBochnerTranspose

/-!
# Nonnegativity of the curvature correction

Transpose the antiholomorphic differential to move the two contracted
output indices into the first curvature pair. The Ricci term supplies
the diagonal part of the fourth moment inequality.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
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

open private interchange from KahlerRigidity.HolomorphicPolarization

def curvatureEnergy (V : TM) (x : X) : ℝ :=
  let U := dbar K V x
  let e := g.orthonormalBasis x
  ∑ i, ∑ j, (g.inner x (D.curvature x (e i) (e j) (U (e i))) (U (e j)) -
    g.inner x (U (D.curvature x (e i) (e j) (e i))) (U (e j)))

theorem transfer_curvature (x : X) (U : TX x →L[ℝ] TX x) :
    let e := g.orthonormalBasis x
    let L := transpose g x U
    (∑ i, ∑ j, D.curvatureTensor x (e i) (e j) (U (e j)) (U (e i))) =
      ∑ i, ∑ j, D.curvatureTensor x (L (e i)) (L (e j)) (e j) (e i) := by
  intro e L
  let F (v : TX x) : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => D.curvatureTensor x a v (U v) b)
      (fun _ _ _ => D.curvatureTensor_add_first ..)
      (fun _ _ _ => D.curvatureTensor_smul_first ..)
      (fun _ _ _ => D.curvatureTensor_add_last ..)
      (fun _ _ _ => D.curvatureTensor_smul_last ..)
  let G (v : TX x) : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => D.curvatureTensor x (L v) a b v)
      (fun _ _ _ => D.curvatureTensor_add_second ..)
      (fun _ _ _ => D.curvatureTensor_smul_second ..)
      (fun _ _ _ => D.curvatureTensor_add_third ..)
      (fun _ _ _ => D.curvatureTensor_smul_third ..)
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => transfer_trace g x U (F (e j))) ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => transfer_trace g x U (G (e i))

theorem transfer_ricci (x : X) (U : TX x →L[ℝ] TX x) :
    let e := g.orthonormalBasis x
    let L := transpose g x U
    (-(∑ i, ∑ j, g.inner x (U (D.curvature x (e i) (e j) (e i))) (U (e j)))) =
      ∑ j, D.ricci x (L (e j)) (L (e j)) := by
  intro e L
  let F (v : TX x) : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => D.curvatureTensor x v a v (L b))
      (fun _ _ _ => D.curvatureTensor_add_second ..)
      (fun _ _ _ => D.curvatureTensor_smul_second ..)
      (by intros; rw [map_add,D.curvatureTensor_add_last])
      (by intros; rw [map_smul,D.curvatureTensor_smul_last]; rfl)
  rw [← Finset.sum_neg_distrib]
  refine Eq.trans (b := ∑ i, ∑ j, F (e i) (L (e j)) (e j)) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Eq.trans ?_ (transfer_trace g x U (F (e i)))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [transpose_right g x U]
    exact (D.curvatureTensor_swap_last x (e i) (e j) (e i) (L (U (e j)))).symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  change D.curvatureTensor x (e i) (L (e j)) (e i) (L (e j)) =
    D.curvatureTensor x (L (e j)) (e i) (L (e j)) (e i)
  rw [D.curvatureTensor_swap_first,D.curvatureTensor_swap_last,neg_neg]

theorem transfer_pair (V : TM) (x : X) (a : TX x) :
    let e := g.orthonormalBasis x
    let L := transpose g x (dbar K V x)
    (∑ j, curvaturePair K x L a (e j)) =
      2 * D.ricci x (L a) (L a) +
        2 * ∑ j, D.curvatureTensor x (L a) (L (e j)) (e j) a := by
  intro e L
  let F : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun b c => D.curvatureTensor x (L a) (K.J x (L b)) a (K.J x c))
      (by intros; simp only [map_add,D.curvatureTensor_add_second])
      (by intros; simp only [map_smul,D.curvatureTensor_smul_second,smul_eq_mul])
      (by intros; simp only [map_add,D.curvatureTensor_add_last])
      (by intros; simp only [map_smul,D.curvatureTensor_smul_last,smul_eq_mul])
  unfold curvaturePair
  rw [Finset.sum_add_distrib,← Finset.mul_sum,K.twice_ricci]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => interchange (D := D) x _ _ _ _
  congr 1
  refine (rotated_trace K x F).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : L (K.J x (e j)) = -K.J x (L (e j)) := transpose_anti K V x _
  change D.curvatureTensor x (L a) (K.J x (L (K.J x (e j)))) a (K.J x (K.J x (e j))) = _
  rw [h,map_neg,K.sq,neg_neg,K.sq,D.curvatureTensor_swap_last x (L a) (L (e j)) a]
  unfold LeviCivitaData.curvatureTensor
  rw [map_neg,neg_neg]

theorem curvatureEnergy_nonneg (hb : K.NonnegativeBisectional) (V : TM) (x : X) :
    0 ≤ curvatureEnergy K V x := by
  let U := dbar K V x
  let e := g.orthonormalBasis x
  let L := transpose g x U
  have hn := curvaturePair_nonneg K hb x L e Finset.univ
  have hp : ∀ i, (∑ j, curvaturePair K x L (e i) (e j)) =
      2 * D.ricci x (L (e i)) (L (e i)) +
        2 * ∑ j, D.curvatureTensor x (L (e i)) (L (e j)) (e j) (e i) := fun i => transfer_pair K V x (e i)
  simp only [hp,Finset.sum_add_distrib,← Finset.mul_sum] at hn
  change 0 ≤ ∑ i, ∑ j, (D.curvatureTensor x (e i) (e j) (U (e j)) (U (e i)) -
    g.inner x (U (D.curvature x (e i) (e j) (e i))) (U (e j)))
  simp only [Finset.sum_sub_distrib]
  rw [sub_eq_add_neg,transfer_curvature x U,transfer_ricci x U]
  unfold e L at hn
  linarith only [hn]

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
