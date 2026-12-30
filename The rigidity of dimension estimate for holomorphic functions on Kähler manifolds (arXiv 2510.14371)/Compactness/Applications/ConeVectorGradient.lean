import Applications.ConeVectorBasic
import Applications.ConePotentialNorm
import Applications.ConeProperCost

/-!
# Antiholomorphic energy of a radial gradient

The identity part of the Hessian has vanishing antiholomorphic
derivative. The sum over the rotated orthonormal frame equals the
sum over the original frame.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "TX" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)


set_option quotPrecheck false
local notation "TM" => (∀ x : X, TangentSpace (𝓡 (m+1)) x)
local notation "IT" => ((𝓡 (m+1)).prod (𝓡 (m+1)))

namespace RadialField

open VectorWeight ConePole

variable {p x y : X} {R δ a ε : ℝ} {u θ χ : X → ℝ}


open private sum_energy from Applications.ConePotentialDbar
open private change_basis from Applications.ConePotentialNorm

omit [MeasurableSpace X] [BorelSpace X] in
theorem energy_gradient_le (u : X → ℝ) (x : X) :
    VectorWeight.energy K (D.gradient u) (D.gradient u) x ≤ 4 * hessianError D u x := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := D.connection (D.gradient u) x - ContinuousLinearMap.id ℝ _
  let B := fun v : TX x => g.inner x (A v) (A v)
  let b := g.orthonormalBasis x
  obtain ⟨c,hc⟩ := K.plane_rotated_basis x b
  have he (v : TX x) : VectorWeight.dbar K (D.gradient u) x v = A v + K.J x (A (K.J x v)) := by
    simp only [VectorWeight.dbar_apply,A,sub_apply,ContinuousLinearMap.id_apply,map_sub,K.sq]
    abel
  have hp (v : TX x) :
      g.inner x (VectorWeight.dbar K (D.gradient u) x v) (VectorWeight.dbar K (D.gradient u) x v) ≤
      2 * B v + 2 * B (K.J x v) := by
    rw [he]
    apply le_trans (sum_energy (A v) (K.J x (A (K.J x v))))
    change 2 * B v + 2 * g.inner x (K.J x (A (K.J x v))) (K.J x (A (K.J x v))) ≤ _
    rw [K.isometry]
  have hs : ∑ i, B (K.J x (b i)) = hessianError D u x := by
    simp_rw [← hc]
    exact change_basis g x A c
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hp (b i)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hs]
  change 2 * hessianError D u x + 2 * hessianError D u x ≤ _
  linarith

variable {K}

theorem gradient_sq_le (hu : Sharp K p R δ u) (hδ : δ ≤ 1/1024)
    (hx : x ∈ ball p R) :
    g.inner x (D.gradient u x) (D.gradient u x) ≤ 2 * R^2 := by
  have ht : dist p x < R := by rwa [mem_ball,dist_comm] at hx
  have hd := pow_le_pow_left₀ dist_nonneg ht.le 2
  exact (hu.gradient x hx).trans (by
    linarith only [(abs_le.mp (hu.value x hx)).2,hd,
      mul_le_mul_of_nonneg_right hδ (sq_nonneg R),sq_nonneg R])

omit [MeasurableSpace X] [BorelSpace X] in
theorem datum_support (hR : 0 < R) (hχ : Cutoff D p (R/2) χ) (u : X → ℝ) :
    tsupport (χ • D.gradient u) ⊆ ball p (R/3) := by
  have h := (AtInfinity.cutoff_support hχ).trans
    (closedBall_subset_ball (by linarith : (R/2)/3 < R/3))
  apply Subset.trans _ h
  refine closure_mono fun x hx => ?_
  intro hz
  exact hx (by simp [Pi.smul_apply',hz])

end RadialField
end CheegerColding.ConePotential
