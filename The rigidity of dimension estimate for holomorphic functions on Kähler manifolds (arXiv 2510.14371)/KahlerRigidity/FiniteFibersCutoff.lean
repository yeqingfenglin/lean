import KahlerRigidity.FiniteFibersSurface
import KahlerRigidity.JacobianBound
import PoincareLib.Geometry.Riemannian.Heat.Energy.Cutoff

/-!
# Removing the cutoff in the cofactor integration identity

A vector field whose pairing with compactly supported test functions
integrates to zero also annihilates a smooth noncompact test provided
the derivative and the product divided by the distance are integrable.
-/


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

open Set Filter MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {F : X → Fin n → ℂ}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 (m+1)) y
local notation "TX" => TangentSpace (𝓡 (m+1))
local notation "Iᵣ" => 𝓡 (m+1)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)

open UniformWeight

variable [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X]

omit [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X] in
theorem cutoff_gradient_bound {p x : X} (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {r : ℝ} (hr : 1 ≤ r) {η : X → ℝ}
    (ht : tsupport η ⊆ {x | (g.edist p x).toReal ≤ 5 * r})
    (he : ∀ x, g.inner x (D.gradient η x) (D.gradient η x) ≤ (heatCutoffConstant / r)^2)
    (v : TX x) :
    |mvfderiv Iᵣ η x v| ≤ (6 * heatCutoffConstant) * (g.tangentNorm x v / (1 + dist p x)) := by
  have hC := heatCutoffConstant_pos
  have hr' : 0 < r := by linarith
  have hv : 0 ≤ g.tangentNorm x v := Real.sqrt_nonneg _
  by_cases hx : x ∈ tsupport η
  · have hd' : 1 + dist p x ≤ 6 * r := by
      rw [hd]
      linarith [show (g.edist p x).toReal ≤ 5 * r from ht hx]
    have hg : g.tangentNorm x (D.gradient η x) ≤ heatCutoffConstant / r := by
      exact (Real.sqrt_le_iff.mpr ⟨by positivity,he x⟩)
    refine (D.abs_mvfderiv_le_gradient_norm η x v).trans
      ((mul_le_mul_of_nonneg_right hg hv).trans ?_)
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ hr' (by positivity)]
    exact (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ heatCutoffConstant * g.tangentNorm x v)).trans
      (le_of_eq (by ring))
  · rw [← D.inner_gradient,D.gradient_eq_zero_of_notMem_tsupport hx,map_zero]
    change |(0:ℝ)| ≤ _
    rw [abs_zero]
    positivity

theorem unrestricted_piola (D : LeviCivitaData g) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p : X)
    (W : (x : X) → TangentSpace (𝓡 (m+1)) x)
    (hz : ∀ {v : X → ℝ}, ContMDiff Iᵣ R ∞ v → HasCompactSupport v →
      Integrable (fun x => mvfderiv Iᵣ v x (W x)) g.volumeMeasure ∧
        (∫ x, mvfderiv Iᵣ v x (W x) ∂g.volumeMeasure) = 0)
    {u : X → ℝ} (hu : ContMDiff Iᵣ R ∞ u)
    (h₀ : Integrable (fun x => |u x| * (g.tangentNorm x (W x) / (1 + dist p x))) g.volumeMeasure)
    (h₁ : Integrable (fun x => mvfderiv Iᵣ u x (W x)) g.volumeMeasure) :
    (∫ x, mvfderiv Iᵣ u x (W x) ∂g.volumeMeasure) = 0 := by
  choose η hη hηc hηb hη1 hηs hηg using (fun k : ℕ =>
    D.exists_intrinsic_ball_cutoff hc p (by simp : (1:ℝ) ≤ k + 1))
  let f (k : ℕ) (x : X) := mvfderiv Iᵣ (fun y => η k y * u y) x (W x)
  have HI (k : ℕ) : Integrable (f k) g.volumeMeasure ∧ (∫ x, f k x ∂g.volumeMeasure) = 0 :=
    hz ((hη k).mul hu) (hηc k).mul_right
  let C := 6 * heatCutoffConstant
  let b (x : X) := |mvfderiv Iᵣ u x (W x)| + C * (|u x| * (g.tangentNorm x (W x) / (1 + dist p x)))
  have hb : Integrable b g.volumeMeasure := h₁.abs.add (h₀.const_mul C)
  have hbound (k : ℕ) (x : X) : ‖f k x‖ ≤ b x := by
    have he : f k x = η k x * mvfderiv Iᵣ u x (W x) + u x * mvfderiv Iᵣ (η k) x (W x) := by
      unfold f
      rw [mvfderiv_fun_mul ((hη k x).mdifferentiableAt (by simp))
        ((hu x).mdifferentiableAt (by simp))]
      simp only [add_apply,smul_apply,smul_eq_mul]
    rw [he,Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul,abs_of_nonneg (hηb k x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hηb k x).2
    · rw [abs_mul,mul_left_comm C]
      exact mul_le_mul_of_nonneg_left
        (cutoff_gradient_bound hd (by simp : (1:ℝ) ≤ k + 1) (hηs k) (hηg k) (W x))
        (abs_nonneg _)
  have hlim (x : X) : Tendsto (fun k => f k x) atTop (𝓝 (mvfderiv Iᵣ u x (W x))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (dist p x))]
      with k hk
    have hloc : (fun y => η k y * u y) =ᶠ[𝓝 x] u := by
      filter_upwards [((show ContinuousAt (fun y => dist p y) x from (continuous_const.dist continuous_id).continuousAt)).eventually (gt_mem_nhds hk)] with y hy
      have he : dist p y < k := hy
      rw [hη1 k y (by rw [← hd]; linarith),one_mul]
    dsimp only [f]
    rw [Poincare.mvfderiv_eq_of_eventuallyEq hloc]
  have ht := tendsto_integral_of_dominated_convergence b
    (fun k => (HI k).1.aestronglyMeasurable) hb (fun k => Eventually.of_forall (hbound k))
    (Eventually.of_forall hlim)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun k => (HI k).2.symm))


end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
