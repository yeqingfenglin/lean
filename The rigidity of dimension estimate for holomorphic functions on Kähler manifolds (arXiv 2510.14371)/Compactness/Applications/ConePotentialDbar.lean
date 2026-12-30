import Applications.ConePotential
import KahlerRigidity.UniformWeightSquare

/-!
# The antiholomorphic error in differentiation along the radial gradient

For a holomorphic function a + ib and a real potential u, consider its
derivative in the direction ∇u. The terms involving the Hessians of a
and b cancel by parallelism of J. Only the failure of Hess u to commute
with J remains. Its contribution is controlled by the Hessian error
in the large-scale radial potential theorem.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

open Set Filter Metric MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

private theorem operator_energy {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (A : E →L[ℝ] E) (b : OrthonormalBasis ι ℝ E) (v : E) :
    ⟪A v,A v⟫_ℝ ≤ ⟪v,v⟫_ℝ * ∑ i, ⟪A (b i),A (b i)⟫_ℝ := by
  have he : A v = ∑ i, ⟪b i,v⟫_ℝ • A (b i) := by
    simpa only [map_sum,map_smul] using (congrArg A (b.sum_repr' v)).symm
  have hn : ‖A v‖ ≤ ∑ i, ‖⟪b i,v⟫_ℝ‖ * ‖A (b i)‖ := by
    rw [he]
    simpa only [norm_smul] using norm_sum_le (Finset.univ : Finset ι)
      (fun i => ⟪b i,v⟫_ℝ • A (b i))
  simp only [real_inner_self_eq_norm_sq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ‖⟪b i,v⟫_ℝ‖) (fun i => ‖A (b i)‖)
  rw [b.sum_sq_norm_inner_right v] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans h

private theorem sum_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) : ⟪v+w,v+w⟫_ℝ ≤ 2*⟪v,v⟫_ℝ + 2*⟪w,w⟫_ℝ := by
  have h := real_inner_self_nonneg (x:=v-w)
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at h
  rw [inner_add_left,inner_add_right,inner_add_right]
  linarith

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "TX" => TangentSpace (𝓡 (m+1))

theorem hessian_error_apply (D : LeviCivitaData g) (u : X → ℝ) (x : X) (v : TX x) :
    let e := D.connection (D.gradient u) x v - v
    g.inner x e e ≤ g.inner x v v * hessianError D u x := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact operator_energy (D.connection (D.gradient u) x - ContinuousLinearMap.id ℝ _)
    (g.orthonormalBasis x) v

/-- Differentiation of a real function along the gradient of u. -/
def radialAction (D : LeviCivitaData g) (u a : X → ℝ) (x : X) : ℝ :=
  g.inner x (D.gradient a x) (D.gradient u x)

variable {u a b : X → ℝ}

theorem radialAction_smooth (D : LeviCivitaData g) (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    (ha : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ a) : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (radialAction D u a) :=
  D.contMDiff_inner_gradient ha hu

theorem gradient_radialAction (D : LeviCivitaData g) (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    (ha : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ a) (x : X) :
    D.gradient (radialAction D u a) x =
      D.connection (D.gradient a) x (D.gradient u x) +
      D.connection (D.gradient u) x (D.gradient a x) := by
  apply (g.inner_isInvertible x).injective
  ext v
  have h := D.mvfderiv_inner (FiberBundle.extend (EuclideanSpace ℝ (Fin (m+1))) v)
    ((D.contMDiffAt_gradient (ha x)).mdifferentiableAt (by simp))
    ((D.contMDiffAt_gradient (hu x)).mdifferentiableAt (by simp))
  simp only [LeviCivitaData.covariantDerivativeOnFields,FiberBundle.extend_apply_self] at h
  rw [D.inner_gradient,map_add,add_apply,
    ← D.hessian_eq_inner_connection_gradient (ha x),
    ← D.hessian_eq_inner_connection_gradient (hu x),
    D.hessian_symm ha x _ v,D.hessian_symm hu x _ v,
    D.hessian_eq_inner_connection_gradient (ha x),
    D.hessian_eq_inner_connection_gradient (hu x),
    g.symm x (D.connection (D.gradient u) x v)]
  exact h

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable (K : ParallelComplexStructure D)

/-- The defect of complex linearity of the radial field, in the real
convention for the Dolbeault operator. -/
def radialDefect (u : X → ℝ) (x : X) (v : TX x) : TX x :=
  D.connection (D.gradient u) x v +
    K.J x (D.connection (D.gradient u) x (K.J x v))

theorem dbar_radialAction (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    (ha : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ a) (hb : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ b)
    (hcr : K.IsCR a b) (x : X) :
    dbar K (radialAction D u a) (radialAction D u b) x =
      radialDefect K u x (D.gradient a x) := by
  rw [dbar,gradient_radialAction D hu ha,gradient_radialAction D hu hb,
    K.gradient_im hcr,K.parallel _ _ (D.contMDiff_gradient ha x),map_add,K.sq,radialDefect]
  abel

theorem radialDefect_bound (u : X → ℝ) (x : X) (v : TX x) :
    g.inner x (radialDefect K u x v) (radialDefect K u x v) ≤
      4 * g.inner x v v * hessianError D u x := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := fun w : TX x => D.connection (D.gradient u) x w - w
  have he : radialDefect K u x v = E v + K.J x (E (K.J x v)) := by
    unfold E radialDefect
    rw [map_sub,K.sq]
    abel
  have h : g.inner x (E (K.J x v)) (E (K.J x v)) ≤
      g.inner x v v * hessianError D u x := by
    rw [← K.isometry x v v]
    exact hessian_error_apply D u x _
  rw [he]
  apply le_trans (sum_energy (E v) (K.J x (E (K.J x v))))
  change 2 * g.inner x (E v) (E v) +
    2 * g.inner x (K.J x (E (K.J x v))) (K.J x (E (K.J x v))) ≤ _
  rw [K.isometry]
  have h' : g.inner x (E v) (E v) ≤ g.inner x v v * hessianError D u x :=
    hessian_error_apply D u x _
  linarith only [h,h']

theorem dbar_radialAction_bound (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    (ha : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ a) (hb : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ b)
    (hcr : K.IsCR a b) (x : X) :
    let W := dbar K (radialAction D u a) (radialAction D u b)
    g.inner x (W x) (W x) ≤
      4 * (g.tangentNorm x (D.gradient a x))^2 * hessianError D u x := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  rw [dbar_radialAction K hu ha hb hcr,RiemannianMetric.tangentNorm,
    Real.sq_sqrt (show 0 ≤ g.inner x (D.gradient a x) (D.gradient a x)
      from real_inner_self_nonneg (x := D.gradient a x))]
  exact radialDefect_bound K u x _

variable [MeasurableSpace X] [BorelSpace X]

/-- The same radial potential works for every holomorphic test function. -/
theorem dbar_radialAction_mean {S : Set X} (hS : MeasurableSet S)
    (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (ha : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ a)
    (hb : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ b) (hcr : K.IsCR a b) {L δ : ℝ}
    (hg : ∀ x ∈ S, g.tangentNorm x (D.gradient a x) ≤ L)
    (hm : MeanBound g.volumeMeasure S (hessianError D u) δ) :
    let W := dbar K (radialAction D u a) (radialAction D u b)
    MeanBound g.volumeMeasure S (fun x => g.inner x (W x) (W x)) (4*L^2*δ) := by
  intro W
  have hW := dbar_smooth K (radialAction_smooth D hu ha) (radialAction_smooth D hu hb)
  have h : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (fun x => g.inner x (W x) (W x)) := fun x =>
    (ParallelComplexStructure.inner_reg g (Eventually.of_forall hW)
      (Eventually.of_forall hW) (x := x)).self_of_nhds
  have hbnd (x : X) (hx : x ∈ S) :
      g.inner x (W x) (W x) ≤ 4*L^2*hessianError D u x :=
    (dbar_radialAction_bound K hu ha hb hcr x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hg x hx) 2) (by norm_num))
          (hessianError_nonneg _ _ _))
  have hmul := hm.mul (by positivity : 0 ≤ 4*L^2)
  refine hmul.mono hS ?_ hbnd
  refine hmul.integrable.mono' h.continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g.inner x (W x) (W x)
    from real_inner_self_nonneg (x := W x))]
  exact hbnd x hx

end CheegerColding.ConePotential
