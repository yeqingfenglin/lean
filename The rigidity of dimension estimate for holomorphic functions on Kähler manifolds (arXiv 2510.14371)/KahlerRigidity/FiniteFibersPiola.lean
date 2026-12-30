import KahlerRigidity.JacobianTuple
import KahlerRigidity.UniformWeightAdjoint

/-!
# The Piola identity for a pair of holomorphic functions

Project the gradient of one real component orthogonally to the level
of the other holomorphic function, multiplying by its squared gradient
to eliminate the denominator. The resulting cubic vector field is
divergence free and remains smooth across critical points.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

open Set Filter MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {F : X → Fin n → ℂ}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "TX" => TangentSpace (𝓡 m)
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)

open UniformWeight

def pairCofactor (D : LeviCivitaData g) (F : X → E) (i : Idx) (j : Fin n) (x : X) : TX x :=
  let a := frame D F i x
  let c := frame D F (Sum.inl j) x
  let d := frame D F (Sum.inr j) x
  g.inner x c c • a - g.inner x a c • c - g.inner x a d • d

theorem pair_cancel (hf : HolomorphicTuple K F) (i : Idx) (j : Fin n) (x : X) :
    let a := frame D F i
    let c := frame D F (Sum.inl j)
    let d := frame D F (Sum.inr j)
    mvfderiv Iᵣ (fun y => g.inner y (c y) (c y)) x (a x) -
      mvfderiv Iᵣ (fun y => g.inner y (a y) (c y)) x (c x) -
      mvfderiv Iᵣ (fun y => g.inner y (a y) (d y)) x (d x) = 0 := by
  intro a c d
  have ha : SmoothField a x := frame_smooth K hf x _
  have hc : SmoothField c x := frame_smooth K hf x _
  have hd : SmoothField d x := frame_smooth K hf x _
  have he : K.J x (c x) = d x := congrFun (frame_rotate K hf j) x
  have hdc : D.connection d x (d x) = D.connection c x (c x) := by
    have h : d = K.rotate c := (frame_rotate K hf j).symm
    rw [← he,h]
    exact (K.parallel c x hc.self_of_nhds _).trans (frame_anti K hf _ _ _)
  have ht : g.inner x (D.connection a x (c x)) (c x) +
      g.inner x (D.connection a x (d x)) (d x) = 0 := by
    have h := parts_trace K hf i x (c x)
    unfold planeTrace at h
    rw [he,D.hessian_eq_inner_connection_gradient (parts_smooth K hf _ _),
      D.hessian_eq_inner_connection_gradient (parts_smooth K hf _ _)] at h
    exact h
  have hs : g.inner x (D.connection c x (a x)) (c x) =
      g.inner x (D.connection c x (c x)) (a x) := by
    unfold c frame
    rw [← D.hessian_eq_inner_connection_gradient (parts_smooth K hf _ _),
      ← D.hessian_eq_inner_connection_gradient (parts_smooth K hf _ _),
      D.hessian_symm (parts_smooth K hf _)]
  rw [inner_derivative D hc hc,inner_derivative D ha hc,inner_derivative D ha hd,
    hdc,g.symm x (c x),hs,g.symm x (a x)]
  linarith

variable [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X]

private theorem harmonic_product_integral (hf : HolomorphicTuple K F)
    (i : Idx) {u h : X → ℝ} (hu : ContMDiff Iᵣ R ∞ u) (ht : HasCompactSupport u)
    (hh : ContMDiff Iᵣ R ∞ h) :
    let v (x : X) := h x * mvfderiv Iᵣ u x (frame D F i x) +
      u x * mvfderiv Iᵣ h x (frame D F i x)
    Integrable v g.volumeMeasure ∧ (∫ x, v x ∂g.volumeMeasure) = 0 := by
  intro v
  have hs := parts_smooth K hf i
  have hv := D.contMDiff_gradient hs
  have hdiv (x) : divergence D (frame D F i) x = 0 := by
    rw [divergence,frame,← D.laplacian_eq_trace_connection_gradient (hs x)]
    exact K.laplacian_zero_of_pair (hs x) (parts_trace K hf i x)
  have he : v = fun x => g.inner x (D.gradient (fun y => u y * h y) x)
      (D.gradient (parts F i) x) := by
    funext x
    rw [D.inner_gradient,mvfderiv_fun_mul ((hu x).mdifferentiableAt (by simp))
      ((hh x).mdifferentiableAt (by simp))]
    simp only [v,frame,add_apply,smul_apply,smul_eq_mul]
    ring
  rw [he]
  refine ⟨integrable_inner_field D (hu.mul hh) hv ht.mul_right,?_⟩
  have h := integral_mul_divergence D (hu.mul hh) hv ht.mul_right
  simp only [show ∀ x, divergence D (D.gradient (parts F i)) x = 0 from hdiv,
    mul_zero,integral_zero,eq_neg_iff_add_eq_zero,zero_add] at h
  exact h

theorem pair_piola (hf : HolomorphicTuple K F)
    (i : Idx) (j : Fin n) {u : X → ℝ} (hu : ContMDiff Iᵣ R ∞ u) (ht : HasCompactSupport u) :
    Integrable (fun x => mvfderiv Iᵣ u x (pairCofactor D F i j x)) g.volumeMeasure ∧
      (∫ x, mvfderiv Iᵣ u x (pairCofactor D F i j x) ∂g.volumeMeasure) = 0 := by
  have hs (r s : Idx) : ContMDiff Iᵣ R ∞
      (fun x => g.inner x (frame D F r x) (frame D F s x)) :=
    fun x => (inner_reg g (frame_smooth K hf x _) (frame_smooth K hf x _)).self_of_nhds
  let v (r s t : Idx) (x : X) := g.inner x (frame D F s x) (frame D F t x) *
      mvfderiv Iᵣ u x (frame D F r x) +
    u x * mvfderiv Iᵣ (fun y => g.inner y (frame D F s y) (frame D F t y)) x (frame D F r x)
  let c : Idx := Sum.inl j
  let d : Idx := Sum.inr j
  have H (r s t : Idx) : Integrable (v r s t) g.volumeMeasure ∧
      (∫ x, v r s t x ∂g.volumeMeasure) = 0 :=
    harmonic_product_integral K hf r hu ht (hs s t)
  have he : (fun x => mvfderiv Iᵣ u x (pairCofactor D F i j x)) =
      fun x => v i c c x - v c i c x - v d i d x := by
    funext x
    have h := pair_cancel K hf i j x
    dsimp only [v,c,d,pairCofactor] at *
    rw [map_sub,map_sub,map_smul,map_smul,map_smul]
    simp only [smul_eq_mul]
    linear_combination -(u x) * h
  rw [he]
  obtain ⟨h1,h1'⟩ := H i c c
  obtain ⟨h2,h2'⟩ := H c i c
  obtain ⟨h3,h3'⟩ := H d i d
  refine ⟨(h1.sub h2).sub h3,?_⟩
  have h12 : Integrable (fun x => v i c c x - v c i c x) g.volumeMeasure := h1.sub h2
  rw [integral_sub h12 h3,integral_sub h1 h2,h1',h2',h3',sub_zero,sub_zero]

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
