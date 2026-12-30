import KahlerRigidity.UniformWeightTrace

/-!
# The first order square in the weighted Dolbeault estimate

For the field V determined by a complex scalar test, put Z = ∇V.
The endomorphism Z + JZJ is self-adjoint by the symmetry of the two
real Hessians. Cyclicity of the trace rewrites the sum of the two
quadratic terms for V and JV as half the trace of its square.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => (EuclideanSpace ℝ (Fin m))
set_option quotPrecheck false in
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
set_option quotPrecheck false in
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))


theorem rotate_smooth {V : TM} (hV : ContMDiff Iᵣ IT ∞ (T% V)) :
    ContMDiff Iᵣ IT ∞ (T% (K.rotate V)) :=
  fun x => K.smooth V x (hV x)

theorem rotate_support {V : TM} (hc : HasCompactSupport V) :
    HasCompactSupport (K.rotate V) := by
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun x hx => ?_
  by_contra hn
  exact hx (by rw [rotate,image_eq_zero_of_notMem_tsupport hn,map_zero])

theorem dbar_smooth {a b : X → ℝ} (ha : ContMDiff Iᵣ R ∞ a)
    (hb : ContMDiff Iᵣ R ∞ b) : ContMDiff Iᵣ IT ∞ (T% (dbar K a b)) :=
  (D.contMDiff_gradient ha).add_section (rotate_smooth K (D.contMDiff_gradient hb))

theorem dbar_support {a b : X → ℝ} (ha : HasCompactSupport a)
    (hb : HasCompactSupport b) : HasCompactSupport (dbar K a b) := by
  refine HasCompactSupport.of_support_subset_isCompact (ha.isCompact.union hb.isCompact)
    fun x hx => ?_
  by_contra hn
  obtain ⟨h,h'⟩ := not_or.mp hn
  exact hx (by rw [dbar,D.gradient_eq_zero_of_notMem_tsupport h,
    D.gradient_eq_zero_of_notMem_tsupport h',map_zero,add_zero])

theorem dbar_connection {a b : X → ℝ} (ha : ContMDiff Iᵣ R ∞ a)
    (hb : ContMDiff Iᵣ R ∞ b) (x : X) (v : TangentSpace Iᵣ x) :
    D.connection (dbar K a b) x v = D.connection (D.gradient a) x v +
      K.J x (D.connection (D.gradient b) x v) := by
  have h := D.connection.isCovariantDerivativeOnUniv.add
    ((D.contMDiff_gradient ha x).mdifferentiableAt (by simp))
    ((rotate_smooth K (D.contMDiff_gradient hb) x).mdifferentiableAt (by simp))
  change D.connection (D.gradient a + K.rotate (D.gradient b)) x v = _
  rw [h,add_apply,← K.parallel _ _ (D.contMDiff_gradient hb x)]
  rfl

private theorem dbar_symmetric {a b : X → ℝ} (ha : ContMDiff Iᵣ R ∞ a)
    (hb : ContMDiff Iᵣ R ∞ b) (x : X) :
    let Z := (D.connection (dbar K a b) x).toLinearMap
    let J := (K.J x).toLinearMap
    let S := Z + J*Z*J
    ∀ v w, g.inner x (S v) w = g.inner x (S w) v := by
  intro Z J S
  have he (v w) : g.inner x (S v) w =
      D.hessian a x v w - D.hessian b x v (K.J x w) -
      D.hessian a x (K.J x v) (K.J x w) - D.hessian b x (K.J x v) w := by
    change g.inner x (D.connection (dbar K a b) x v +
      K.J x (D.connection (dbar K a b) x (K.J x v))) w = _
    rw [dbar_connection K ha hb,dbar_connection K ha hb,map_add (K.J x),K.sq]
    simp only [map_add,add_apply,map_neg,neg_apply,K.skew,
      D.hessian_eq_inner_connection_gradient (ha x),
      D.hessian_eq_inner_connection_gradient (hb x)]
    ring
  intro v w
  rw [he,he,D.hessian_symm ha x w v,D.hessian_symm hb x w (K.J x v),
    D.hessian_symm ha x (K.J x w) (K.J x v),D.hessian_symm hb x (K.J x w) v]
  ring

private theorem trace_identity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Z J : E →ₗ[ℝ] E) (h : J*J = -1) :
    LinearMap.trace ℝ _ ((Z+J*Z*J) * (Z+J*Z*J)) =
      2 * (LinearMap.trace ℝ _ (Z*Z) + LinearMap.trace ℝ _ (J*Z*(J*Z))) := by
  have h₁ : J*Z*J*(J*Z*J) = -(J*(Z*Z)*J) := by
    calc
      _ = J*Z*(J*J)*Z*J := by simp [mul_assoc]
      _ = _ := by simp [h,mul_assoc]
  have h₂ : LinearMap.trace ℝ _ (J*Z*J*Z) = LinearMap.trace ℝ _ (J*Z*(J*Z)) := by
    simp only [mul_assoc]
  rw [add_mul,mul_add,mul_add,h₁,map_add,map_add,map_add,map_neg,
    LinearMap.trace_mul_cycle ℝ J (Z*Z) J,h,neg_one_mul,map_neg,neg_neg,
    LinearMap.trace_mul_comm ℝ Z (J*Z*J),h₂]
  ring

theorem trace_pair_nonnegative {a b : X → ℝ} (ha : ContMDiff Iᵣ R ∞ a)
    (hb : ContMDiff Iᵣ R ∞ b) (x : X) :
    let V := dbar K a b
    let Z := (D.connection V x).toLinearMap
    let Y := (D.connection (K.rotate V) x).toLinearMap
    0 ≤ LinearMap.trace ℝ _ (Z*Z) + LinearMap.trace ℝ _ (Y*Y) := by
  intro V Z Y
  let J := (K.J x).toLinearMap
  let S := Z+J*Z*J
  have hy : Y = J*Z := LinearMap.ext fun v => K.parallel V x (dbar_smooth K ha hb x) v
  have hj : J*J = -1 := LinearMap.ext fun v => K.sq x v
  have h : 0 ≤ LinearMap.trace ℝ _ (S*S) := by
    rw [trace_eq_sum g x]
    apply Finset.sum_nonneg
    intro i _
    let v := g.orthonormalBasis x i
    have hs : g.inner x (S (S v)) v = g.inner x (S v) (S v) :=
      dbar_symmetric K ha hb x (S v) v
    change 0 ≤ g.inner x (S (S v)) v
    rw [hs]
    by_cases hz : S v = 0
    · rw [hz,map_zero]
    exact (g.pos x _ hz).le
  unfold S at h
  rw [trace_identity Z J hj] at h
  rw [hy]
  linarith only [h]

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
