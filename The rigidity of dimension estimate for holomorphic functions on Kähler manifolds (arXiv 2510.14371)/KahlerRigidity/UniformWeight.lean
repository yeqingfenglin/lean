import KahlerRigidity.ContactTrace
import KahlerRigidity.LiuLog

/-!
# Logarithmic weights of holomorphic tuples

For any tuple of smooth functions satisfying the Cauchy–Riemann
equations, the logarithm of the squared norm plus a positive constant
is plurisubharmonic. The lower bound in terms of the differential
is quantitative and is strict at every point of full real rank.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m n k : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 m
local notation "E" => Fin n → ℂ


/-- A smooth tuple whose scalar components satisfy the intrinsic
Cauchy–Riemann equations. -/
def HolomorphicTuple (F : X → E) : Prop :=
  ∀ j, ContMDiff Iᵣ 𝓘(ℝ,ℂ) ∞ (fun x => F x j) ∧
    ∀ x v, mvfderiv Iᵣ (fun y => F y j) x (K.J x v) =
      Complex.I * mvfderiv Iᵣ (fun y => F y j) x v

def squareSum (z : E) : ℝ := ∑ j, ‖z j‖^2

def weight (F : X → E) (ε : ℝ) : X → ℝ :=
  Real.log ∘ (fun x => ε + squareSum (F x))

def column (F : X → E) (x : X) (v : TangentSpace Iᵣ x) : E :=
  fun j => mvfderiv Iᵣ (fun y => F y j) x v

theorem squareSum_nonneg (z : E) : 0 ≤ squareSum z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem squareSum_pos {z : E} (h : z ≠ 0) : 0 < squareSum z := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact (sq_pos_of_pos (norm_pos_iff.mpr hj)).trans_le
    (Finset.single_le_sum (f := fun i => ‖z i‖^2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))

omit [IsManifold (𝓡 m) ∞ X] in
private theorem part {f : X → ℂ} {x : X} (hf : ContMDiffAt Iᵣ 𝓘(ℝ, ℂ) ∞ f x)
    (P : ℂ →L[ℝ] ℝ) (w : TangentSpace Iᵣ x) :
    mvfderiv Iᵣ (P ∘ f) x w = P (mvfderiv Iᵣ f x w) := by
  rw [mvfderiv_comp x P.differentiableAt.mdifferentiableAt
    (hf.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

private theorem scalar_formula {f : X → ℂ}
    (hf : ContMDiff Iᵣ 𝓘(ℝ,ℂ) ∞ f)
    (hcr : ∀ x v, mvfderiv Iᵣ f x (K.J x v) = Complex.I * mvfderiv Iᵣ f x v)
    (x : X) (v : TangentSpace Iᵣ x) :
    let h := fun y => ‖f y‖^2
    ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ h ∧
      mvfderiv Iᵣ h x v = 2 * (conj (f x) * mvfderiv Iᵣ f x v).re ∧
      K.planeTrace h x v = 4 * ‖mvfderiv Iᵣ f x v‖^2 := by
  let u := Complex.reCLM ∘ f
  let w := Complex.imCLM ∘ f
  have hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u := (smooth_parts hf).1
  have hw : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ w := (smooth_parts hf).2
  have hcw : K.IsCR u w := K.isCR_of_mvfderiv hf hcr
  obtain ⟨ha,hb⟩ := K.hessian_pair hu hw hcw x v
  have hd := (hu x).mdifferentiableAt (by simp)
  have hd' := (hw x).mdifferentiableAt (by simp)
  have he : (fun y => ‖f y‖^2) = fun y => u y*u y + w y*w y :=
    funext fun y => (Complex.normSq_eq_norm_sq _).symm
  have hd₁ : mvfderiv Iᵣ u x v = (mvfderiv Iᵣ f x v).re := part (hf x) Complex.reCLM v
  have hd₂ : mvfderiv Iᵣ w x v = (mvfderiv Iᵣ f x v).im := part (hf x) Complex.imCLM v
  intro h
  unfold h
  rw [he]
  refine ⟨(hu.mul hu).add (hw.mul hw),?_,?_⟩
  · have hm : MDifferentiableAt Iᵣ 𝓘(ℝ,ℝ) (fun y => u y*u y) x := hd.mul hd
    have hn : MDifferentiableAt Iᵣ 𝓘(ℝ,ℝ) (fun y => w y*w y) x := hd'.mul hd'
    rw [mvfderiv_fun_add hm hn,mvfderiv_fun_mul hd hd,mvfderiv_fun_mul hd' hd']
    simp only [add_apply,smul_apply,smul_eq_mul,hd₁,hd₂,Complex.mul_re,Complex.conj_re,
      Complex.conj_im,u,w,Function.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply]
    ring
  · unfold planeTrace
    simp only [D.hessian_add (f := fun y => u y * u y) (h := fun y => w y * w y)
        (hu.mul hu) (hw.mul hw),D.hessian_mul hu hu,D.hessian_mul hw hw,
        hcw x v,K.cr_im hcw x v,hd₁,hd₂,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    linear_combination 2*u x*ha + 2*w x*hb

theorem tuple_formula {F : X → E} (hf : HolomorphicTuple K F) (s : Finset (Fin n))
    (x : X) (v : TangentSpace Iᵣ x) :
    let u := fun y => ∑ j ∈ s, ‖F y j‖^2
    ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u ∧
      mvfderiv Iᵣ u x v = 2 * (∑ j ∈ s, conj (F x j) * column F x v j).re ∧
      K.planeTrace u x v = 4 * ∑ j ∈ s, ‖column F x v j‖^2 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp only [Finset.sum_empty]; exact contMDiff_const,?_,?_⟩
    · simp [mvfderiv_const]
    · simp [planeTrace,LeviCivitaData.hessian,LeviCivitaData.hessianOnFields,mvfderiv_const]
  | @insert j s hj ih =>
    obtain ⟨hu,hd,ht⟩ := scalar_formula K (hf j).1 (hf j).2 x v
    obtain ⟨hw,hd',ht'⟩ := ih
    simp only [Finset.sum_insert hj]
    refine ⟨hu.add hw,?_,?_⟩
    · rw [mvfderiv_fun_add ((hu x).mdifferentiableAt (by simp))
        ((hw x).mdifferentiableAt (by simp)),add_apply,hd,hd',Complex.add_re,mul_add]
      rfl
    · rw [K.planeTrace_add (Eventually.of_forall hu) (Eventually.of_forall hw),
        ht,ht',mul_add]
      rfl

theorem tuple_smooth {F : X → E} (hf : HolomorphicTuple K F) :
    ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (fun y => squareSum (F y)) :=
  fun y => (tuple_formula K hf Finset.univ y 0).1 y

theorem weight_smooth {F : X → E} (hf : HolomorphicTuple K F) {ε : ℝ} (hε : 0 < ε) :
    ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (weight F ε) := by
  intro y
  let u := fun z => ε + squareSum (F z)
  have hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u := contMDiff_const.add (tuple_smooth K hf)
  have hp : 0 < u y := add_pos_of_pos_of_nonneg hε (squareSum_nonneg _)
  exact (Real.contDiffAt_log.mpr hp.ne').comp_contMDiffAt (hu y)

private theorem inner_bound (z v : E) :
    ‖∑ j, conj (z j)*v j‖^2 ≤ squareSum z * squareSum v := by
  have he : ‖∑ j, conj (z j)*v j‖ ≤ ∑ j, ‖z j‖*‖v j‖ := by
    simpa only [norm_mul,Complex.norm_conj] using
      (norm_sum_le Finset.univ (fun j => conj (z j)*v j))
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖z j‖) (fun j => ‖v j‖))

theorem weight_identity {F : X → E} (hf : HolomorphicTuple K F) {ε : ℝ} {x : X}
    (hε : 0 < ε + squareSum (F x)) (v : TangentSpace Iᵣ x) :
    (ε + squareSum (F x))^2 * K.planeTrace (weight F ε) x v =
      4 * ((ε + squareSum (F x)) * squareSum (column F x v) -
        ‖∑ j, conj (F x j) * column F x v j‖^2) := by
  let u := fun y => squareSum (F y)
  let w := fun y => ε + u y
  have hu := tuple_smooth K hf
  have hw : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ w := contMDiff_const.add hu
  let a := ∑ j, conj (F x j) * column F x v j
  have hd (b : TangentSpace Iᵣ x) : mvfderiv Iᵣ w x b =
      2 * (∑ j, conj (F x j) * column F x b j).re := by
    unfold w
    rw [mvfderiv_fun_add mdifferentiableAt_const ((hu x).mdifferentiableAt (by simp)),
      add_apply,mvfderiv_const,zero_apply,zero_add]
    exact (tuple_formula K hf _ x b).2.1
  have hj : (∑ j, conj (F x j) * column F x (K.J x v) j) = Complex.I * a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold column; rw [(hf j).2,mul_left_comm]
  have ht : K.planeTrace w x v = 4 * squareSum (column F x v) := by
    unfold planeTrace w
    rw [D.hessian_const_add_at (hu x),D.hessian_const_add_at (hu x)]
    exact (tuple_formula K hf _ x v).2.2
  have h := hessian_log D isOpen_univ (mem_univ x) hw.contMDiffOn hε
  change (w x)^2 * K.planeTrace (Real.log ∘ w) x v =
    4 * (w x * squareSum (column F x v) - ‖a‖^2)
  unfold planeTrace at ht ⊢
  rw [mul_add,h v,h (K.J x v),hd,hd,hj,Complex.I_mul_re,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  unfold a
  linear_combination w x * ht

theorem weight_bound {F : X → E} (hf : HolomorphicTuple K F) {ε : ℝ} (hε : 0 < ε)
    (x : X) (v : TangentSpace Iᵣ x) :
    4 * ε * squareSum (column F x v) ≤
      (ε + squareSum (F x))^2 * K.planeTrace (weight F ε) x v := by
  rw [weight_identity K hf (add_pos_of_pos_of_nonneg hε (squareSum_nonneg _))]
  linarith only [inner_bound (F x) (column F x v)]

theorem weight_psh {F : X → E} (hf : HolomorphicTuple K F) {ε : ℝ} (hε : 0 < ε)
    (x : X) (v : TangentSpace Iᵣ x) :
    0 ≤ K.planeTrace (weight F ε) x v :=
  nonneg_of_mul_nonneg_right
    ((mul_nonneg (by positivity) (squareSum_nonneg _)).trans (weight_bound K hf hε x v))
    (sq_pos_of_pos (add_pos_of_pos_of_nonneg hε (squareSum_nonneg _)))

theorem weight_strict {F : X → E} (hf : HolomorphicTuple K F) {ε : ℝ} (hε : 0 < ε)
    {x : X} {v : TangentSpace Iᵣ x} (hv : column F x v ≠ 0) :
    0 < K.planeTrace (weight F ε) x v :=
  pos_of_mul_pos_right
    ((mul_pos (by positivity) (squareSum_pos hv)).trans_le (weight_bound K hf hε x v))
    (sq_nonneg _)

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
