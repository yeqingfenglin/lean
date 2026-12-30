import KahlerRigidity.LiuDistance

/-!
# Touching the logarithm of the distance

The test function need only be smooth near the point of contact. The pole
shift goes to zero after the gradient direction has been identified.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Smoothness on some neighborhood, for functions without a global smooth
extension specified as part of the data. -/
def SmoothGerm (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (f : M → ℝ) (x : M) : Prop :=
  ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f y

theorem SmoothGerm.extend [T2Space X] {f : X → ℝ} {x : X} (hf : SmoothGerm n f x) :
    ∃ F : X → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ F ∧ F =ᶠ[𝓝 x] f := by
  obtain ⟨s,hs,hso,hx⟩ := mem_nhds_iff.mp hf
  apply Poincare.Manifold.exists_contMDiff_eq_near hso _ hx
  exact fun y hy => (show ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f y from hs hy).contMDiffWithinAt

theorem gradient_local (D : LeviCivitaData g) {f h : X → ℝ} {x : X}
    (he : f =ᶠ[𝓝 x] h) : D.gradient f x = D.gradient h x := by
  apply (g.inner_isInvertible _).injective
  ext v
  rw [D.inner_gradient, D.inner_gradient, Poincare.mvfderiv_eq_of_eventuallyEq he]

theorem gradient_scale (D : LeviCivitaData g) (c : ℝ) (f : X → ℝ) (x : X) :
    D.gradient (fun y => c * f y) x = c • D.gradient f x := by
  apply (g.inner_isInvertible _).injective
  ext v
  rw [D.inner_gradient, mvfderiv_const_mul, map_smul, smul_apply, smul_eq_mul,
    D.inner_gradient]

theorem smooth_contact [T2Space X] (D : LeviCivitaData g) {f h : X → ℝ} {x : X}
    (hf : SmoothGerm n f x) (hh : SmoothGerm n h x)
    (hm : IsLocalMax (fun y => f y - h y) x) :
    D.gradient f x = D.gradient h x ∧
    ∀ v, D.hessian f x v v ≤ D.hessian h x v v := by
  obtain ⟨F,hF,eF⟩ := hf.extend
  obtain ⟨H,hH,eH⟩ := hh.extend
  have hN : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (-1 : ℝ) * H y) :=
    contMDiff_const.mul hH
  have hmax : IsLocalMax (fun y => F y + (-1) * H y) x := by
    filter_upwards [eF,eH,hm] with y hy hy' hle
    rw [hy, hy', eF.self_of_nhds, eH.self_of_nhds, neg_one_mul, neg_one_mul,
      ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact hle
  constructor
  · have hz := LeviCivitaData.mvfderiv_eq_zero_of_isLocalMax (f := fun y => F y + (-1) * H y) (hF.add hN) hmax
    rw [mvfderiv_fun_add ((hF x).mdifferentiableAt (by simp))
      ((hN x).mdifferentiableAt (by simp))] at hz
    apply (g.inner_isInvertible _).injective
    ext v
    rw [D.inner_gradient, D.inner_gradient, ← Poincare.mvfderiv_eq_of_eventuallyEq eF,
      ← Poincare.mvfderiv_eq_of_eventuallyEq eH]
    have he := DFunLike.congr_fun hz v
    rw [add_apply, mvfderiv_const_mul, zero_apply, neg_one_mul, ← sub_eq_add_neg] at he
    exact sub_eq_zero.mp he
  · intro v
    have h := D.hessian_nonpos_of_isLocalMax (f := fun y => F y + (-1) * H y) (hF.add hN) hmax v
    rw [D.hessian_add hF hN, D.hessian_const_mul, D.hessian_eq_of_eventuallyEq eF,
      D.hessian_eq_of_eventuallyEq eH, neg_one_mul, ← sub_eq_add_neg] at h
    exact sub_nonpos.mp h

/-- The real Hessian traced on a complex direction, without normalizing it. -/
def planeTrace (f : X → ℝ) (x : X) (v : TangentSpace (𝓡 n) x) : ℝ :=
  D.hessian f x v v + D.hessian f x (K.J x v) (K.J x v)

theorem planeTrace_smul {f : X → ℝ} {x : X} (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (c : ℝ) (v : TangentSpace (𝓡 n) x) :
    K.planeTrace f x (c • v) = c ^ 2 * K.planeTrace f x v := by
  simp only [planeTrace, D.hessian_eq_inner_connection_gradient hf, map_smul, smul_apply,
    smul_eq_mul]
  ring

theorem planeTrace_local {f h : X → ℝ} {x : X} (he : f =ᶠ[𝓝 x] h)
    (v : TangentSpace (𝓡 n) x) :
    K.planeTrace f x v = K.planeTrace h x v := by
  simp only [planeTrace, D.hessian_eq_of_eventuallyEq he]

variable [T2Space X]

private theorem log_support_trace {x : X} {f ρ : X → ℝ} {s : Set X}
    (hf : SmoothGerm n f x) (ho : IsOpen s) (hx : x ∈ s)
    (hs : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ s) (hr : 0 < ρ x)
    (hm : IsLocalMax (fun y => f y - Real.log (ρ y)) x)
    {v : TangentSpace (𝓡 n) x} {t : ℝ} (ht : 0 < t)
    (hv : g.inner x v v = t ^ 2)
    (hg : D.gradient ρ x = t⁻¹ • v)
    (hd : mvfderiv (𝓡 n) ρ x v = t)
    (h₁ : D.hessian ρ x v v ≤ 0) (h₂ : D.hessian ρ x (K.J x v) (K.J x v) ≤ t) :
    g.inner x (D.gradient f x) (D.gradient f x) = (ρ x ^ 2)⁻¹ ∧
    (ρ x) ^ 4 * K.planeTrace f x (D.gradient f x) * t ≤ ρ x - t := by
  have hρ : SmoothGerm n (Real.log ∘ ρ) x := by
    filter_upwards [ho.mem_nhds hx, (hs.contMDiffAt (ho.mem_nhds hx)).continuousAt.eventually
      (lt_mem_nhds hr)] with y hy hp
    exact (Real.contDiffAt_log.mpr (show 0 < ρ y from hp).ne').comp_contMDiffAt
      (hs.contMDiffAt (ho.mem_nhds hy))
  obtain ⟨he,hle⟩ := smooth_contact D hf hρ hm
  rw [D.gradient_comp ((hs.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
    (Real.differentiableAt_log hr.ne'), Real.deriv_log, hg, smul_smul] at he
  rw [he]
  constructor
  · simp only [map_smul, smul_apply, smul_eq_mul, hv]
    field_simp
  have htrace : ρ x ^ 2 * K.planeTrace f x v ≤ ρ x * t - t ^ 2 := by
    unfold planeTrace
    refine (mul_le_mul_of_nonneg_left (add_le_add (hle v) (hle (K.J x v))) (sq_nonneg _)).trans ?_
    rw [mul_add, hessian_log D ho hx hs hr, hessian_log D ho hx hs hr, hd]
    linarith only [mul_le_mul_of_nonneg_left h₁ hr.le, mul_le_mul_of_nonneg_left h₂ hr.le,
      sq_nonneg (mvfderiv (𝓡 n) ρ x (K.J x v))]
  rw [K.planeTrace_smul (Filter.Eventually.self_of_nhds hf)]
  field_simp
  linarith only [htrace]


end KahlerRigidity.Liu.ParallelComplexStructure

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

open PoincareMT.RiemannianMetric PoincareMT.CoordinateExponential
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- The eikonal identity and the radial complex Hessian inequality hold for
every lower test for the logarithm of the distance, even at a cut point. -/
theorem radial_contact (hc : MetricComplete g)
    (hd : ∀ a b, dist a b = (g.edist a b).toReal)
    (hsec : RadialParallelNonneg D K.J)
    {p x : X} (hp : p ≠ x) {f : X → ℝ} (hf : SmoothGerm n f x)
    (hm : IsLocalMax (fun y => f y - Real.log (dist p y)) x) :
    g.inner x (D.gradient f x) (D.gradient f x) = (dist p x ^ 2)⁻¹ ∧
    K.planeTrace f x (D.gradient f x) ≤ 0 := by
  have hr := dist_pos.mpr hp
  let A := dist p x ^ 4 * K.planeTrace f x (D.gradient f x)
  have htest (δ : ℝ) (hδ : 0 < δ) (hh : δ ≤ 1 / 2) :
      g.inner x (D.gradient f x) (D.gradient f x) = (dist p x ^ 2)⁻¹ ∧
      A * (1 - δ) ≤ δ := by
    obtain ⟨_, _, _, _, e, v, B, _, _, _, _, _, _, _, _, hn, he, _, _, hrad,
      hv, hv0, hx, hvnorm, _, _, hmin, _, hvB, _, heB, hB, hBi, _, hsm, hmajor⟩ :=
      g.exists_smooth_radial_inverse_branch_of_shift D hc p x hp hδ hh
    let c := δ * dist p x
    let ρ := fun y => c + ‖B.symm y‖
    have hpair := inverse_radius_gradient_pair K hsec he hn (fun z hz => (hrad z hz).1)
      B heB hB hBi hv hvB hv0 hmin c
    dsimp only at hpair
    rw [hx] at hpair
    obtain ⟨V,hV,hg,hdV,h₁,h₂⟩ := hpair
    have hBv : B v = x := (heB hvB).symm.trans hx
    have hxB : x ∈ B.target := hBv ▸ B.map_source hvB
    have hs : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ B.target := contMDiffOn_const.add hsm
    rw [← hd] at hvnorm
    have hval : ρ x = dist p x := by
      unfold ρ c
      rw [show B.symm x = v by rw [← hBv, B.left_inv hvB], hvnorm]
      ring
    have hu : IsLocalMax (fun y => f y - Real.log (ρ y)) x := by
      have hcont : ContinuousAt (fun y => dist p y) x := continuousAt_const.dist continuousAt_id
      filter_upwards [hm, B.open_target.mem_nhds hxB,
        hcont.eventually (lt_mem_nhds hr)] with y hy hyB hpy
      rw [hval]
      refine (sub_le_sub_left (Real.log_le_log (show 0 < dist p y from hpy) ?_) _).trans hy
      unfold ρ c
      rw [hd, hd]
      exact hmajor y hyB
    have hl := K.log_support_trace hf B.open_target hxB hs (by rwa [hval])
      hu (norm_pos_iff.mpr hv0) hV hg hdV h₁ h₂
    rw [hval, hvnorm] at hl
    refine ⟨hl.1, (mul_le_mul_iff_of_pos_right hr).mp ?_⟩
    unfold A
    linarith only [hl.2]
  refine ⟨(htest (1 / 2) (by norm_num) le_rfl).1, ?_⟩
  by_contra! hpos
  have hA : 0 < A := mul_pos (by positivity) hpos
  let δ := min (A / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hh : δ ≤ 1 / 2 := min_le_right _ _
  have he : δ ≤ A / 4 := min_le_left _ _
  nlinarith only [hA, he, (htest δ hδ hh).2,
    mul_le_mul_of_nonneg_left hh hA.le]

end KahlerRigidity.Liu.ParallelComplexStructure
