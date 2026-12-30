import Applications.ConePotentialFrame
import KahlerRigidity.CheegerColding.DistanceBarrier

/-!
# Subharmonicity of the regularized Hermitian defect

At x we diagonalize the Hermitian Hessian and transport its eigenbasis
by radial parallel translation. The scalar pairing with the frozen
diagonal is a lower support for the regularized norm. The Laplacian of
that support is nonnegative by symmetrizing the curvature action.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

variable {u : X → ℝ} {ε : ℝ}

open private laplacian_sum from KahlerRigidity.CheegerColding.DistanceBarrier

private theorem support_bound {ι : Type} [Fintype ι] (a b : ι → ℝ)
    {ε B : ℝ} (hε : 0 < ε) (hb : ∑ i, (b i)^2 ≤ B) :
    ε + ∑ i, a i * b i ≤
      Real.sqrt (ε + ∑ i, (a i)^2) * Real.sqrt (ε + B) := by
  have h₁ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have h₂ : 2 * ∑ i, a i * b i ≤ ∑ i, (a i)^2 + ∑ i, (b i)^2 := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (a i - b i)]
  have h₃ : 0 ≤ ∑ i, (a i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₄ : 0 ≤ ∑ i, (b i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (add_nonneg hε.le (h₄.trans hb))]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_right hb ε) (add_nonneg hε.le h₃))
  nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ hε.le]

private theorem curvature_pairing {ι : Type} [Fintype ι] (a : ι → ℝ)
    (B : ι → ι → ℝ) (hB : ∀ i j, 0 ≤ B i j) (hs : ∀ i j, B i j = B j i) :
    0 ≤ ∑ i, (a i - 2) * ∑ j, (a i - a j) * B j i := by
  let A := fun i j => (a i - 2) * ((a i - a j) * B j i)
  have hp : 0 ≤ ∑ i, ∑ j, (A i j + A j i) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    have he : A i j + A j i = (a i - a j)^2 * B i j := by
      unfold A
      rw [hs j i]
      ring
    rw [he]
    exact mul_nonneg (sq_nonneg _) (hB i j)
  simp only [Finset.sum_add_distrib] at hp
  have he : (∑ i, ∑ j, A j i) = ∑ i, ∑ j, A i j := Finset.sum_comm
  rw [he] at hp
  simp_rw [Finset.mul_sum]
  change 0 ≤ ∑ i, ∑ j, A i j
  linarith only [hp]

private theorem planeTrace_constant (K : ParallelComplexStructure D)
    (c : ℝ) (x : X) (v : T x) : K.planeTrace (fun _ => c) x v = 0 := by
  simp [planeTrace,LeviCivitaData.hessian,LeviCivitaData.hessianOnFields,mvfderiv_const]

private theorem diagonal_test (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    (x : X) (V : (y : X) → T y) (hV : SmoothField V x)
    (h₁ : ∀ a, D.connection V x a = 0)
    (h₂ : ∀ a, D.connection
      (D.covariantDerivativeOnFields (FiberBundle.extend E a) V) x a = 0) :
    ∃ F : X → ℝ, ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ F ∧
      (∀ᶠ y in 𝓝 x, F y = K.planeTrace u y (V y) - 2) ∧
      D.laplacian F x = D.tensorLaplacian (K.planeTensor u) x ![V x,V x] := by
  have hs : SmoothGerm (m+1) (fun y => K.planeTrace u y (V y)) x :=
    planeForm_field_smooth K hu hV hV
  obtain ⟨H,hH,he⟩ := hs.extend
  have ht := D.tensorLaplacian_eq_laplacian_of_zero_jets (K.planeTensor_smooth hu)
    (fun _ => V) x (fun _ => hV.self_of_nhds) (fun _ => h₁) (fun _ => h₂)
  have hv : (fun _ : Fin 2 => V x) = ![V x,V x] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at ht
  refine ⟨fun y => -2 + H y,contMDiff_const.add hH,?_,?_⟩
  · filter_upwards [he] with y hy
    rw [hy,sub_eq_add_neg,add_comm]
  · rw [D.laplacian_const_add_at (hH x),D.laplacian_eq_of_eventuallyEq he]
    exact ht.symm

/-- Constant scalar Laplacian removes the source term in the Hermitian
Hessian equation. -/
theorem regularizedError_subharmonic (hb : K.NonnegativeBisectional)
    (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (hε : 0 < ε) {x : X} {a : ℝ}
    (hΔ : D.laplacian u =ᶠ[𝓝 x] fun _ => a) :
    0 ≤ D.laplacian (regularizedError K ε u) x := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨b,c,hc⟩ := K.plane_eigenbasis hu x
  obtain ⟨V,h₀,hV,h₁,h₂,hbasis⟩ := radial_frame D x b
  choose F hF he hL using fun i => diagonal_test K hu x (V i) (hV i) (h₁ i) (h₂ i)
  let A := fun y => ∑ i, (c i - 2) * F i y
  let G := regularizedError K ε u
  have hs (i) : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (fun y => (c i - 2) * F i y) :=
    contMDiff_const.mul (hF i)
  have hA : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ A := ContMDiff.sum fun i _ => hs i
  have hG : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ G := regularizedError_smooth K hu hε
  have hval (i) : F i x = c i - 2 := by
    rw [(he i).self_of_nhds,h₀]
    have hi : g.inner x (b i) (b i) = 1 := by
      change inner ℝ (b i) (b i) = 1
      rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow]
    change K.planeForm u x (b i) (b i) - 2 = _
    rw [hc i _,hi,mul_one]
  have hmax : IsLocalMax (fun y => A y - G x * G y) x := by
    have hx : G x * G x = ε + A x := by
      unfold G A
      rw [← pow_two,regularizedError_sq K hε,complexEnergy_eigenbasis K hu x b c hc]
      simp only [hval,pow_two]
    filter_upwards [hbasis,eventually_all.mpr he] with y hy hFy
    obtain ⟨e,hv⟩ := hy
    have hdiag : ∑ i, (F i y)^2 ≤ complexEnergy K u y := by
      simp_rw [hFy,hv]
      exact complexEnergy_diagonal K hu y e
    have h := support_bound (fun i => c i - 2) (fun i => F i y) hε hdiag
    rw [← complexEnergy_eigenbasis K hu x b c hc] at h
    change ε + A y ≤ G x * G y at h
    change A y - G x * G y ≤ A x - G x * G x
    linarith only [hx,h]
  have hpos : 0 ≤ D.laplacian A x := by
    let B := fun i j => D.curvatureTensor x (b i) (K.J x (b i)) (b j) (K.J x (b j))
    have ht (i) : D.laplacian (F i) x = ∑ j, (c i - c j) * B j i := by
      rw [hL,h₀,K.planeTensor_laplacian hu (hc i) b c hc,
        K.planeTrace_local hΔ,planeTrace_constant,zero_add]
    unfold A
    rw [laplacian_sum D Finset.univ hs]
    simp_rw [D.laplacian_const_mul,ht]
    exact curvature_pairing c B (fun i j => hb x _ _) (fun i j => D.curvatureTensor_pair_swap x _ _ _ _)
  have hg : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (fun y => G x * G y) := contMDiff_const.mul hG
  have h := D.laplacian_nonpos_of_isLocalMax (hA.sub hg) hmax
  change D.laplacian (fun y => A y - G x * G y) x ≤ 0 at h
  rw [D.laplacian_sub hA hg,D.laplacian_const_mul] at h
  exact nonneg_of_mul_nonneg_right (hpos.trans (sub_nonpos.mp h)) (regularizedError_pos K hε u x)

end CheegerColding.ConePotential
