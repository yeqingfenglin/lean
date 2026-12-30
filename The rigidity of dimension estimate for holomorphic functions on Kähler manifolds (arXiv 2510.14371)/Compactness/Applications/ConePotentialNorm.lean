import Applications.ConePotentialDbar
import KahlerRigidity.PlaneLaplacian

/-!
# The Hermitian part of the Hessian error

We measure the squared Hilbert–Schmidt norm of the endomorphism
obtained by subtracting twice the identity from the real Hermitian
Hessian. It dominates every diagonal defect and is itself bounded by
four times the real Hessian error.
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

open private operator_energy sum_energy from Applications.ConePotentialDbar

def complexError (u : X → ℝ) (x : X) : T x →L[ℝ] T x :=
  K.planeOperator u x - (2:ℝ) • ContinuousLinearMap.id ℝ _

def complexEnergy (u : X → ℝ) (x : X) : ℝ :=
  let b := g.orthonormalBasis x
  ∑ i, g.inner x (complexError K u x (b i)) (complexError K u x (b i))

def regularizedError (ε : ℝ) (u : X → ℝ) (x : X) : ℝ :=
  Real.sqrt (ε + complexEnergy K u x)

private theorem inner_nn (g : RiemannianMetric (m+1) X) (x : X) (v : T x) :
    0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (g.pos x v hv).le

theorem complexEnergy_nonneg (u : X → ℝ) (x : X) :
    0 ≤ complexEnergy K u x := Finset.sum_nonneg fun _ _ => inner_nn _ _ _

theorem regularizedError_pos (hε : 0 < ε) (u : X → ℝ) (x : X) :
    0 < regularizedError K ε u x :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (complexEnergy_nonneg K u x))

theorem regularizedError_sq (hε : 0 < ε) (u : X → ℝ) (x : X) :
    (regularizedError K ε u x)^2 = ε + complexEnergy K u x :=
  Real.sq_sqrt (add_nonneg hε.le (complexEnergy_nonneg K u x))

theorem complexError_inner (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (x : X) (v w : T x) :
    g.inner x (complexError K u x v) w =
      K.planeForm u x v w - 2 * g.inner x v w := by
  simp only [complexError,sub_apply,smul_apply,ContinuousLinearMap.id_apply,
    map_sub,map_smul,smul_eq_mul,K.planeOperator_inner hu]

theorem complexError_eigen (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    {x : X} {v : T x} {c : ℝ} (hv : K.PlaneEigen u x v c) :
    complexError K u x v = (c-2) • v := by
  apply (g.inner_isInvertible x).injective
  ext w
  rw [complexError_inner K hu,hv w,map_smul,smul_apply,smul_eq_mul,sub_mul]

private theorem change_basis (g : RiemannianMetric (m+1) X) (x : X) (A : T x →L[ℝ] T x) :
    letI : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (T x)),
      ∑ i, g.inner x (A (b i)) (A (b i)) =
      ∑ i, g.inner x (A (g.orthonormalBasis x i)) (A (g.orthonormalBasis x i)) := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro ι _ b
  let B : T x →ₗ[ℝ] T x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun v w => g.inner x (A v) (A w))
      (fun _ _ _ => by simp only [map_add,add_apply])
      (fun _ _ _ => by simp only [map_smul,smul_apply,smul_eq_mul])
      (fun _ _ _ => by simp only [map_add])
      (fun _ _ _ => by simp only [map_smul,smul_eq_mul])
  exact bilinear_sum_orthonormalBasis_eq B b (g.orthonormalBasis x)

theorem complexEnergy_basis (u : X → ℝ) (x : X) :
    letI : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (T x)),
      ∑ i, g.inner x (complexError K u x (b i)) (complexError K u x (b i)) =
        complexEnergy K u x := change_basis g x _

theorem complexEnergy_eigenbasis (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (x : X) :
    letI : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (T x))
      (c : ι → ℝ), (∀ i, K.PlaneEigen u x (b i) (c i)) →
        complexEnergy K u x = ∑ i, (c i - 2)^2 := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro ι _ b c hc
  rw [← complexEnergy_basis K u x b]
  apply Finset.sum_congr rfl
  intro i _
  have hi : g.inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow]
  rw [complexError_eigen K hu (hc i)]
  simp only [map_smul,smul_apply,smul_eq_mul,hi,mul_one,pow_two]

theorem complexEnergy_le (u : X → ℝ) (x : X) :
    complexEnergy K u x ≤ 4 * hessianError D u x := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := D.connection (D.gradient u) x - ContinuousLinearMap.id ℝ _
  let B := fun v : T x => g.inner x (A v) (A v)
  let b := g.orthonormalBasis x
  obtain ⟨c,hc⟩ := K.plane_rotated_basis x b
  have he (v : T x) : complexError K u x v = A v + K.J x (-A (K.J x v)) := by
    change D.connection (D.gradient u) x v -
        K.J x (D.connection (D.gradient u) x (K.J x v)) - (2:ℝ) • v = _
    simp only [A,sub_apply,ContinuousLinearMap.id_apply,map_neg,map_sub,K.sq,two_smul]
    abel
  have hp (v : T x) :
      g.inner x (complexError K u x v) (complexError K u x v) ≤
      2 * B v + 2 * B (K.J x v) := by
    rw [he]
    apply le_trans (sum_energy (A v) (K.J x (-A (K.J x v))))
    change 2 * B v + 2 * g.inner x (K.J x (-A (K.J x v))) (K.J x (-A (K.J x v))) ≤ _
    rw [K.isometry,map_neg (g.inner x _),g.symm x (-A (K.J x v)),map_neg (g.inner x _),neg_neg]
  have hs : ∑ i, B (K.J x (b i)) = hessianError D u x := by
    simp_rw [← hc]
    exact change_basis g x A c
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hp (b i)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hs]
  change 2 * hessianError D u x + 2 * hessianError D u x ≤ _
  linarith

theorem complexEnergy_diagonal (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (x : X) :
    letI : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (T x)),
      ∑ i, (K.planeTrace u x (b i) - 2)^2 ≤ complexEnergy K u x := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro ι _ b
  rw [← complexEnergy_basis K u x b]
  apply Finset.sum_le_sum
  intro i _
  have hi : g.inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow]
  have h : (g.inner x (complexError K u x (b i)) (b i))^2 ≤
      g.inner x (complexError K u x (b i)) (complexError K u x (b i)) *
        g.inner x (b i) (b i) := by
    rw [pow_two]
    exact real_inner_mul_inner_self_le (complexError K u x (b i)) (b i)
  rw [complexError_inner K hu,hi,mul_one,mul_one] at h
  exact h

theorem planeTrace_lower (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (hε : 0 < ε)
    {x : X} {δ : ℝ} (h : regularizedError K ε u x ≤ δ) (v : T x) :
    (2 - δ) * g.inner x v v ≤ K.planeTrace u x v := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hδ := (regularizedError_pos K hε u x).trans_le h
  have he : complexEnergy K u x ≤ δ^2 := by
    have hs := pow_le_pow_left₀ (regularizedError_pos K hε u x).le h 2
    rw [regularizedError_sq K hε] at hs
    linarith
  let A := complexError K u x
  have hA : g.inner x (A v) (A v) ≤ g.inner x v v * δ^2 :=
    (operator_energy A (g.orthonormalBasis x) v).trans
      (mul_le_mul_of_nonneg_left he (inner_nn _ _ _))
  have h' : 0 ≤ g.inner x (A v + δ • v) (A v + δ • v) := inner_nn _ _ _
  simp only [map_add,map_smul,smul_apply,smul_eq_mul,add_apply,g.symm x v (A v)] at h'
  have heq : g.inner x (A v) v = K.planeTrace u x v - 2*g.inner x v v :=
    complexError_inner K hu x v v
  rw [heq] at h'
  apply le_of_mul_le_mul_left _ hδ
  linarith only [h',hA]

end CheegerColding.ConePotential
