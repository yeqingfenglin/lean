import KahlerRigidity.PlaneLaplacianCodazzi

/-!
# Exchange of two complex directions in the second derivative

Taking the Codazzi identity once more and commuting the two derivative
slots produces a difference of eigenvalues multiplied by the
holomorphic bisectional curvature.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "T" => TangentSpace (𝓡 n)
local notation "I₀" => 𝓡 n

variable {f : X → ℝ}

/-- Eigenvector equation for the Hermitian part of the Hessian. -/
def PlaneEigen (f : X → ℝ) (x : X) (u : T x) (c : ℝ) : Prop :=
  ∀ v, K.planeForm f x u v = c * g.inner x u v

theorem planeEigen_rotate (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) {x : X} {u : T x}
    {c : ℝ} (hu : K.PlaneEigen f x u c) : K.PlaneEigen f x (K.J x u) c := by
  intro v
  have he : K.J x (-(K.J x v)) = v := by rw [map_neg,K.sq,neg_neg]
  rw [← he,K.planeForm_rotate hf,hu _,K.isometry]

theorem plane_normal_derivative (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f)
    {x : X} (B U V : NormalExtension D x) :
    ContMDiffAt I₀ 𝓘(ℝ,ℝ) ∞ (fun y => K.planeD f y (B.f y) (U.f y) (V.f y)) x ∧
    ∀ a, K.planeDD f x a (B.f x) (U.f x) (V.f x) =
      mvfderiv I₀ (fun y => K.planeD f y (B.f y) (U.f y) (V.f y)) x a := by
  let W : Fin 3 → NormalExtension D x := ![B,U,V]
  have he (y : X) : (fun i => (W i).f y) = ![B.f y,U.f y,V.f y] := by
    funext i
    fin_cases i <;> rfl
  have h := K.planeD_smooth hf
  constructor
  · simpa only [he,planeD] using h.contMDiffAt_apply (X := fun i => (W i).f)
      (x := x) (fun i => (W i).smooth)
  · intro a
    simpa only [he,Matrix.Fin.cons_vecCons,planeD,planeDD] using normal_tensor_derivative D h x a
      (fun i => (W i).f) (fun i => (W i).smooth) (fun i => (W i).flat a)

theorem plane_codazzi_second (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f)
    (x : X) (a u v : T x) :
    K.planeDD f x a u v v =
      K.planeDD f x a v u v + K.planeDD f x a (K.J x v) u (K.J x v) := by
  obtain ⟨U,rfl⟩ := normal_extension D x u
  obtain ⟨V,rfl⟩ := normal_extension D x v
  have h := K.plane_normal_derivative hf V U V
  have h' := K.plane_normal_derivative hf (K.normalJ V) U (K.normalJ V)
  have he := (K.plane_normal_derivative hf U V V).2 a
  let A := fun y => K.planeD f y (V.f y) (U.f y) (V.f y)
  let B := fun y => K.planeD f y (K.J y (V.f y)) (U.f y) (K.J y (V.f y))
  have eq : (fun y => K.planeD f y (U.f y) (V.f y) (V.f y)) = A + B :=
    funext fun y => K.plane_codazzi hf y _ _
  rw [eq] at he
  have hA : MDifferentiableAt I₀ 𝓘(ℝ,ℝ) A x := h.1.mdifferentiableAt (by simp)
  have hB : MDifferentiableAt I₀ 𝓘(ℝ,ℝ) B x := h'.1.mdifferentiableAt (by simp)
  rw [mvfderiv_add hA hB,add_apply] at he
  exact he.trans (congrArg₂ (· + ·) (h.2 a).symm (h'.2 a).symm)

theorem planeDD_symm (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f)
    (x : X) (a b u v : T x) :
    K.planeDD f x a b u v = K.planeDD f x a b v u := by
  obtain ⟨B,rfl⟩ := normal_extension D x b
  obtain ⟨U,rfl⟩ := normal_extension D x u
  obtain ⟨V,rfl⟩ := normal_extension D x v
  rw [(K.plane_normal_derivative hf B U V).2 a,(K.plane_normal_derivative hf B V U).2 a]
  apply congrArg (fun F : X → ℝ => mvfderiv I₀ F x a)
  funext y
  exact K.planeD_symm hf y _ _ _

theorem planeDD_commute (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f)
    (x : X) (a b u v : T x) :
    K.planeDD f x a b u v - K.planeDD f x b a u v =
      -(K.planeForm f x (D.curvature x a b u) v +
        K.planeForm f x u (D.curvature x a b v)) := by
  have h := D.covariantTensorDerivative_commutator (K.planeTensor_smooth hf) x a b ![u,v]
  simp only [Matrix.Fin.cons_vecCons,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,planeTensor] at h
  exact h

theorem planeDD_eigen (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f)
    {x : X} {a b : T x} {c d : ℝ}
    (ha : K.PlaneEigen f x a c) (hb : K.PlaneEigen f x b d) :
    K.planeDD f x a b a b - K.planeDD f x b a b a =
      (d-c) * D.curvatureTensor x a b a b := by
  rw [K.planeDD_symm hf x b a b a,K.planeDD_commute hf,K.planeForm_symm hf,
    hb _,ha _,g.symm x b,g.symm x a]
  change -(d * D.curvatureTensor x a b b a + c * D.curvatureTensor x a b a b) = _
  rw [D.curvatureTensor_swap_last]
  ring

/-- In a diagonal frame the curvature action is the graph Laplacian
of the eigenvalues, with bisectional curvatures as coefficients. -/
theorem planeDD_exchange (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f)
    {x : X} {a b : T x} {c d : ℝ}
    (ha : K.PlaneEigen f x a c) (hb : K.PlaneEigen f x b d) :
    K.planeDD f x a a b b + K.planeDD f x (K.J x a) (K.J x a) b b =
      K.planeDD f x b b a a + K.planeDD f x (K.J x b) (K.J x b) a a +
      2 * ((d-c) * D.curvatureTensor x a (K.J x a) b (K.J x b)) := by
  have ha' := K.planeEigen_rotate hf ha
  have hb' := K.planeEigen_rotate hf hb
  have h₁ := K.planeDD_eigen hf ha hb
  have h₂ := K.planeDD_eigen hf ha' hb
  have h₃ := K.planeDD_eigen hf ha hb'
  have h₄ := K.planeDD_eigen hf ha' hb'
  rw [K.rotate_pair,D.curvatureTensor_pair_swap,K.rotate_pair,D.curvatureTensor_pair_swap] at h₄
  have he : D.curvatureTensor x a (K.J x b) a (K.J x b) =
      D.curvatureTensor x (K.J x a) b (K.J x a) b := by
    rw [K.swap_J_first,D.curvatureTensor_pair_swap,K.swap_J_first x a,
      D.curvatureTensor_swap_first,D.curvatureTensor_swap_last,neg_neg]
  rw [he] at h₃
  rw [K.plane_codazzi_second hf,K.plane_codazzi_second hf,
    K.plane_codazzi_second hf,K.plane_codazzi_second hf,K.bisectional_eq_sum]
  linarith only [h₁,h₂,h₃,h₄]

end KahlerRigidity.Liu.ParallelComplexStructure
