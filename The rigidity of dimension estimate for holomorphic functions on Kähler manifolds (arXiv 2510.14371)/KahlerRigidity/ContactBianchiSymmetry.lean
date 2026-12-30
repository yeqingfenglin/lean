import KahlerRigidity.ContactBianchiLinear
import KahlerRigidity.HolomorphicPolarization

/-! # Kähler symmetries of the first covariant derivative -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "T" => TangentSpace (𝓡 n)
local notation "I₀" => 𝓡 n

/-- A field with zero covariant derivative at a fixed point. -/
structure NormalExtension (D : LeviCivitaData g) (x : X) where
  f : (y : X) → TangentSpace (𝓡 n) y
  smooth : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% f) x
  flat : ∀ a, D.connection f x a = 0

/-- Extension by radial parallel translation. -/
theorem normal_extension (D : LeviCivitaData g) (x : X) (v : T x) :
    ∃ W : NormalExtension D x, W.f x = v := by
  obtain ⟨W,hs,hv,h⟩ := normal_field D x v
  exact ⟨⟨W,hs.self_of_nhds,h⟩,hv⟩

variable {x : X}

/-- Parallelism of the complex structure preserves normal extensions. -/
def normalJ (V : NormalExtension D x) : NormalExtension D x where
  f y := K.J y (V.f y)
  smooth := K.smooth _ _ V.smooth
  flat a := by rw [K.parallel _ _ V.smooth, V.flat, map_zero]

/-- Covariant differentiation of a curvature evaluation in normal extensions. -/
theorem normal_dR (a : T x) (U V W Z : NormalExtension D x) :
    dR D x a (U.f x) (V.f x) (W.f x) (Z.f x) =
      mvfderiv I₀ (fun y => D.curvatureTensor y (U.f y) (V.f y) (W.f y) (Z.f y)) x a := by
  let F : Fin 4 → NormalExtension D x := ![U,V,W,Z]
  have h := normal_tensor_derivative D D.riemannEvaluation_isSmooth_manifold x a
    (fun i => (F i).f) (fun i => (F i).smooth) (fun i => (F i).flat a)
  have he (y : X) : (fun i => (F i).f y) = ![U.f y,V.f y,W.f y,Z.f y] := by
    funext i
    fin_cases i <;> rfl
  simp only [he,Matrix.Fin.cons_vecCons] at h
  exact h

/-- Covariant differentiation of the first curvature derivative. -/
theorem normal_ddR (a : T x) (B U V W Z : NormalExtension D x) :
    ddR D x a (B.f x) (U.f x) (V.f x) (W.f x) (Z.f x) =
      mvfderiv I₀ (fun y => dR D y (B.f y) (U.f y) (V.f y) (W.f y) (Z.f y)) x a := by
  let F : Fin 5 → NormalExtension D x := ![B,U,V,W,Z]
  have h := normal_tensor_derivative D (smooth_dR D) x a (fun i => (F i).f)
    (fun i => (F i).smooth) (fun i => (F i).flat a)
  have he (y : X) : (fun i => (F i).f y) = ![B.f y,U.f y,V.f y,W.f y,Z.f y] := by
    funext i
    fin_cases i <;> rfl
  simp only [he,Matrix.Fin.cons_vecCons] at h
  exact h

theorem normal_dR_smooth (B U V W Z : NormalExtension D x) :
    ContMDiffAt I₀ 𝓘(ℝ,ℝ) ∞
      (fun y => dR D y (B.f y) (U.f y) (V.f y) (W.f y) (Z.f y)) x := by
  let F : Fin 5 → NormalExtension D x := ![B,U,V,W,Z]
  have h := (smooth_dR D).contMDiffAt_apply (X := fun i => (F i).f)
    (x := x) (fun i => (F i).smooth)
  have he (y : X) : (fun i => (F i).f y) = ![B.f y,U.f y,V.f y,W.f y,Z.f y] := by
    funext i
    fin_cases i <;> rfl
  simp only [he] at h
  exact h

theorem dR_pair_swap (D : LeviCivitaData g) (x : X) (a u v w z : T x) :
    dR D x a u v w z = dR D x a w z u v :=
  D.covariantTensorDerivative_riemannEvaluation_pair_swap
    D.intrinsicCurvatureTensorCalculus x a u v w z

theorem dR_skew_first (D : LeviCivitaData g) (x : X) (a u v w z : T x) :
    dR D x a u v w z = - dR D x a v u w z :=
  D.covariantTensorDerivative_riemannEvaluation_skew_first
    D.intrinsicCurvatureTensorCalculus x a u v w z

theorem dR_skew_last (D : LeviCivitaData g) (x : X) (a u v w z : T x) :
    dR D x a u v w z = - dR D x a u v z w :=
  D.covariantTensorDerivative_riemannEvaluation_skew_last
    D.intrinsicCurvatureTensorCalculus x a u v w z

theorem dR_rotate_pair (x : X) (a u v w z : T x) :
    dR D x a u v (K.J x w) (K.J x z) = dR D x a u v w z := by
  obtain ⟨U,rfl⟩ := normal_extension D x u
  obtain ⟨V,rfl⟩ := normal_extension D x v
  obtain ⟨W,rfl⟩ := normal_extension D x w
  obtain ⟨Z,rfl⟩ := normal_extension D x z
  refine (normal_dR a U V (K.normalJ W) (K.normalJ Z)).trans
    (Eq.trans ?_ (normal_dR a U V W Z).symm)
  apply congrArg (fun f : X → ℝ => mvfderiv I₀ f x a)
  funext y
  exact K.rotate_pair y _ _ _ _

theorem dR_swap_J_last (x : X) (a u v w z : T x) :
    dR D x a u v w (K.J x z) = dR D x a u v z (K.J x w) := by
  obtain ⟨U,rfl⟩ := normal_extension D x u
  obtain ⟨V,rfl⟩ := normal_extension D x v
  obtain ⟨W,rfl⟩ := normal_extension D x w
  obtain ⟨Z,rfl⟩ := normal_extension D x z
  refine (normal_dR a U V W (K.normalJ Z)).trans
    (Eq.trans ?_ (normal_dR a U V Z (K.normalJ W)).symm)
  apply congrArg (fun f : X → ℝ => mvfderiv I₀ f x a)
  funext y
  exact K.swap_J_last y _ _ _ _

theorem dR_swap_J_first (x : X) (a u v w z : T x) :
    dR D x a u (K.J x v) w z = dR D x a v (K.J x u) w z := by
  rw [dR_pair_swap, K.dR_swap_J_last, dR_pair_swap D x a w]

/-- The differential Bianchi identity, in the indexing convention of `dR`. -/
theorem dR_bianchi (D : LeviCivitaData g) (x : X) (a u v w z : T x) :
    dR D x a u v w z + dR D x u v a w z + dR D x v a u w z = 0 := by
  unfold dR
  rw [D.covariantTensorDerivative_riemannEvaluation_eq_inner_extend
    D.intrinsicCurvatureTensorCalculus,
    D.covariantTensorDerivative_riemannEvaluation_eq_inner_extend
      D.intrinsicCurvatureTensorCalculus,
    D.covariantTensorDerivative_riemannEvaluation_eq_inner_extend
      D.intrinsicCurvatureTensorCalculus]
  exact D.second_bianchi_inner_on_fields_local w
    (FiberBundle.contMDiffAt_extend _ _ a)
    (FiberBundle.contMDiffAt_extend _ _ u)
    (FiberBundle.contMDiffAt_extend _ _ v)
    (FiberBundle.contMDiffAt_extend _ _ z)

end KahlerRigidity.Liu.ParallelComplexStructure
