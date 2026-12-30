import KahlerRigidity.ContactBianchiSymmetry

/-! # Symmetries and commutation of the second derivative of Kähler curvature -/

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


theorem ddR_pair_swap (D : LeviCivitaData g) (x : X) (a b u v w z : T x) :
    ddR D x a b u v w z = ddR D x a b w z u v := by
  obtain ⟨B,rfl⟩ := normal_extension D x b
  obtain ⟨U,rfl⟩ := normal_extension D x u
  obtain ⟨V,rfl⟩ := normal_extension D x v
  obtain ⟨W,rfl⟩ := normal_extension D x w
  obtain ⟨Z,rfl⟩ := normal_extension D x z
  refine (normal_ddR a B U V W Z).trans
    (Eq.trans ?_ (normal_ddR a B W Z U V).symm)
  apply congrArg (fun f : X → ℝ => mvfderiv I₀ f x a)
  funext y
  exact dR_pair_swap D y _ _ _ _ _

theorem ddR_skew_first (D : LeviCivitaData g) (x : X) (a b u v w z : T x) :
    ddR D x a b u v w z = - ddR D x a b v u w z := by
  obtain ⟨B,rfl⟩ := normal_extension D x b
  obtain ⟨U,rfl⟩ := normal_extension D x u
  obtain ⟨V,rfl⟩ := normal_extension D x v
  obtain ⟨W,rfl⟩ := normal_extension D x w
  obtain ⟨Z,rfl⟩ := normal_extension D x z
  refine (normal_ddR a B U V W Z).trans
    (Eq.trans ?_ (congrArg Neg.neg (normal_ddR a B V U W Z).symm))
  rw [← neg_apply, ← mvfderiv_neg]
  apply congrArg (fun f : X → ℝ => mvfderiv I₀ f x a)
  funext y
  exact dR_skew_first D y _ _ _ _ _

theorem ddR_swap_J_first (x : X) (a b u v w z : T x) :
    ddR D x a b u (K.J x v) w z = ddR D x a b v (K.J x u) w z := by
  obtain ⟨B,rfl⟩ := normal_extension D x b
  obtain ⟨U,rfl⟩ := normal_extension D x u
  obtain ⟨V,rfl⟩ := normal_extension D x v
  obtain ⟨W,rfl⟩ := normal_extension D x w
  obtain ⟨Z,rfl⟩ := normal_extension D x z
  refine (normal_ddR a B U (K.normalJ V) W Z).trans
    (Eq.trans ?_ (normal_ddR a B V (K.normalJ U) W Z).symm)
  apply congrArg (fun f : X → ℝ => mvfderiv I₀ f x a)
  funext y
  exact K.dR_swap_J_first y _ _ _ _ _

theorem ddR_rotate_first (x : X) (a b u v w z : T x) :
    ddR D x a b (K.J x u) (K.J x v) w z = ddR D x a b u v w z := by
  obtain ⟨B,rfl⟩ := normal_extension D x b
  obtain ⟨U,rfl⟩ := normal_extension D x u
  obtain ⟨V,rfl⟩ := normal_extension D x v
  obtain ⟨W,rfl⟩ := normal_extension D x w
  obtain ⟨Z,rfl⟩ := normal_extension D x z
  refine (normal_ddR a B (K.normalJ U) (K.normalJ V) W Z).trans
    (Eq.trans ?_ (normal_ddR a B U V W Z).symm)
  apply congrArg (fun f : X → ℝ => mvfderiv I₀ f x a)
  funext y
  change dR D y _ (K.J y (U.f y)) (K.J y (V.f y)) _ _ = dR D y _ _ _ _ _
  rw [dR_pair_swap, K.dR_rotate_pair, dR_pair_swap]

/-- The second Bianchi identity differentiated once more in direction `a`. -/
theorem ddR_bianchi (D : LeviCivitaData g) (x : X) (a b u v w z : T x) :
    ddR D x a b u v w z + ddR D x a u v b w z + ddR D x a v b u w z = 0 := by
  obtain ⟨B,rfl⟩ := normal_extension D x b
  obtain ⟨U,rfl⟩ := normal_extension D x u
  obtain ⟨V,rfl⟩ := normal_extension D x v
  obtain ⟨W,rfl⟩ := normal_extension D x w
  obtain ⟨Z,rfl⟩ := normal_extension D x z
  let F := fun A B C : NormalExtension D x =>
    fun y => dR D y (A.f y) (B.f y) (C.f y) (W.f y) (Z.f y)
  have hF (A B C) : MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (F A B C) x :=
    (normal_dR_smooth A B C W Z).mdifferentiableAt (by simp)
  have he : F B U V + F U V B + F V B U = 0 :=
    funext fun y => dR_bianchi D y _ _ _ _ _
  have h := congrArg (fun f : X → ℝ => mvfderiv I₀ f x a) he
  rw [mvfderiv_add ((hF B U V).add (hF U V B)) (hF V B U),
    mvfderiv_add (hF B U V) (hF U V B),add_apply,add_apply,mvfderiv_zero,zero_apply] at h
  rw [normal_ddR,normal_ddR,normal_ddR]
  exact h

/-- The curvature action on all four slots, with the derivative slots
ordered from the outside in. -/
theorem ddR_commutator (D : LeviCivitaData g) (x : X) (a b u v w z : T x) :
    ddR D x a b u v w z - ddR D x b a u v w z =
      -(D.curvatureTensor x (D.curvature x a b u) v w z +
        D.curvatureTensor x u (D.curvature x a b v) w z +
        D.curvatureTensor x u v (D.curvature x a b w) z +
        D.curvatureTensor x u v w (D.curvature x a b z)) := by
  have h := D.covariantTensorDerivative_commutator D.riemannEvaluation_isSmooth_manifold
    x a b ![u,v,w,z]
  simp only [Matrix.Fin.cons_vecCons, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, riemannEvaluation] at h
  simp only [add_assoc]
  exact h

end KahlerRigidity.Liu.ParallelComplexStructure
