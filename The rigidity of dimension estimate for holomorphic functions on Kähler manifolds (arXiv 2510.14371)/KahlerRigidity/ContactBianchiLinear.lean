import KahlerRigidity.ContactBianchiNormal

/-! # Multilinearity of the first curvature derivative

The direction has index 0, followed by the four curvature slots.
-/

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

private theorem dR_slot₀ (D : LeviCivitaData g) (x : X) (u v w z : T x) :
    ∃ L : T x →ₗ[ℝ] ℝ, ∀ b, dR D x b u v w z = L b := by
  obtain ⟨A,hA⟩ := (smooth_dR D).1 x
  refine ⟨A.toLinearMap ![0,u,v,w,z] 0,fun b => ?_⟩
  have he : Function.update ![0,u,v,w,z] (0 : Fin 5) b = ![b,u,v,w,z] := by
    funext j
    fin_cases j <;> rfl
  exact (hA _).trans (congrArg A he.symm)

theorem dR_add₀ (D : LeviCivitaData g) (x : X) (a b u v w z : T x) :
    dR D x (a + b) u v w z = dR D x a u v w z + dR D x b u v w z := by
  obtain ⟨L,h⟩ := dR_slot₀ D x u v w z
  rw [h,h,h,map_add]

theorem dR_smul₀ (D : LeviCivitaData g) (x : X) (t : ℝ) (a u v w z : T x) :
    dR D x (t • a) u v w z = t * dR D x a u v w z := by
  obtain ⟨L,h⟩ := dR_slot₀ D x u v w z
  rw [h,h,map_smul,smul_eq_mul]

theorem dR_zero₀ (D : LeviCivitaData g) (x : X) (u v w z : T x) :
    dR D x 0 u v w z = 0 := by
  obtain ⟨L,h⟩ := dR_slot₀ D x u v w z
  rw [h,map_zero]

private theorem dR_slot₁ (D : LeviCivitaData g) (x : X) (a v w z : T x) :
    ∃ L : T x →ₗ[ℝ] ℝ, ∀ b, dR D x a b v w z = L b := by
  obtain ⟨A,hA⟩ := (smooth_dR D).1 x
  refine ⟨A.toLinearMap ![a,0,v,w,z] 1,fun b => ?_⟩
  have he : Function.update ![a,0,v,w,z] (1 : Fin 5) b = ![a,b,v,w,z] := by
    funext j
    fin_cases j <;> rfl
  exact (hA _).trans (congrArg A he.symm)

theorem dR_add₁ (D : LeviCivitaData g) (x : X) (a u b v w z : T x) :
    dR D x a (u + b) v w z = dR D x a u v w z + dR D x a b v w z := by
  obtain ⟨L,h⟩ := dR_slot₁ D x a v w z
  rw [h,h,h,map_add]

theorem dR_smul₁ (D : LeviCivitaData g) (x : X) (t : ℝ) (a u v w z : T x) :
    dR D x a (t • u) v w z = t * dR D x a u v w z := by
  obtain ⟨L,h⟩ := dR_slot₁ D x a v w z
  rw [h,h,map_smul,smul_eq_mul]

theorem dR_zero₁ (D : LeviCivitaData g) (x : X) (a v w z : T x) :
    dR D x a 0 v w z = 0 := by
  obtain ⟨L,h⟩ := dR_slot₁ D x a v w z
  rw [h,map_zero]

private theorem dR_slot₂ (D : LeviCivitaData g) (x : X) (a u w z : T x) :
    ∃ L : T x →ₗ[ℝ] ℝ, ∀ b, dR D x a u b w z = L b := by
  obtain ⟨A,hA⟩ := (smooth_dR D).1 x
  refine ⟨A.toLinearMap ![a,u,0,w,z] 2,fun b => ?_⟩
  have he : Function.update ![a,u,0,w,z] (2 : Fin 5) b = ![a,u,b,w,z] := by
    funext j
    fin_cases j <;> rfl
  exact (hA _).trans (congrArg A he.symm)

theorem dR_add₂ (D : LeviCivitaData g) (x : X) (a u v b w z : T x) :
    dR D x a u (v + b) w z = dR D x a u v w z + dR D x a u b w z := by
  obtain ⟨L,h⟩ := dR_slot₂ D x a u w z
  rw [h,h,h,map_add]

theorem dR_smul₂ (D : LeviCivitaData g) (x : X) (t : ℝ) (a u v w z : T x) :
    dR D x a u (t • v) w z = t * dR D x a u v w z := by
  obtain ⟨L,h⟩ := dR_slot₂ D x a u w z
  rw [h,h,map_smul,smul_eq_mul]

theorem dR_zero₂ (D : LeviCivitaData g) (x : X) (a u w z : T x) :
    dR D x a u 0 w z = 0 := by
  obtain ⟨L,h⟩ := dR_slot₂ D x a u w z
  rw [h,map_zero]

private theorem dR_slot₃ (D : LeviCivitaData g) (x : X) (a u v z : T x) :
    ∃ L : T x →ₗ[ℝ] ℝ, ∀ b, dR D x a u v b z = L b := by
  obtain ⟨A,hA⟩ := (smooth_dR D).1 x
  refine ⟨A.toLinearMap ![a,u,v,0,z] 3,fun b => ?_⟩
  have he : Function.update ![a,u,v,0,z] (3 : Fin 5) b = ![a,u,v,b,z] := by
    funext j
    fin_cases j <;> rfl
  exact (hA _).trans (congrArg A he.symm)

theorem dR_add₃ (D : LeviCivitaData g) (x : X) (a u v w b z : T x) :
    dR D x a u v (w + b) z = dR D x a u v w z + dR D x a u v b z := by
  obtain ⟨L,h⟩ := dR_slot₃ D x a u v z
  rw [h,h,h,map_add]

theorem dR_smul₃ (D : LeviCivitaData g) (x : X) (t : ℝ) (a u v w z : T x) :
    dR D x a u v (t • w) z = t * dR D x a u v w z := by
  obtain ⟨L,h⟩ := dR_slot₃ D x a u v z
  rw [h,h,map_smul,smul_eq_mul]

theorem dR_zero₃ (D : LeviCivitaData g) (x : X) (a u v z : T x) :
    dR D x a u v 0 z = 0 := by
  obtain ⟨L,h⟩ := dR_slot₃ D x a u v z
  rw [h,map_zero]

private theorem dR_slot₄ (D : LeviCivitaData g) (x : X) (a u v w : T x) :
    ∃ L : T x →ₗ[ℝ] ℝ, ∀ b, dR D x a u v w b = L b := by
  obtain ⟨A,hA⟩ := (smooth_dR D).1 x
  refine ⟨A.toLinearMap ![a,u,v,w,0] 4,fun b => ?_⟩
  have he : Function.update ![a,u,v,w,0] (4 : Fin 5) b = ![a,u,v,w,b] := by
    funext j
    fin_cases j <;> rfl
  exact (hA _).trans (congrArg A he.symm)

theorem dR_add₄ (D : LeviCivitaData g) (x : X) (a u v w z b : T x) :
    dR D x a u v w (z + b) = dR D x a u v w z + dR D x a u v w b := by
  obtain ⟨L,h⟩ := dR_slot₄ D x a u v w
  rw [h,h,h,map_add]

theorem dR_smul₄ (D : LeviCivitaData g) (x : X) (t : ℝ) (a u v w z : T x) :
    dR D x a u v w (t • z) = t * dR D x a u v w z := by
  obtain ⟨L,h⟩ := dR_slot₄ D x a u v w
  rw [h,h,map_smul,smul_eq_mul]

theorem dR_zero₄ (D : LeviCivitaData g) (x : X) (a u v w : T x) :
    dR D x a u v w 0 = 0 := by
  obtain ⟨L,h⟩ := dR_slot₄ D x a u v w
  rw [h,map_zero]

end KahlerRigidity.Liu.ParallelComplexStructure
