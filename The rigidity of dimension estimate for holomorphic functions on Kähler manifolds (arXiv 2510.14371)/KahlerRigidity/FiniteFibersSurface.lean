import KahlerRigidity.FiniteFibersPair

/-!
# The cofactor system in complex dimension two

Relate the intrinsic complex volume factor to the full real Gram
determinant and compute the action of the differential on each row.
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

open scoped Matrix

private theorem det_four (A B C D : ℝ) :
    Matrix.det !![A,B,0,D; B,C,-D,0; 0,-D,A,B; D,0,B,C] =
      (A*C-B^2-D^2)^2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,pow_zero,one_mul]
  change A * Matrix.det !![C,-D,0; -D,A,B; 0,B,C] +
    ((-1:ℝ)^1 * B * Matrix.det !![B,-D,0; 0,A,B; D,B,C] +
    ((-1:ℝ)^2 * 0 * Matrix.det !![B,C,0; 0,-D,B; D,0,C] +
    (-1:ℝ)^3 * D * Matrix.det !![B,C,-D; 0,-D,A; D,0,B])) = _
  simp only [Matrix.det_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.of_apply,Matrix.head_cons,Matrix.tail_cons]
  ring

variable {H : X → Fin 2 → ℂ}

def surfaceJac (H : X → Fin 2 → ℂ) (x : X) : ℝ :=
  pairDet K x (frame D H (Sum.inl 0) x) (frame D H (Sum.inl 1) x)

theorem surfaceJac_nonneg (H : X → Fin 2 → ℂ) (x : X) :
    0 ≤ surfaceJac K H x := pairDet_nonneg K _ _ _

theorem surfaceJac_eq (hH : HolomorphicTuple K H) (x : X) :
    surfaceJac K H x ^ 2 = jacSq D H x := by
  let a := frame D H (Sum.inl 0) x
  let c := frame D H (Sum.inl 1) x
  let e : Fin 4 ≃ (Fin 2 ⊕ Fin 2) := (@finSumFinEquiv 2 2).symm
  let A := g.inner x a a
  let B := g.inner x a c
  let C := g.inner x c c
  let P := g.inner x a (K.J x c)
  have h0 : e 0 = Sum.inl 0 := by decide
  have h1 : e 1 = Sum.inl 1 := by decide
  have h2 : e 2 = Sum.inr 0 := by decide
  have h3 : e 3 = Sum.inr 1 := by decide
  have ha : frame D H (Sum.inr 0) x = K.J x a := (congrFun (frame_rotate K hH 0) x).symm
  have hc : frame D H (Sum.inr 1) x = K.J x c := (congrFun (frame_rotate K hH 1) x).symm
  have hm : (gram g (frame D H) x).submatrix e e =
      !![A,B,0,P; B,C,-P,0; 0,-P,A,B; P,0,B,C] := by
    have haa := K.inner_rotate_self x a
    have hcc := K.inner_rotate_self x c
    have hca := g.symm x c a
    have hac : g.inner x c (K.J x a) = -P := (g.symm x c _).trans (K.skew x a c)
    have hpa : g.inner x (K.J x c) a = P := g.symm x _ _
    have hpc : g.inner x (K.J x a) c = -P := K.skew x _ _
    have haa' : g.inner x (K.J x a) a = 0 := (g.symm x _ _).trans haa
    have hcc' : g.inner x (K.J x c) c = 0 := (g.symm x _ _).trans hcc
    ext i j
    change g.inner x (frame D H (e i) x) (frame D H (e j) x) = _
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,h0,h1,h2,h3,ha,hc,
        ← show a = frame D H (Sum.inl 0) x from rfl,
        ← show c = frame D H (Sum.inl 1) x from rfl,
        K.isometry,haa,hcc,hca,hac,hpa,hpc,haa',hcc'] <;> rfl
  rw [jacSq,← Matrix.det_submatrix_equiv_self e,hm,det_four]
  rfl

open private part from KahlerRigidity.UniformWeight

theorem jac_eq_of_ne (i j : Fin 2) (hij : i ≠ j) (x : X) :
    pairDet K x (frame D H (Sum.inl i) x) (frame D H (Sum.inl j) x) =
      surfaceJac K H x := by
  fin_cases i <;> fin_cases j
  · contradiction
  · rfl
  · exact pairDet_symm K _ _ _
  · contradiction

theorem column_re_row (hH : HolomorphicTuple K H)
    (i j : Fin 2) (hij : i ≠ j) (x : X) :
    column H x (pairCofactor D H (Sum.inl i) j x) =
      surfaceJac K H x • Pi.single i (1 : ℂ) := by
  let a := frame D H (Sum.inl i) x
  let c := frame D H (Sum.inl j) x
  rw [pairCofactor_eq K hH]
  let v := pairRow K x a c
  have hr (k : Fin 2) : (column H x v k).re = g.inner x (frame D H (Sum.inl k) x) v := by
    rw [frame,D.inner_gradient]
    exact (part ((hH k).1 x) Complex.reCLM v).symm
  have hi (k : Fin 2) : (column H x v k).im = g.inner x (K.J x (frame D H (Sum.inl k) x)) v := by
    have he : K.J x (frame D H (Sum.inl k) x) = frame D H (Sum.inr k) x :=
      congrFun (frame_rotate K hH k) x
    rw [he,frame,D.inner_gradient]
    exact (part ((hH k).1 x) Complex.imCLM v).symm
  change column H x v = _
  funext k
  by_cases hk : k = i
  · subst k
    apply Complex.ext
    · rw [hr]
      simpa only [Pi.smul_apply,Pi.single_eq_same,Complex.real_smul,mul_one,
        Complex.ofReal_re] using ((pairRow_same K x a c).trans (jac_eq_of_ne K i j hij x))
    · rw [hi]
      simpa using pairRow_rotate K x a c
  have he : k = j := by omega
  subst k
  rw [Pi.smul_apply,Pi.single_eq_of_ne hij.symm,smul_zero]
  exact Complex.ext ((hr j).trans (pairRow_other K x a c))
    ((hi j).trans (pairRow_other_rotate K x a c))

theorem surfaceJac_smooth (hH : HolomorphicTuple K H) :
    ContMDiff Iᵣ R ∞ (surfaceJac K H) := by
  have h (i j : Fin 2 ⊕ Fin 2) : ContMDiff Iᵣ R ∞
      (fun x => g.inner x (frame D H i x) (frame D H j x)) :=
    fun x => (inner_reg g (frame_smooth K hH x _) (frame_smooth K hH x _)).self_of_nhds
  let a : Fin 2 ⊕ Fin 2 := Sum.inl 0
  let c : Fin 2 ⊕ Fin 2 := Sum.inl 1
  let d : Fin 2 ⊕ Fin 2 := Sum.inr 1
  have hd (x) : K.J x (frame D H c x) = frame D H d x :=
    congrFun (frame_rotate K hH 1) x
  have he : (fun x => g.inner x (frame D H a x) (K.J x (frame D H c x))) =
      fun x => g.inner x (frame D H a x) (frame D H d x) := by
    funext x
    rw [hd]
  have hh : ContMDiff Iᵣ R ∞ (fun x => g.inner x (frame D H a x) (K.J x (frame D H c x))) :=
    he.symm ▸ h a d
  exact (((h a a).mul (h c c)).sub ((h a c).pow 2)).sub (hh.pow 2)

theorem column_im_row (hH : HolomorphicTuple K H)
    (i j : Fin 2) (hij : i ≠ j) (x : X) :
    column H x (pairCofactor D H (Sum.inr i) j x) =
      surfaceJac K H x • Pi.single i Complex.I := by
  rw [pairCofactor_rotate K hH]
  funext k
  rw [show column H x (K.J x (pairCofactor D H (Sum.inl i) j x)) k =
    Complex.I * column H x (pairCofactor D H (Sum.inl i) j x) k from (hH k).2 x _,
    column_re_row K hH i j hij,Pi.smul_apply,Pi.smul_apply]
  by_cases h : k = i
  · simp [h,Complex.real_smul,mul_comm]
  · simp [Pi.single_eq_of_ne h]

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
