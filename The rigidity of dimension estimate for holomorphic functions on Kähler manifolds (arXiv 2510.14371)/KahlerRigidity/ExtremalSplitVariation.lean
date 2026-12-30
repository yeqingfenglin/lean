import KahlerRigidity.ExtremalSplitNull

/-!
# First variations at a null vector

For two fields agreeing at a point we compute the difference of
the derivatives of their mixed Hessians. The commutator removes
the common second derivative of the gradient.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit

open PoincareMT PoincareMT.LeviCivitaData MeasureTheory
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 m)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 m)


open Liu Liu.ParallelComplexStructure

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y

variable {x : X} {F : X → ℝ}

theorem connection_difference (D : LeviCivitaData g) {V S U : TM}
    (hV : SmoothField V x) (hS : SmoothField S x) (hU : SmoothField U x)
    (he : V x = S x) (a : TX x) :
    D.connection (D.covariantDerivativeOnFields V U) x a -
      D.connection (D.covariantDerivativeOnFields S U) x a =
    D.connection U x (D.connection V x a - D.connection S x a) := by
  obtain ⟨Z,hz,hZ,_⟩ := radial_unit D a
  have h₁ := ddField_comm D hZ hV hU
  have h₂ := ddField_comm D hZ hS hU
  unfold ddField at h₁ h₂
  rw [he,hz] at h₁
  rw [hz] at h₂
  have h₃ := sub_left_inj.mp (h₁.trans h₂.symm)
  rw [map_sub]
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact (sub_eq_sub_iff_add_eq_add.mp h₃).trans (add_comm _ _)

theorem hessian_difference (D : LeviCivitaData g) (hf : ContMDiff IR R ∞ F)
    {V S W : TM} (hV : SmoothField V x) (hS : SmoothField S x)
    (hW : SmoothField W x) (he : V x = S x) (a : TX x) :
    mvfderiv IR (fun y => D.hessian F y (V y) (W y)) x a -
      mvfderiv IR (fun y => D.hessian F y (S y) (W y)) x a =
    D.hessian F x (D.connection V x a - D.connection S x a) (W x) := by
  let U := D.gradient F
  have hU : SmoothField U x := gradient_reg D (Eventually.of_forall hf)
  have h (A : TM) : (fun y => D.hessian F y (A y) (W y)) =
      fun y => g.inner y (D.covariantDerivativeOnFields A U y) (W y) :=
    funext fun y => D.hessian_eq_inner_connection_gradient (hf y) _ _
  rw [h,h,inner_derivative D (connection_reg D hV hU) hW,
    inner_derivative D (connection_reg D hS hU) hW,
    D.hessian_eq_inner_connection_gradient (hf x),
    ←connection_difference D hV hS hU he a,
    map_sub,sub_apply]
  rw [show D.covariantDerivativeOnFields V U x = D.covariantDerivativeOnFields S U x by
    unfold covariantDerivativeOnFields; rw [he]]
  ring

def mixed (K : ParallelComplexStructure D) (F : X → ℝ) (c : ℝ)
    (x : X) (u v : TX x) := K.planeForm F x u v - c * g.inner x u v

theorem hessian_reg (D : LeviCivitaData g) (hf : ContMDiff IR R ∞ F)
    {V W : TM} (hV : SmoothField V x) (hW : SmoothField W x) :
    SmoothGerm m (fun y => D.hessian F y (V y) (W y)) x := by
  have he : (fun y => D.hessian F y (V y) (W y)) =
      fun y => g.inner y (D.covariantDerivativeOnFields V (D.gradient F) y) (W y) :=
    funext fun y => D.hessian_eq_inner_connection_gradient (hf y) _ _
  rw [he]
  exact inner_reg g (connection_reg D hV (gradient_reg D (Eventually.of_forall hf))) hW

theorem mixed_reg (K : ParallelComplexStructure D) (hf : ContMDiff IR R ∞ F)
    (c : ℝ) {V W : TM} (hV : SmoothField V x) (hW : SmoothField W x) :
    SmoothGerm m (fun y => mixed K F c y (V y) (W y)) x := by
  filter_upwards [hessian_reg D hf hV hW,
    hessian_reg D hf (K.rotate_reg hV) (K.rotate_reg hW),
    inner_reg g hV hW] with y hy hy' hz
  exact (hy.add hy').sub (contMDiffAt_const.mul hz)

theorem mixed_derivative (K : ParallelComplexStructure D) (hf : ContMDiff IR R ∞ F)
    (c : ℝ) {V W : TM} (hV : SmoothField V x) (hW : SmoothField W x) (a : TX x) :
    mvfderiv IR (fun y => mixed K F c y (V y) (W y)) x a =
      mvfderiv IR (fun y => D.hessian F y (V y) (W y)) x a +
      mvfderiv IR (fun y => D.hessian F y (K.rotate V y) (K.rotate W y)) x a -
      c * (g.inner x (D.connection V x a) (W x) + g.inner x (V x) (D.connection W x a)) := by
  have h₁ := (Filter.Eventually.self_of_nhds
    (hessian_reg D hf hV hW)).mdifferentiableAt (by simp)
  have h₂ := (Filter.Eventually.self_of_nhds
    (hessian_reg D hf (K.rotate_reg hV) (K.rotate_reg hW))).mdifferentiableAt (by simp)
  have h₃ : MDifferentiableAt IR R (fun y => c * g.inner y (V y) (W y)) x :=
    mdifferentiableAt_const.mul
      ((Filter.Eventually.self_of_nhds (inner_reg g hV hW)).mdifferentiableAt (by simp))
  unfold mixed planeForm
  unfold rotate at h₂ ⊢
  have h₄ := h₁.add h₂
  simp only [Pi.add_def] at h₄
  rw [mvfderiv_fun_sub h₄ h₃,sub_apply,mvfderiv_const_mul,
    inner_derivative D hV hW]
  rw [mvfderiv_fun_add h₁ h₂,add_apply]

theorem mixed_difference (K : ParallelComplexStructure D) (hf : ContMDiff IR R ∞ F)
    (c : ℝ) {V S W : TM} (hV : SmoothField V x) (hS : SmoothField S x)
    (hW : SmoothField W x) (he : V x = S x) (a : TX x) :
    mvfderiv IR (fun y => mixed K F c y (V y) (W y)) x a -
      mvfderiv IR (fun y => mixed K F c y (S y) (W y)) x a =
    mixed K F c x (D.connection V x a - D.connection S x a) (W x) := by
  have h₀ : K.rotate V x = K.rotate S x := congrArg (K.J x) he
  have h₁ := hessian_difference D hf hV hS hW he a
  have h₂ := hessian_difference D hf (K.rotate_reg hV) (K.rotate_reg hS)
    (K.rotate_reg hW) h₀ a
  have hp (A : TM) (hA : SmoothField A x) :
      D.connection (K.rotate A) x a = K.J x (D.connection A x a) :=
    K.parallel A x hA.self_of_nhds a
  rw [hp V hV, hp S hS,←map_sub] at h₂
  rw [mixed_derivative K hf c hV hW,mixed_derivative K hf c hS hW,he]
  unfold mixed planeForm
  rw [map_sub (g.inner x),sub_apply]
  unfold rotate at h₂ ⊢
  linarith only [h₁,h₂]

theorem mixed_quadratic (K : ParallelComplexStructure D) (hf : ContMDiff IR R ∞ F)
    {c : ℝ} (h : ∀ w : TX x, c * g.inner x w w ≤ K.planeTrace F x w)
    (u v : TX x) :
    mixed K F c x u v ^ 2 ≤ mixed K F c x u u * mixed K F c x v v := by
  have h₀ (a : ℝ) : 0 ≤ a^2*mixed K F c x u u + 2*a*mixed K F c x u v +
      mixed K F c x v v := by
    have h₁ : 0 ≤ mixed K F c x (a • u + v) (a • u + v) := sub_nonneg.mpr (h _)
    have h₂ := K.planeForm_symm hf x u v
    unfold mixed at *
    simp only [← K.planeOperator_inner hf,map_add,add_apply,map_smul,smul_apply,
      smul_eq_mul,g.symm x v u] at h₁ h₂ ⊢
    linarith only [h₁,congrArg (fun z => a*z) h₂]
  let A := mixed K F c x u u
  let B := mixed K F c x u v
  let C := mixed K F c x v v
  have ha : 0 ≤ A := sub_nonneg.mpr (h _)
  change B^2 ≤ A*C
  rcases ha.eq_or_lt with hA | hA
  · have hB : B = 0 := by
      by_contra hn
      have h' := h₀ (-(C+1)/(2*B))
      change 0 ≤ (-(C+1)/(2*B))^2*A + 2*(-(C+1)/(2*B))*B + C at h'
      rw [←hA,mul_zero,zero_add,show 2*(-(C+1)/(2*B))*B = -(C+1) by field_simp] at h'
      linarith
    simp [←hA,hB]
  · have h' := h₀ (-B/A)
    change 0 ≤ (-B/A)^2*A + 2*(-B/A)*B + C at h'
    field_simp at h'
    nlinarith only [h']

theorem derivative_zero_of_square_le (D : LeviCivitaData g)
    {A S : X → ℝ} (hA : SmoothGerm m A x) (hS : SmoothGerm m S x)
    (hAx : A x = 0) (hΔ : D.laplacian S x = 0)
    {C : ℝ} (h : ∀ᶠ y in 𝓝 x, A y ^ 2 ≤ C * (S y - S x)) :
    mvfderiv IR A x = 0 := by
  obtain ⟨a,ha,ea⟩ := hA.extend
  obtain ⟨s,hs,es⟩ := hS.extend
  have hm : IsLocalMax (fun y => a y * a y - C*s y) x := by
    filter_upwards [h,ea,es] with y hy hy₁ hy₂
    rw [hy₁,hy₂,ea.self_of_nhds,es.self_of_nhds,hAx]
    linarith only [hy]
  have ha' : ContMDiff IR R ∞ (fun y => a y * a y) := ha.mul ha
  have hs' : ContMDiff IR R ∞ (fun y => C*s y) := contMDiff_const.mul hs
  have hl := D.laplacian_nonpos_of_isLocalMax (ha'.sub hs') hm
  change D.laplacian (fun y => a y * a y - C*s y) x ≤ 0 at hl
  rw [D.laplacian_sub ha' hs',D.laplacian_mul ha ha,D.laplacian_const_mul,
    ea.self_of_nhds,hAx,D.laplacian_eq_of_eventuallyEq es,hΔ] at hl
  have hzero : D.gradient a x = 0 := by
    by_contra hn
    linarith only [hl,g.pos x _ hn]
  rw [←Poincare.mvfderiv_eq_of_eventuallyEq ea]
  ext v
  rw [←D.inner_gradient,hzero,map_zero,zero_apply]

end KahlerRigidity.ExtremalSplit
