import KahlerRigidity.ExtremalSplitParallel

/-!
# The orthogonal directions and curvature of the Euler potential

Only germs of smooth null fields are used. This avoids imposing a
constant rank condition on the matrix Harnack form.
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


structure Potential (D : LeviCivitaData g) where
  K : ParallelComplexStructure D
  hb : K.NonnegativeBisectional
  f : ℝ × X → ℝ
  smooth : LogHeat D f
  bound : LowerBound K f

open private second_symmetric from KahlerRigidity.ExtremalSplitBochner

namespace Potential

variable (P : Potential D) {x : X}

def φ (x : X) := (-2*(1:ℝ)) * P.f (1,x)

def W : TM := D.gradient P.φ

theorem smooth_φ : ContMDiff IR R ∞ P.φ :=
  contMDiff_const.mul (P.smooth.slice one_pos)

theorem W_eq : P.W = dilation D P.f 1 :=
  funext fun y => gradient_scale D _ (fun z => P.f (1,z)) y

theorem regular (x : X) : SmoothField P.W x :=
  gradient_reg D (Eventually.of_forall P.smooth_φ)

def Local (S : TM) (x : X) : Prop :=
  SmoothField S x ∧ ∀ᶠ y in 𝓝 x, Null P.K P.f 1 y (S y)

def Orth (x : X) (v : TX x) : Prop :=
  ∀ S : TM, P.Local S x → g.inner x v (S x) = 0

def Transverse (V : TM) (x : X) : Prop :=
  SmoothField V x ∧ ∀ᶠ y in 𝓝 x, P.Orth y (V y)

theorem local_near {S : TM} (hs : P.Local S x) :
    ∀ᶠ y in 𝓝 x, P.Local S y :=
  hs.1.eventually_nhds.and hs.2.eventually_nhds

theorem transverse_near {V : TM} (hv : P.Transverse V x) :
    ∀ᶠ y in 𝓝 x, P.Transverse V y :=
  hv.1.eventually_nhds.and hv.2.eventually_nhds

theorem radial {S : TM} (hs : P.Local S x) : D.connection P.W x (S x) = S x := by
  rw [P.W_eq]
  exact null_connection P.K P.hb P.smooth P.bound one_pos hs.2.self_of_nhds

theorem local_derivative {S A : TM} (hs : P.Local S x) (ha : SmoothField A x) :
    P.Local (D.covariantDerivativeOnFields A S) x := by
  refine ⟨connection_reg D ha hs.1,?_⟩
  filter_upwards [P.local_near hs] with y hy
  exact null_preserved P.K P.hb P.smooth P.bound one_pos hy.1 hy.2 (A y)

theorem transverse_derivative {V A : TM} (hv : P.Transverse V x) (ha : SmoothField A x) :
    P.Transverse (D.covariantDerivativeOnFields A V) x := by
  refine ⟨connection_reg D ha hv.1,?_⟩
  filter_upwards [P.transverse_near hv,ha.eventually_nhds] with y hy hAy
  intro S hs
  have he : (fun z => g.inner z (V z) (S z)) =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
    filter_upwards [hy.2,P.local_near hs] with z hz hs'
    exact hz _ hs'
  have h := inner_derivative D hy.1 hs.1 (A y)
  have hz : g.inner y (V y) (D.connection S y (A y)) = 0 :=
    hy.2.self_of_nhds _ (P.local_derivative hs hAy)
  rw [Poincare.mvfderiv_eq_of_eventuallyEq he,mvfderiv_const,zero_apply,hz,add_zero] at h
  exact h.symm

theorem derivative_orth {V : TM} (hv : P.Transverse V x) (a : TX x) :
    P.Orth x (D.connection V x a) := by
  obtain ⟨A,rfl,hA,_⟩ := radial_unit D a
  exact (P.transverse_derivative hv hA).2.self_of_nhds

theorem difference_orth (v : TX x) : P.Orth x (D.connection P.W x v - v) := by
  intro S hs
  rw [map_sub,sub_apply,sub_eq_zero]
  unfold W
  rw [←D.hessian_eq_inner_connection_gradient (P.smooth_φ x),
    D.hessian_symm P.smooth_φ,D.hessian_eq_inner_connection_gradient (P.smooth_φ x)]
  exact (congrArg (fun z => g.inner x z v) (P.radial hs)).trans (g.symm x _ _)

theorem curvature_orth {S : TM} (hs : P.Local S x)
    (a b w : TX x) (hw : P.Orth x w) : D.curvatureTensor x a b w (S x) = 0 := by
  obtain ⟨A,rfl,hA,hA₀,_⟩ := radial_unit D a
  obtain ⟨B,rfl,hB,hB₀,_⟩ := radial_unit D b
  have h₁ := hw _ (P.local_derivative (P.local_derivative hs hB) hA)
  have h₂ := hw _ (P.local_derivative (P.local_derivative hs hA) hB)
  unfold curvatureTensor
  rw [g.symm,← ddField_comm D hA hB hs.1]
  simp only [ddField,hA₀,hB₀,map_zero,sub_zero,map_sub]
  exact sub_eq_zero.mpr (h₁.trans h₂.symm)

private theorem second_zero {V S : TM} (hV : SmoothField V x) (hS : P.Local S x) :
    ddField D V S P.W x = 0 := by
  have he : D.covariantDerivativeOnFields S P.W =ᶠ[𝓝 x] S :=
    (P.local_near hS).mono fun _ hy => P.radial hy
  have he' := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((Filter.Eventually.self_of_nhds
      (connection_reg D hS.1 (P.regular x))).mdifferentiableAt (by simp))
    (hS.1.self_of_nhds.mdifferentiableAt (by simp)) (by simp) he
  unfold ddField
  rw [he',sub_eq_zero]
  exact (P.radial (P.local_derivative hS hV)).symm

theorem radial_curvature {S : TM} (hS : P.Local S x) (v w : TX x) :
    D.curvatureTensor x (P.W x) (S x) v w = 0 := by
  obtain ⟨V,rfl,hV,_⟩ := radial_unit D v
  obtain ⟨W',rfl,hW',_⟩ := radial_unit D w
  have h₁ : g.inner x (ddField D V W' P.W x) (S x) =
      g.inner x (ddField D V S P.W x) (W' x) :=
    second_symmetric D P.smooth_φ hW' hS.1 V
  have h₂ : g.inner x (ddField D W' V P.W x) (S x) =
      g.inner x (ddField D W' S P.W x) (V x) :=
    second_symmetric D P.smooth_φ hV hS.1 W'
  rw [D.curvatureTensor_pair_swap,D.curvatureTensor_swap_last]
  unfold curvatureTensor
  rw [←ddField_comm D hV hW' (P.regular x),map_sub,sub_apply,h₁,h₂,
    P.second_zero hV hS,P.second_zero hW' hS]
  simp

private theorem cyclic (D : LeviCivitaData g) (x : X) (u v w : TX x) :
    D.curvature x u v w + D.curvature x v w u + D.curvature x w u v = 0 := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) x
  exact D.curvatureOnFields_bianchi e.open_baseSet _ _ _
    (contMDiffOn_extend_baseSet x u) (contMDiffOn_extend_baseSet x v)
    (contMDiffOn_extend_baseSet x w) (FiberBundle.mem_baseSet_trivializationAt _ _ x)

theorem curvature_vanish {z : TX x}
    (hz : ∀ S, P.Local S x → ∀ v w, D.curvatureTensor x z (S x) v w = 0)
    {S : TM} (hS : P.Local S x) (u : TX x) :
    D.curvature x z u (S x) = 0 := by
  let w := D.curvature x z u (S x)
  have hw : P.Orth x w := by
    intro T hT
    have h := congrArg (fun v => g.inner x v u) (cyclic D x (S x) (T x) z)
    simp only [map_add,add_apply,map_zero,zero_apply] at h
    change D.curvatureTensor x (S x) (T x) u z +
      D.curvatureTensor x (T x) z u (S x) +
      D.curvatureTensor x z (S x) u (T x) = 0 at h
    rw [D.curvatureTensor_swap_first x (T x), hz _ hT,hz _ hS] at h
    change D.curvatureTensor x z u (T x) (S x) = 0
    rw [D.curvatureTensor_swap_last,D.curvatureTensor_swap_first,D.curvatureTensor_pair_swap]
    linarith only [h]
  by_contra hne
  exact (g.pos x w hne).ne' (P.curvature_orth hS z u w hw)

theorem radial_image (v w : TX x) : P.Orth x (D.curvature x (P.W x) v w) := by
  intro S hs
  change D.curvatureTensor x (P.W x) v (S x) w = 0
  rw [D.curvatureTensor_swap_last]
  unfold curvatureTensor
  rw [P.curvature_vanish (fun _ h => P.radial_curvature h) hs,map_zero,zero_apply,neg_zero]

theorem orthogonal_image {u : TX x} (hu : P.Orth x u) (v w : TX x) :
    P.Orth x (D.curvature x u v w) := by
  intro S hs
  have hz (T : TM) (hT : P.Local T x) (a b : TX x) :
      D.curvatureTensor x u (T x) a b = 0 := by
    rw [D.curvatureTensor_pair_swap]
    exact P.curvature_orth hT _ _ _ hu
  change D.curvatureTensor x u v (S x) w = 0
  rw [D.curvatureTensor_swap_last]
  unfold curvatureTensor
  rw [P.curvature_vanish hz hs,map_zero,zero_apply,neg_zero]

end Potential

end KahlerRigidity.ExtremalSplit
