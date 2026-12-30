import KahlerRigidity.ExtremalSplitCurvature

/-!
# The curvature insertion has degree minus two

Second Bianchi transports the radial annihilation identity to the
curvature in all directions. Along the potential field this gives a
negative degree, hence vanishing on the support of every parallel jet.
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


variable {k : ℕ} {x : X}

theorem curvature_derivative_normal (D : LeviCivitaData g) {A B C E : TM}
    (ha : SmoothField A x) (hb : SmoothField B x) (hc : SmoothField C x)
    (he : SmoothField E x) (hn : ∀ a, D.connection E x a = 0) :
    D.curvatureDerivativeOnFields A B C E x =
      D.connection (D.curvatureOnFields B C E) x (A x) -
      D.curvature x (D.connection B x (A x)) (C x) (E x) -
      D.curvature x (B x) (D.connection C x (A x)) (E x) := by
  unfold curvatureDerivativeOnFields
  rw [curv_fields D (connection_reg D ha hb) hc he,
    curv_fields D hb (connection_reg D ha hc) he,
    curv_fields D hb hc (connection_reg D ha he)]
  simp only [covariantDerivativeOnFields,hn,curv_zero_last,sub_zero]

namespace Potential

variable (P : Potential D)

theorem radial_test {L : TX x →ₗ[ℝ] ℝ} (hl : ∀ w, P.Cross x w → L w = 0)
    (a b c : TX x) :
    L (D.curvature x (D.connection P.W x a) b c) = L (D.curvature x a b c) := by
  have h := hl _ (P.cross_image (P.cross_difference a) b c)
  rw [curv_sub_first,map_sub] at h
  exact sub_eq_zero.mp h

theorem radial_variation {L : TX x →ₗ[ℝ] ℝ} (hl : ∀ w, P.Cross x w → L w = 0)
    {A B C : TM} (ha : SmoothField A x) (hb : SmoothField B x) (hc : SmoothField C x)
    (ha₀ : ∀ a, D.connection A x a = 0)
    (hb₀ : ∀ a, D.connection B x a = 0)
    (hc₀ : ∀ a, D.connection C x a = 0) :
    L (D.connection (D.curvatureOnFields A B C) x (P.W x)) =
      -2 * L (D.curvature x (A x) (B x) (C x)) := by
  have hw := P.regular x
  have h₁ : P.Transverse (D.curvatureOnFields B P.W C) x := by
    refine ⟨curv_reg D hb hw hc,?_⟩
    filter_upwards [hb.eventually_nhds,hc.eventually_nhds] with y hy hy'
    rw [curv_fields D hy (P.regular y) hy',curv_swap]
    intro S hS
    rw [map_neg,neg_apply,P.radial_image (B y) (C y) S hS,neg_zero]
  have h₂ : P.Transverse (D.curvatureOnFields P.W A C) x := by
    refine ⟨curv_reg D hw ha hc,?_⟩
    filter_upwards [ha.eventually_nhds,hc.eventually_nhds] with y hy hy'
    rw [curv_fields D (P.regular y) hy hy']
    exact P.radial_image _ _
  have h := D.second_bianchi_on_fields_local hw.self_of_nhds ha.self_of_nhds
    hb.self_of_nhds hc.self_of_nhds
  rw [curvature_derivative_normal D hw ha hb hc hc₀,
    curvature_derivative_normal D ha hb hw hc hc₀,
    curvature_derivative_normal D hb hw ha hc hc₀] at h
  simp only [ha₀,hb₀,curv_zero_first,curv_zero_second,sub_zero] at h
  have h' := congrArg L h
  simp only [map_add,map_sub,map_zero,hl _ (P.cross_derivative h₁ (A x)),
    hl _ (P.cross_derivative h₂ (B x))] at h'
  rw [curv_swap D x (B x),map_neg,P.radial_test hl,P.radial_test hl,
    curv_swap D x (B x),map_neg] at h'
  linarith only [h']

theorem curvature_degree {T : CovariantTensorEvaluation m X (k+1)}
    (hT : IsSmoothCovariantTensor T) (hs : P.Supported T)
    (hp : D.covariantTensorDerivative T = 0) :
    P.Homogeneous (curvatureSlot D T) (-2) := by
  intro y v
  choose V hV hVs hV₀ _ using fun i => radial_unit D (v i)
  let Z : Fin k → ((z : X) → TX z) := Fin.tail (Fin.tail (Fin.tail V))
  have hz (i) : SmoothField (Z i) y := hVs i.succ.succ.succ
  have hn (i) (a) : D.connection (Z i) y a = 0 := hV₀ i.succ.succ.succ a
  let U := D.curvatureOnFields (V 0) (V 1) (V 2)
  have hu : SmoothField U y := curv_reg D (hVs 0) (hVs 1) (hVs 2)
  have he : (fun z => curvatureSlot D T z (fun i => V i z)) =ᶠ[𝓝 y]
      fun z => T z (Fin.cons (U z) (fun i => Z i z)) := by
    filter_upwards [(hVs 0).eventually_nhds,(hVs 1).eventually_nhds,
      (hVs 2).eventually_nhds] with z hz₀ hz₁ hz₂
    unfold curvatureSlot U
    rw [curv_fields D hz₀ hz₁ hz₂]
    rfl
  let L := firstLinear hT y (fun i => Z i y)
  have hl (w) (hw : P.Cross y w) : L w = 0 :=
    hs y (Fin.cons w (fun i => Z i y)) 0 hw
  have h₁ := tensor_normal D (curvatureSlot_smooth D hT) V hVs hV₀ (P.W y)
  have h₂ := tensor_normal_tail D hT hu Z hz hn (P.W y)
  have h₃ := P.radial_variation hl (hVs 0) (hVs 1) (hVs 2) (hV₀ 0) (hV₀ 1) (hV₀ 2)
  rw [hp] at h₂
  change (0:ℝ) = _ - _ at h₂
  have he' := he.self_of_nhds
  dsimp only at he'
  rw [←show (fun i => V i y) = v from funext hV,h₁,
    Poincare.mvfderiv_eq_of_eventuallyEq he,he',
    sub_eq_zero.mp h₂.symm]
  unfold U
  rw [curv_fields D (hVs 0) (hVs 1) (hVs 2)]
  exact h₃

theorem flat_slot (hc : P.Coercive) {T : CovariantTensorEvaluation m X (k+1)}
    (hT : IsSmoothCovariantTensor T) (hs : P.Supported T)
    (hp : D.covariantTensorDerivative T = 0)
    (x : X) (a b c : TX x) (v : Fin k → TX x) :
    T x (Fin.cons (D.curvature x a b c) v) = 0 := by
  rw [←curvatureSlot_cons D T x a b c v]
  exact P.negative_degree hc (curvatureSlot_smooth D hT) (by norm_num)
    (P.curvature_degree hT hs hp) x _

end Potential

end KahlerRigidity.ExtremalSplit
