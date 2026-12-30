import KahlerRigidity.ExtremalSplitCurvature
import PoincareLib.Geometry.Riemannian.Tensor.MaximumPrinciple.Transport.Isometry
import PoincareLib.Geometry.Manifold.VectorField.Commutator

/-!
# Contracting a parallel tensor in a radial frame

The Euler vector field of the centered chart has bracket minus the
identity on constant coordinate fields. These identities apply inside
the chart and do not require geodesic coordinates.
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


open Bundle Manifold
local notation "E" => EuclideanSpace ℝ (Fin m)

variable {p x : X} {r : ℝ}

def radial (p : X) : TM := fieldFromCenteredCoordinates p id

theorem radial_reg (hx : x ∈ (extChartAt IR p).source) :
    SmoothField (radial (m := m) p) x := by
  filter_upwards [extChartAt_source_mem_nhds' hx] with z hz
  exact contMDiffAt_fieldFromCenteredCoordinates p contDiffAt_id hz

theorem coordinate_reg (hx : x ∈ (extChartAt IR p).source) (a : E) :
    SmoothField (constantCoordinateField p a) x := by
  filter_upwards [extChartAt_source_mem_nhds' hx] with z hz
  exact contMDiffAt_fieldFromCenteredCoordinates p (Y := fun _ => a) contDiffAt_const hz

def coordinate_test (p : X) (L : E →L[ℝ] ℝ) (x : X) :=
  L (extChartAt IR p x - extChartAt IR p p)

theorem coordinate_test_reg (hx : x ∈ (extChartAt IR p).source) (L : E →L[ℝ] ℝ) :
    ContMDiffAt IR R ∞ (coordinate_test p L) x := by
  have h : ContMDiffAt IR IR ∞ (extChartAt IR p) x :=
    contMDiffAt_extChartAt' (by simpa using hx)
  exact L.contDiff.contMDiff.contMDiffAt.comp x (h.sub contMDiffAt_const)

theorem coordinate_test_eval (hx : x ∈ (extChartAt IR p).source) (L : E →L[ℝ] ℝ)
    (a : TX x) :
    mvfderiv IR (coordinate_test p L) x a =
      L ((trivializationAt E (TangentSpace IR) p).continuousLinearMapAt ℝ x a) := by
  let e := extChartAt IR p
  have he : coordinate_test p L ∘ e.symm =ᶠ[𝓝 (e x)] fun z => L (z - e p) := by
    filter_upwards [(isOpen_extChartAt_target (I := IR) p).mem_nhds (e.map_source hx)] with z hz
    change L (e (e.symm z) - e p) = L (z - e p)
    rw [e.right_inv hz]
  have hd : HasFDerivAt (fun z => L (z - e p)) L (e x) := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id,id_eq] using!
      L.hasFDerivAt.comp (e x) ((hasFDerivAt_id (e x)).sub_const (e p))
  rw [mvfderiv_eq_chart_fderiv p hx
    ((coordinate_test_reg hx L).mdifferentiableAt (by simp)) a,he.fderiv_eq,hd.fderiv]

theorem radial_bracket (hx : x ∈ (extChartAt IR p).source) (a : E) :
    VectorField.mlieBracket IR (radial p) (constantCoordinateField p a) x =
      -(constantCoordinateField p a x) := by
  let e := trivializationAt E (TangentSpace IR) p
  let A := constantCoordinateField p a
  let Z := VectorField.mlieBracket IR (radial p) A x
  have hx' := mem_tangentTrivialization_of_mem_extChartAt hx
  have ht (y : X) (hy : y ∈ (extChartAt IR p).source) :
      e.continuousLinearMapAt ℝ y (A y) = a :=
    e.continuousLinearMapAt_symmL (mem_tangentTrivialization_of_mem_extChartAt hy) a
  have htest (L : E →L[ℝ] ℝ) : L (e.continuousLinearMapAt ℝ x Z) = -L a := by
    let f := coordinate_test p L
    have h₁ : (fun y => mvfderiv IR f y (A y)) =ᶠ[𝓝 x] fun _ => L a := by
      filter_upwards [extChartAt_source_mem_nhds' hx] with y hy
      rw [coordinate_test_eval hy L,ht y hy]
    have h₂ : (fun y => mvfderiv IR f y (radial p y)) =ᶠ[𝓝 x] f := by
      filter_upwards [extChartAt_source_mem_nhds' hx] with y hy
      rw [coordinate_test_eval hy L]
      exact congrArg L (coordinateRepresentative_fieldFromCenteredCoordinates p id hy)
    have h := Poincare.Manifold.VectorField.mfderiv_mlieBracket_eq_commutator_of_contMDiffAt
      (radial p) A x (coordinate_test_reg hx L)
      ((radial_reg hx).self_of_nhds.mdifferentiableAt (by simp))
      ((coordinate_reg hx a).self_of_nhds.mdifferentiableAt (by simp))
    change mvfderiv IR f x Z = mvfderiv IR (fun y => mvfderiv IR f y (A y)) x (radial p x) -
      mvfderiv IR (fun y => mvfderiv IR f y (radial p y)) x (A x) at h
    rw [Poincare.mvfderiv_eq_of_eventuallyEq h₁,Poincare.mvfderiv_eq_of_eventuallyEq h₂,
      mvfderiv_const,zero_apply,zero_sub] at h
    unfold f at h
    rw [coordinate_test_eval hx,coordinate_test_eval hx] at h
    exact h.trans (congrArg (fun v => -L v) (ht x hx))
  let w := e.continuousLinearMapAt ℝ x Z + a
  have hw : w = 0 := by
    have h : inner ℝ w w = 0 := by
      change innerSL ℝ w (e.continuousLinearMapAt ℝ x Z + a) = 0
      rw [map_add,htest,neg_add_cancel]
    exact inner_self_eq_zero.mp h
  have hh := congrArg (e.symmL ℝ x) (eq_neg_of_add_eq_zero_left hw)
  rw [e.symmL_continuousLinearMapAt hx',map_neg] at hh
  exact hh

theorem radial_scalar {q : X → ℝ} (m₀ : ℕ)
    (hdom : Metric.ball (0 : E) r ⊆ centeredChartDomain p)
    (hq : ∀ y ∈ radialNeighborhood (n := m) p r, ContMDiffAt IR R ∞ q y)
    (he : ∀ y ∈ radialNeighborhood (n := m) p r,
      mvfderiv IR q y (radial p y) = -(m₀:ℝ) * q y)
    (hx : x ∈ radialNeighborhood (n := m) p r) : q x = 0^m₀ * q p := by
  let e := extChartAt IR p
  let u := e x - e p
  let l := fun t : ℝ => e p + t • u
  let γ := fun t => e.symm (l t)
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t • u ∈ Metric.ball 0 r := by
    have hu : u ∈ Metric.ball 0 r := hx.2
    rw [Metric.mem_ball,dist_zero_right] at hu ⊢
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans_lt hu
  have htarget (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : l t ∈ e.target := hdom (hb t ht)
  have hγ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ radialNeighborhood (n := m) p r := by
    refine ⟨e.map_target (htarget t ht),?_⟩
    change e (e.symm (l t)) - e p ∈ Metric.ball 0 r
    rw [e.right_inv (htarget t ht)]
    unfold l
    rw [add_sub_cancel_left]
    exact hb t ht
  let d := fun t => fderiv ℝ (q ∘ e.symm) (l t) u
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s => q (γ s)) (d t) t := by
    have hl : HasDerivAt l u t := by
      simpa only [l,one_smul] using ((hasDerivAt_id' t).smul_const u).const_add (e p)
    have hs : ContMDiffAt IR IR ∞ e.symm (l t) :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt
        ((isOpen_extChartAt_target (I := IR) p).mem_nhds (htarget t ht))
    have h := (hq (γ t) (hγ t ht)).comp (l t) hs
    have h' : DifferentiableAt ℝ (q ∘ e.symm) (l t) :=
      h.contDiffAt.differentiableAt (by simp)
    exact h'.hasFDerivAt.comp_hasDerivAt t hl
  let Q := fun t => t ^ m₀ * q (γ t)
  have hc : ContinuousOn Q (Icc (0:ℝ) 1) :=
    (continuousOn_id.pow _).mul fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hzero (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt Q 0 t := by
    have hmem : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    have hs := hγ t hmem
    have he' := he _ hs
    rw [mvfderiv_eq_chart_fderiv p hs.1 ((hq _ hs).mdifferentiableAt (by simp))] at he'
    have hcoord : (trivializationAt E (TangentSpace IR) p).continuousLinearMapAt
        ℝ (γ t) (radial p (γ t)) = t • u := by
      have hr := coordinateRepresentative_fieldFromCenteredCoordinates p id hs.1
      change _ = e (e.symm (l t)) - e p at hr
      rw [e.right_inv (htarget t hmem)] at hr
      exact hr.trans (add_sub_cancel_left _ _)
    rw [hcoord,show extChartAt IR p (γ t) = l t from e.right_inv (htarget t hmem),
      map_smul,smul_eq_mul] at he'
    change t * d t = -(m₀:ℝ)*q (γ t) at he'
    apply ((hasDerivAt_pow m₀ t).mul (hd t hmem)).congr_deriv
    cases m₀ with
    | zero =>
      simp only [Nat.cast_zero,neg_zero,zero_mul] at he'
      simp [((mul_eq_zero.mp he').resolve_left ht.1.ne')]
    | succ n =>
      simp only [Nat.add_sub_cancel,pow_succ]
      linear_combination t^n * he'
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope Q (fun _ => 0) zero_lt_one hc hzero
  have h₀ : γ 0 = p := by
    simpa [γ,l] using e.left_inv (mem_extChartAt_source p)
  have h₁ : γ 1 = x := by
    simpa [γ,l,u] using e.left_inv hx.1
  simp only [Q,h₀,h₁,one_pow,one_mul,sub_zero,div_one] at h
  exact sub_eq_zero.mp h.symm

end KahlerRigidity.ExtremalSplit
