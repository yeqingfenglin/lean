import KahlerRigidity.ExtremalSplitHarnack

/-!
# Matrix equality forces a homothety along its kernel

At a spacetime null vector the Hessian test is a local minimum. The
parabolic evolution contains a nonnegative square and its vanishing
does not require any completeness or growth hypothesis beyond the
matrix Harnack inequality itself.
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

variable {f : ℝ × X → ℝ} {t : ℝ} {x : X} {V : (y : X) → TangentSpace (𝓡 m) y}

def LowerBound (K : ParallelComplexStructure D) (f : ℝ × X → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ x (v : TX x),
    -(1/t) * g.inner x v v ≤ K.planeTrace (fun y => f (t,y)) x v

def Null (K : ParallelComplexStructure D) (f : ℝ × X → ℝ) (t : ℝ)
    (x : X) (v : TX x) : Prop :=
  K.planeTrace (fun y => f (t,y)) x v = -(1/t) * g.inner x v v

theorem null_rate (K : ParallelComplexStructure D)
    (hf : LogHeat D f) (h : LowerBound K f) (ht : 0 < t)
    {v : TX x} (hv : Null K f t x v) :
    rate K f t x v = (-(1/t))^2 * g.inner x v v := by
  let Q := fun s => K.planeTrace (fun y => f (s,y)) x v -
    (-(1/s)) * g.inner x v v
  have hm : IsLocalMin Q t := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    unfold Q
    rw [show K.planeTrace (fun y => f (t,y)) x v = _ from hv,sub_self]
    exact sub_nonneg.mpr (h s hs x v)
  have hD : HasDerivAt (fun s => -(1/s)) ((-(1/t))^2) t := by
    have h₁ := ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id t) ht.ne').neg
    apply h₁.congr_deriv
    simp only [id_eq]
    field_simp
    ring
  have hd : HasDerivAt Q (rate K f t x v - (-(1/t))^2 * g.inner x v v) t :=
    (hf.trace_evolution K ht x v).sub (hD.mul_const _)
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero hd)

theorem null_normal (K : ParallelComplexStructure D)
    (hb : K.NonnegativeBisectional) (hf : LogHeat D f) (h : LowerBound K f)
    (ht : 0 < t) (hV : SmoothField V x) (hfirst : ∀ a, D.connection V x a = 0)
    (hsecond : ∀ a, D.connection (D.covariantDerivativeOnFields
      (FiberBundle.extend (EuclideanSpace ℝ (Fin m)) a) V) x a = 0)
    (hunit : ∀ᶠ y in 𝓝 x, g.inner y (V y) (V y) = g.inner x (V x) (V x))
    (hv : Null K f t x (V x)) :
    let F := fun y => f (t,y)
    D.connection (D.gradient F) x (V x) = (-(1/t)/2) • V x ∧
      D.laplacian (fun y => K.planeTrace F y (V y)) x = 0 := by
  intro F
  obtain ⟨S,hS,he⟩ := (trace_smooth K (hf.slice ht) hV).extend
  have hm : IsLocalMin S x := by
    filter_upwards [he,hunit] with y hy hU
    rw [he.self_of_nhds,hy]
    have h' := h t ht y (V y)
    rw [hU] at h'
    exact hv.le.trans h'
  have hg : mvfderiv IR S x = 0 := by
    have hneg : IsLocalMax (fun y => -S y) x := by
      filter_upwards [hm] with y hy
      exact neg_le_neg hy
    have hz := mvfderiv_eq_zero_of_isLocalMax hS.neg hneg
    rw [mvfderiv_fun_neg,neg_eq_zero] at hz
    exact hz
  have hl := D.laplacian_nonneg_of_isLocalMin hS hm
  have hE := matrix_evolution K hb hf ht hV hfirst hsecond hv (h t ht x)
  let A := D.connection (D.gradient F) x (V x) - (-(1/t)/2) • V x
  change drift D F x (fun y => K.planeTrace F y (V y)) +
    (-(1/t))^2 * g.inner x (V x) (V x) + 2 * g.inner x A A ≤ rate K f t x (V x) at hE
  unfold drift F at hE
  rw [null_rate K hf h ht hv,←D.laplacian_eq_of_eventuallyEq he,
    ←Poincare.mvfderiv_eq_of_eventuallyEq he,hg,zero_apply] at hE
  constructor
  · apply sub_eq_zero.mp
    by_contra ha
    exact (show 0 < g.inner x A A from g.pos x A ha).not_ge (by linarith)
  · unfold F
    rw [← D.laplacian_eq_of_eventuallyEq he]
    linarith [inner_nonneg g x A]

def dilation (D : LeviCivitaData g) (f : ℝ × X → ℝ) (t : ℝ) : TM :=
  fun y => (-2*t) • D.gradient (fun z => f (t,z)) y

theorem null_connection (K : ParallelComplexStructure D)
    (hb : K.NonnegativeBisectional) (hf : LogHeat D f) (h : LowerBound K f)
    (ht : 0 < t) {v : TX x} (hv : Null K f t x v) :
    D.connection (dilation D f t) x v = v := by
  obtain ⟨V,rfl,hV,hfirst,hsecond,hunit⟩ := radial_unit D v
  have he := (null_normal K hb hf h ht hV hfirst hsecond hunit hv).1
  let F := fun y => f (t,y)
  have hF : ContMDiff IR R ∞ F := hf.slice ht
  have hW : dilation D f t = D.gradient (fun y => (-2*t)*F y) :=
    funext fun y => (gradient_scale D _ F y).symm
  rw [hW]
  apply (g.inner_isInvertible x).injective
  ext w
  have hW' : ContMDiff IR R ∞ (fun y => (-2*t)*F y) := contMDiff_const.mul hF
  rw [←D.hessian_eq_inner_connection_gradient (hW' x),
    D.hessian_const_mul,D.hessian_eq_inner_connection_gradient (hF x)]
  change D.connection (D.gradient F) x (V x) = _ at he
  rw [he,map_smul,smul_apply,smul_eq_mul]
  field_simp


end KahlerRigidity.ExtremalSplit
