import KahlerRigidity.ExtremalSplitVariation

/-!
# The null distribution is closed under covariant differentiation

A null field need only be defined and smooth locally. We compare it to
a radially parallel field with the same value at the basepoint. The
mixed form satisfies a Cauchy--Schwarz inequality with a scalar upper
bound whose Laplacian vanishes at the point of contact.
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

variable {f : ℝ × X → ℝ} {t : ℝ} {x : X}

theorem null_mixed (K : ParallelComplexStructure D)
    (hf : LogHeat D f) (h : LowerBound K f) (ht : 0 < t)
    {v : TX x} (hv : Null K f t x v) (w : TX x) :
    mixed K (fun y => f (t,y)) (-(1/t)) x v w = 0 :=
  sub_eq_zero.mpr (K.planeEigen_of_min (hf.slice ht) hv (h t ht x) w)

theorem null_rotate (K : ParallelComplexStructure D)
    (hf : LogHeat D f) (h : LowerBound K f) (ht : 0 < t)
    {v : TX x} (hv : Null K f t x v) : Null K f t x (K.J x v) :=
  K.planeEigen_rotate (hf.slice ht)
    (K.planeEigen_of_min (hf.slice ht) hv (h t ht x)) (K.J x v)

theorem null_preserved (K : ParallelComplexStructure D)
    (hb : K.NonnegativeBisectional) (hf : LogHeat D f) (h : LowerBound K f)
    (ht : 0 < t) {S : TM} (hS : SmoothField S x)
    (hn : ∀ᶠ y in 𝓝 x, Null K f t y (S y)) (a : TX x) :
    Null K f t x (D.connection S x a) := by
  let F := fun y => f (t,y)
  let c := -(1/t)
  let u := D.connection S x a
  have hF : ContMDiff IR R ∞ F := hf.slice ht
  obtain ⟨V,he,hV,hfirst,hsecond,hunit⟩ := radial_unit D (S x)
  have hv : Null K f t x (V x) := he.symm ▸ hn.self_of_nhds
  have hunit' : ∀ᶠ y in 𝓝 x, g.inner y (V y) (V y) = g.inner x (V x) (V x) := by
    rw [he]
    exact hunit
  have hΔ := (null_normal K hb hf h ht hV hfirst hsecond hunit' hv).2
  obtain ⟨W,hw,hW,_⟩ := radial_unit D u
  let A := fun y => mixed K F c y (V y) (W y)
  let B := fun y => K.planeTrace F y (V y)
  let C := fun y => mixed K F c y (W y) (W y)
  have hA : SmoothGerm m A x := mixed_reg K hF c hV hW
  have hB : SmoothGerm m B x := trace_smooth K hF hV
  have hC : ContinuousAt C x :=
    (Filter.Eventually.self_of_nhds (mixed_reg K hF c hW hW)).continuousAt
  have hAx : A x = 0 := null_mixed K hf h ht hv _
  have hBx : B x = c * g.inner x (V x) (V x) := hv
  have hAB : ∀ᶠ y in 𝓝 x, A y ^ 2 ≤ (C x + 1) * (B y - B x) := by
    filter_upwards [hunit',hC.eventually (eventually_lt_nhds
      (show C x < C x + 1 by linarith))] with y hy hy'
    have hy₀ : mixed K F c y (V y) (V y) = B y - B x := by
      unfold mixed
      rw [hy,hBx]
      rfl
    have hyp : 0 ≤ B y - B x := by
      rw [←hy₀]
      exact sub_nonneg.mpr (h t ht y (V y))
    have h₁ := mixed_quadratic K hF (h t ht y) (V y) (W y)
    change A y ^ 2 ≤ mixed K F c y (V y) (V y) * C y at h₁
    rw [hy₀,mul_comm] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right hy'.le hyp)
  have hdA := derivative_zero_of_square_le D hA hB hAx hΔ hAB
  have heq : (fun y => mixed K F c y (S y) (W y)) =ᶠ[𝓝 x] fun _ => 0 :=
    hn.mono fun y hy => null_mixed K hf h ht hy _
  have hd := mixed_difference K hF c hS hV hW he.symm a
  rw [Poincare.mvfderiv_eq_of_eventuallyEq heq,mvfderiv_const,
    hfirst,sub_zero,hw] at hd
  change (0 : TX x →L[ℝ] ℝ) a - mvfderiv IR A x a = mixed K F c x u u at hd
  rw [hdA,zero_apply,sub_self] at hd
  exact sub_eq_zero.mp hd.symm

end KahlerRigidity.ExtremalSplit
