import KahlerRigidity.ExtremalSplitBasic
import KahlerRigidity.ContactTrace

/-!
# A directional Bochner identity for the matrix heat estimate

The complex trace of the gradient energy is a sum of squares and
a bisectional curvature term, with a drift involving the derivative
of the complex trace of the original function.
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

variable {f : X → ℝ} {x : X}

private theorem gradient_symmetric (D : LeviCivitaData g)
    (hf : ContMDiff IR R ∞ f) (x : X) (a b : TX x) :
    g.inner x (D.connection (D.gradient f) x a) b =
      g.inner x (D.connection (D.gradient f) x b) a := by
  rw [← D.hessian_eq_inner_connection_gradient (hf x),
    ← D.hessian_eq_inner_connection_gradient (hf x),D.hessian_symm hf]

private theorem second_symmetric (D : LeviCivitaData g) (hf : ContMDiff IR R ∞ f)
    {A B : TM} (hA : SmoothField A x) (hB : SmoothField B x) (Z : TM) :
    g.inner x (ddField D Z A (D.gradient f) x) (B x) =
      g.inner x (ddField D Z B (D.gradient f) x) (A x) := by
  let U := D.gradient f
  have hU : SmoothField U x := gradient_reg D (Eventually.of_forall hf)
  have he : (fun y => g.inner y (D.covariantDerivativeOnFields A U y) (B y)) =
      (fun y => g.inner y (D.covariantDerivativeOnFields B U y) (A y)) :=
    funext fun y => gradient_symmetric D hf y _ _
  have h := congrArg (fun l : X → ℝ => mvfderiv IR l x (Z x)) he
  rw [inner_derivative D (connection_reg D hA hU) hB,
      inner_derivative D (connection_reg D hB hU) hA] at h
  simp only [ddField,map_sub,sub_apply]
  rw [gradient_symmetric D hf x (D.connection A x (Z x)),
      gradient_symmetric D hf x (D.connection B x (Z x))]
  exact sub_eq_sub_iff_add_eq_add.mpr (by
    change g.inner x (D.connection (D.covariantDerivativeOnFields A U) x (Z x)) (B x) +
      g.inner x (D.covariantDerivativeOnFields A U x) (D.connection B x (Z x)) =
      g.inner x (D.connection (D.covariantDerivativeOnFields B U) x (Z x)) (A x) +
      g.inner x (D.covariantDerivativeOnFields B U x) (D.connection A x (Z x))
    exact h)

theorem hessian_energy (D : LeviCivitaData g) (hf : ContMDiff IR R ∞ f)
    {V : (y : X) → TX y} (hV : SmoothField V x) (hn : ∀ a, D.connection V x a = 0) :
    let U := D.gradient f
    D.hessian (energy D f) x (V x) (V x) =
      2 * mvfderiv IR (fun y => D.hessian f y (V y) (V y)) x (U x) +
      2 * D.curvatureTensor x (V x) (U x) (V x) (U x) +
      2 * g.inner x (D.connection U x (V x)) (D.connection U x (V x)) := by
  intro U
  have hU : SmoothField U x := gradient_reg D (Eventually.of_forall hf)
  have h := congrArg (fun v => g.inner x v (V x)) (ddField_comm D hV hU hU)
  simp only [map_sub,sub_apply] at h
  rw [← second_symmetric D hf hV hU V] at h
  have he : (fun y => D.hessian f y (V y) (V y)) =
      fun y => g.inner y (D.covariantDerivativeOnFields V U y) (V y) :=
    funext fun y => D.hessian_eq_inner_connection_gradient (hf y) _ _
  have hd : mvfderiv IR (fun y => D.hessian f y (V y) (V y)) x (U x) =
      g.inner x (ddField D U V U x) (V x) := by
    rw [he,inner_derivative D (connection_reg D hV hU) hV,hn]
    simp [ddField,hn]
  rw [hd]
  unfold energy
  rw [hessian_field_sq D hV hU]
  unfold LeviCivitaData.curvatureTensor
  linarith

theorem trace_energy (K : ParallelComplexStructure D) (hf : ContMDiff IR R ∞ f)
    {V : (y : X) → TX y} (hV : SmoothField V x) (hn : ∀ a, D.connection V x a = 0) :
    let U := D.gradient f
    let A := D.connection U x (V x)
    let B := D.connection U x (K.J x (V x))
    K.planeTrace (energy D f) x (V x) =
      2 * mvfderiv IR (fun y => K.planeTrace f y (V y)) x (U x) +
      2 * D.curvatureTensor x (V x) (K.J x (V x)) (U x) (K.J x (U x)) +
      2 * g.inner x A A + 2 * g.inner x B B := by
  intro U A B
  have hj (a : TX x) : D.connection (K.rotate V) x a = 0 := by
    unfold rotate
    rw [K.parallel V x hV.self_of_nhds,hn,map_zero]
  have hs (W : TM) (hW : SmoothField W x) :
      MDifferentiableAt IR R (fun y => D.hessian f y (W y) (W y)) x := by
    have hU : SmoothField U x := gradient_reg D (Eventually.of_forall hf)
    have he : (fun y => D.hessian f y (W y) (W y)) =
        fun y => g.inner y (D.covariantDerivativeOnFields W U y) (W y) :=
      funext fun y => D.hessian_eq_inner_connection_gradient (hf y) _ _
    rw [he]
    exact (Filter.Eventually.self_of_nhds
      (inner_reg g (connection_reg D hW hU) hW)).mdifferentiableAt (by simp)
  have hx := hessian_energy D hf hV hn
  have hy := hessian_energy D hf (K.rotate_reg hV) hj
  dsimp only [rotate] at hy
  have he := mvfderiv_fun_add (hs V hV) (hs (K.rotate V) (K.rotate_reg hV))
  dsimp only [rotate] at he
  unfold planeTrace
  rw [he,add_apply,K.bisectional_eq_sum,hx,hy]
  unfold A B U
  ring

private theorem square_shift (D : LeviCivitaData g) (hf : ContMDiff IR R ∞ f)
    (x : X) (v : TX x) (c : ℝ) :
    let A := D.connection (D.gradient f) x v
    g.inner x (A - (c/2) • v) (A - (c/2) • v) =
      g.inner x A A - c * D.hessian f x v v + (c^2/4)*g.inner x v v := by
  intro A
  simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul]
  rw [g.symm x v A,D.hessian_eq_inner_connection_gradient (hf x)]
  unfold A
  ring

/-- Retain the square in the direction of the unrotated field. Equality
in the parabolic maximum principle will force this square to vanish. -/
theorem trace_energy_estimate (K : ParallelComplexStructure D)
    (hb : K.NonnegativeBisectional) (hf : ContMDiff IR R ∞ f)
    {V : (y : X) → TX y} (hV : SmoothField V x) (hn : ∀ a, D.connection V x a = 0)
    {c : ℝ} (he : K.planeTrace f x (V x) = c * g.inner x (V x) (V x)) :
    let U := D.gradient f
    let A := D.connection U x (V x) - (c/2) • V x
    2 * mvfderiv IR (fun y => K.planeTrace f y (V y)) x (U x) +
      c^2 * g.inner x (V x) (V x) + 2 * g.inner x A A ≤
        K.planeTrace (energy D f) x (V x) := by
  intro U A
  let B := D.connection U x (K.J x (V x)) - (c/2) • K.J x (V x)
  have hA := square_shift D hf x (V x) c
  have hB := square_shift D hf x (K.J x (V x)) c
  rw [K.isometry] at hB
  have hcurv := hb x (V x) (U x)
  have hpos := inner_nonneg g x B
  unfold planeTrace at he
  rw [trace_energy K hf hV hn]
  unfold A U
  unfold B U at hpos
  unfold U at hcurv
  linarith only [hcurv,hpos,hA,hB,congrArg (fun z => c*z) he]


end KahlerRigidity.ExtremalSplit
