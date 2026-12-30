import KahlerRigidity.ExtremalSplitBasic
import KahlerRigidity.RadialContact
import PoincareLib.Geometry.Riemannian.Heat.Kernel.LiYau

/-!
# Evolution of the two terms of the perturbed matrix estimate

A small multiple of the time derivative of the logarithm absorbs
the gradient of the cutoff via the scalar Li--Yau estimate. In
particular the perturbation satisfies a drift heat equation with
no curvature or Hessian error.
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

variable {f : ℝ × X → ℝ} {t : ℝ}

structure LogHeat (D : LeviCivitaData g) (f : ℝ × X → ℝ) : Prop where
  smooth : ∀ t, 0 < t → ∀ x, ContMDiffAt ((R).prod IR) R ∞ f (t,x)
  equation : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => f (s,x))
    (D.laplacian (fun y => f (t,y)) x + energy D (fun y => f (t,y)) x) t

def speed (f : ℝ × X → ℝ) (t : ℝ) (x : X) :=
  deriv (fun s => f (s,x)) t

def drift (D : LeviCivitaData g) (F : X → ℝ) (x : X) (u : X → ℝ) :=
  D.laplacian u x + 2 * mvfderiv IR u x (D.gradient F x)

theorem drift_sub (D : LeviCivitaData g) {u v : X → ℝ}
    (hu : ContMDiff IR R ∞ u) (hv : ContMDiff IR R ∞ v) (F : X → ℝ) (x : X) :
    drift D F x (fun y => u y - v y) = drift D F x u - drift D F x v := by
  unfold drift
  rw [D.laplacian_sub hu hv, mvfderiv_fun_sub ((hu x).mdifferentiableAt (by simp))
    ((hv x).mdifferentiableAt (by simp)), sub_apply]
  ring

theorem drift_mul (D : LeviCivitaData g) (c : ℝ) (u F : X → ℝ) (x : X) :
    drift D F x (fun y => c * u y) = c * drift D F x u := by
  unfold drift
  rw [D.laplacian_const_mul,mvfderiv_const_mul]
  ring

namespace LogHeat

theorem slice (hf : LogHeat D f) (ht : 0 < t) :
    ContMDiff IR R ∞ (fun y => f (t,y)) :=
  fun x => (hf.smooth t ht x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)

theorem speed_smooth (hf : LogHeat D f) (ht : 0 < t) :
    ContMDiff IR R ∞ (speed f t) := fun x =>
  (Poincare.Manifold.contMDiffAt_deriv_time (hf.smooth t ht x)).comp x
    (contMDiffAt_const.prodMk contMDiffAt_id)

theorem speed_evolution (hf : LogHeat D f) (ht : 0 < t) (x : X) :
    HasDerivAt (fun s => speed f s x)
      (drift D (fun y => f (t,y)) x (speed f t)) t := by
  let w := fun s => energy D (fun y => f (s,y))
  let q := fun s y => -D.laplacian (fun z => f (s,z)) y
  let F := fun y => f (t,y)
  have he (s : ℝ) (hs : 0 < s) : speed f s = fun y => w s y - q s y := by
    funext y
    unfold speed
    rw [(hf.equation s hs y).deriv]
    dsimp only [q,w]
    ring
  have hw : ContMDiff IR R ∞ (w t) := energy_smooth D (hf.slice ht)
  have hq : ContMDiff IR R ∞ (q t) := (D.contMDiff_laplacian (hf.slice ht)).neg
  have hdw : DifferentiableAt ℝ (fun s => w s x) t :=
    (D.hasDerivAt_gradient_normSq_of_time_derivative
      (hf.smooth t ht x) (hf.equation t ht)).differentiableAt
  have hdq : DifferentiableAt ℝ (fun s => q s x) t :=
    (D.hasDerivAt_laplacian_of_time_derivative (hf.smooth t ht)
      (hf.equation t ht) x).neg.differentiableAt
  have h₁ := D.neg_laplacian_logarithmic_heat_evolution (hf.smooth t ht)
    (hf.equation t ht) x
  have h₂ := D.gradient_normSq_logarithmic_heat_evolution (hf.smooth t ht)
    (hf.equation t ht) x
  change deriv (fun s => q s x) t - D.laplacian (q t) x =
    2 * mvfderiv IR (q t) x (D.gradient F x) - _ - _ at h₁
  change deriv (fun s => w s x) t - D.laplacian (w t) x =
    2 * mvfderiv IR (w t) x (D.gradient F x) - _ - _ at h₂
  rw [he t ht, drift_sub D hw hq]
  refine ((hdw.hasDerivAt.sub hdq.hasDerivAt).congr_deriv ?_).congr_of_eventuallyEq ?_
  · change _ = drift D F x (w t) - drift D F x (q t)
    unfold drift
    linarith only [h₁,h₂]
  · filter_upwards [eventually_gt_nhds ht] with s hs
    exact congrFun (he s hs) x

theorem trace_evolution (hf : LogHeat D f) (K : ParallelComplexStructure D)
    (ht : 0 < t) (x : X) (v : TX x) :
    let F := fun y => f (t,y)
    HasDerivAt (fun s => K.planeTrace (fun y => f (s,y)) x v)
      (K.planeTrace (D.laplacian F) x v + K.planeTrace (energy D F) x v) t := by
  intro F
  have hd (w : TX x) := D.hasDerivAt_hessian_of_time_derivative
    (hf.smooth t ht) (hf.equation t ht) x w w
  apply ((hd v).add (hd (K.J x v))).congr_deriv
  unfold planeTrace
  change D.hessian (fun y => D.laplacian F y + energy D F y) x v v +
    D.hessian (fun y => D.laplacian F y + energy D F y) x (K.J x v) (K.J x v) = _
  rw [D.hessian_add (D.contMDiff_laplacian (hf.slice ht)) (energy_smooth D (hf.slice ht)),
      D.hessian_add (D.contMDiff_laplacian (hf.slice ht)) (energy_smooth D (hf.slice ht))]
  ring

end LogHeat

end KahlerRigidity.ExtremalSplit
