import KahlerRigidity.ExtremalSplitBochner
import KahlerRigidity.ExtremalSplitEvolution
import KahlerRigidity.PlaneLaplacian

/-!
# Matrix heat inequality at an extremal vector

The scalar test uses radial parallel transport. The square kept in the
inequality is the term needed for rigidity on the kernel.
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

theorem trace_smooth (K : ParallelComplexStructure D) {F : X → ℝ}
    (hf : ContMDiff IR R ∞ F) (hV : SmoothField V x) :
    SmoothGerm m (fun y => K.planeTrace F y (V y)) x := by
  have aux {U : TM} (hu : SmoothField U x) :
      SmoothGerm m (fun y => D.hessian F y (U y) (U y)) x := by
    have he : (fun y => D.hessian F y (U y) (U y)) =
        fun y => g.inner y (D.covariantDerivativeOnFields U (D.gradient F) y) (U y) :=
      funext fun y => D.hessian_eq_inner_connection_gradient (hf y) _ _
    rw [he]
    exact inner_reg g (connection_reg D hu (gradient_reg D (Eventually.of_forall hf))) hu
  filter_upwards [aux hV,aux (K.rotate_reg hV)] with y hy hz
  exact hy.add hz

theorem minimum_trace (K : ParallelComplexStructure D) {F : X → ℝ}
    (hf : ContMDiff IR R ∞ F) (c : ℝ)
    (h : ∀ w : TX x, g.inner x w w = 1 → c ≤ K.planeTrace F x w)
    (w : TX x) : c * g.inner x w w ≤ K.planeTrace F x w := by
  by_cases hw : w = 0
  · simp only [hw,planeTrace,D.hessian_eq_inner_connection_gradient (hf x),
      map_zero,mul_zero,add_zero,le_rfl]
  have hp := g.pos x w hw
  let a := (Real.sqrt (g.inner x w w))⁻¹
  have hnorm : a^2 * g.inner x w w = 1 := by
    unfold a
    rw [inv_pow, Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have hs : g.inner x (a • w) (a • w) = 1 := by
    simp only [map_smul,smul_apply,smul_eq_mul]
    convert hnorm using 1
    ring
  have h₁ := h _ hs
  rw [K.planeTrace_smul (hf x)] at h₁
  apply (mul_le_mul_iff_right₀ (show 0 < a^2 by unfold a; positivity)).mp
  exact le_trans (le_of_eq (by rw [mul_left_comm,hnorm,mul_one])) h₁

def rate (K : ParallelComplexStructure D) (f : ℝ × X → ℝ) (t : ℝ) (x : X) (v : TX x) :=
  K.planeTrace (D.laplacian (fun y => f (t,y))) x v +
  K.planeTrace (energy D (fun y => f (t,y))) x v

theorem matrix_evolution (K : ParallelComplexStructure D)
    (hb : K.NonnegativeBisectional) (hf : LogHeat D f) (ht : 0 < t)
    (hV : SmoothField V x) (hfirst : ∀ a, D.connection V x a = 0)
    (hsecond : ∀ a, D.connection (D.covariantDerivativeOnFields
      (FiberBundle.extend (EuclideanSpace ℝ (Fin m)) a) V) x a = 0)
    {c : ℝ} (hc : K.planeTrace (fun y => f (t,y)) x (V x) = c * g.inner x (V x) (V x))
    (hmin : ∀ w, c * g.inner x w w ≤ K.planeTrace (fun y => f (t,y)) x w) :
    let F := fun y => f (t,y)
    let A := D.connection (D.gradient F) x (V x) - (c/2) • V x
    drift D F x (fun y => K.planeTrace F y (V y)) +
      c^2 * g.inner x (V x) (V x) + 2 * g.inner x A A ≤ rate K f t x (V x) := by
  intro F A
  have h₁ := K.planeTrace_laplacian_le hb (hf.slice ht) x V hV.self_of_nhds
    hfirst hsecond hc hmin
  have h₂ := trace_energy_estimate K hb (hf.slice ht) hV hfirst hc
  unfold rate drift
  dsimp only at h₂
  dsimp only [A,F]
  linarith only [h₁,h₂]

end KahlerRigidity.ExtremalSplit
