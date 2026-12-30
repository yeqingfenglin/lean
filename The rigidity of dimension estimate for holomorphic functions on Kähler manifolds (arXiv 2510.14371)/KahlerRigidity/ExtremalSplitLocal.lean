import KahlerRigidity.ExtremalSplitMatrix
import KahlerRigidity.ExtremalSplitMaximum
import PoincareLib.Geometry.Riemannian.Heat.Kernel.LiYau.Supports
import PoincareLib.Geometry.Riemannian.Tensor.MaximumPrinciple.Transport.MetricCompatibility

/-!
# The local maximum inequality for the perturbed complex Hessian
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

theorem radial_unit (D : LeviCivitaData g) (v : TX x) :
    ∃ V : TM, V x = v ∧ SmoothField V x ∧
      (∀ a, D.connection V x a = 0) ∧
      (∀ a, D.connection (D.covariantDerivativeOnFields
        (FiberBundle.extend (EuclideanSpace ℝ (Fin m)) a) V) x a = 0) ∧
      ∀ᶠ y in 𝓝 x, g.inner y (V y) (V y) = g.inner x v v := by
  obtain ⟨r,Y,hr,hrU,hY,hy,hpar,hd,he⟩ := D.exists_radialParallelField x v
  refine ⟨fieldFromCenteredCoordinates x Y,hy,?_,hd,he,?_⟩
  · filter_upwards [extChartAt_source_mem_nhds (I := IR) x] with y hx
    exact contMDiffAt_fieldFromCenteredCoordinates x hY.contDiffAt hx
  · have ht := (continuousAt_extChartAt (I := IR) x).sub
      (continuousAt_const (y := extChartAt IR x x))
    have h₀ : extChartAt IR x x - extChartAt IR x x ∈ Metric.ball 0 r := by
      rw [sub_self]
      exact Metric.mem_ball_self hr
    filter_upwards [extChartAt_source_mem_nhds (I := IR) x,
      ht.eventually (Metric.isOpen_ball.mem_nhds h₀)] with y hx hy'
    rw [D.inner_radialParallelFields x hrU Y Y hpar hpar hx hy',hy]

theorem local_spatial_estimate (K : ParallelComplexStructure D)
    (hb : K.NonnegativeBisectional) (hf : LogHeat D f) {ε A B M : ℝ}
    (hε : 0 < ε) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (ht : 0 < t) {v : TX x} (hv : g.inner x v v = 1)
    (hly : energy D (fun y => f (t,y)) x - 2*speed f t x ≤ M / t)
    {θ : X → ℝ} (hθ : 0 < θ x) (hθ' : θ x ≤ 1)
    (hsupport : ∃ (U : Set X) (σ : X → ℝ),
      IsOpen U ∧ x ∈ U ∧ ContMDiffOn IR R ∞ σ U ∧
      σ x = θ x ∧ (∀ y ∈ U, σ y ≤ θ y) ∧
      g.inner x (D.gradient σ x) (D.gradient σ x) ≤ A * θ x ∧
      -B ≤ D.laplacian σ x)
    (hq : 0 < perturbed K f ε t x v)
    (hmax : ∀ y (w : TX y), g.inner y w w = 1 →
        θ y * perturbed K f ε t y w ≤ θ x * perturbed K f ε t x v) :
    ∃ qt : ℝ, HasDerivAt (fun s => perturbed K f ε s x v) qt t ∧
        θ x ^ 2 * qt ≤ (B + 2*A + ε⁻¹*A + 2*ε*M/t) * (θ x * perturbed K f ε t x v) -
          (θ x * perturbed K f ε t x v)^2 := by
  let F := fun y => f (t,y)
  let c := K.planeTrace F x v
  have hmin (w : TX x) : c * g.inner x w w ≤ K.planeTrace F x w := by
    refine minimum_trace K (hf.slice ht) c ?_ w
    intro u hu
    have h := (mul_le_mul_iff_right₀ hθ).mp (hmax x u hu)
    unfold perturbed at h
    unfold c F
    linarith
  obtain ⟨V,rfl,hV,hfirst,hsecond,hunit⟩ := radial_unit D v
  have hmat := matrix_evolution K hb hf ht hV hfirst hsecond
    (show K.planeTrace F x (V x) = c * g.inner x (V x) (V x) by rw [hv,mul_one]) hmin
  let S := fun y => K.planeTrace F y (V y)
  obtain ⟨T,hT,hTS⟩ := (trace_smooth K (hf.slice ht) hV).extend
  let Q := fun y => (-1)*T y - (2*ε)*speed f t y
  have hQ : ContMDiff IR R ∞ Q :=
    (contMDiff_const.mul hT).sub (contMDiff_const.mul (hf.speed_smooth ht))
  have hQx : Q x = perturbed K f ε t x (V x) := by
    unfold Q perturbed
    rw [hTS.self_of_nhds]
  have hqp : 0 < Q x := hQx.symm ▸ hq
  obtain ⟨U,σ,hU,hxU,hσ,hσx,hσle,hg,hl⟩ := hsupport
  obtain ⟨χ,hχ,he⟩ := Poincare.Manifold.exists_contMDiff_eq_near hU hσ hxU
  have hχx := he.self_of_nhds.trans hσx
  have hlocal : IsLocalMax (fun y => χ y * Q y) x := by
    filter_upwards [hTS,hunit,he,hU.mem_nhds hxU,
      hQ.continuous.continuousAt.eventually (eventually_gt_nhds hqp)] with y hey hu hχy hy hqy
    rw [hχy,hχx,hQx]
    refine (mul_le_mul_of_nonneg_right (hσle y hy) hqy.le).trans ?_
    have hu' := hmax y (V y) (hu.trans hv)
    unfold Q
    rw [hey]
    exact hu'
  have hcut := D.cutoff_laplacian_drift_le_of_isLocalMax (f := F)
    hχ hQ hlocal (hχx.symm ▸ hθ) hqp.le hA (inv_pos.mpr hε)
    (by rwa [gradient_local D he,hχx]) (by rwa [D.laplacian_eq_of_eventuallyEq he])
  rw [hχx,hQx] at hcut
  let qt := (-1)*rate K f t x (V x) - (2*ε)*drift D F x (speed f t)
  have hder : HasDerivAt (fun s => perturbed K f ε s x (V x)) qt t :=
    ((hf.trace_evolution K ht x (V x)).const_mul (-1)).sub
      ((hf.speed_evolution ht x).const_mul (2*ε))
  have hpar : qt + c^2 ≤ drift D F x Q := by
    have heq : drift D F x T = drift D F x S := by
      unfold drift S
      rw [D.laplacian_eq_of_eventuallyEq hTS,Poincare.mvfderiv_eq_of_eventuallyEq hTS]
    have hn : ContMDiff IR R ∞ (fun y => (-1)*T y) := contMDiff_const.mul hT
    have hs : ContMDiff IR R ∞ (fun y => (2*ε)*speed f t y) :=
      contMDiff_const.mul (hf.speed_smooth ht)
    unfold Q
    rw [drift_sub D hn hs,drift_mul,drift_mul,heq]
    let Z := D.connection (D.gradient F) x (V x) - (c/2) • V x
    change drift D F x S + c^2*g.inner x (V x) (V x) + 2*g.inner x Z Z ≤ _ at hmat
    rw [hv] at hmat
    unfold qt
    linarith only [hmat,inner_nonneg g x Z]
  exact ⟨qt,hder,spatial_estimate hθ hθ' hq hε ht hM (energy_nonneg D F x) rfl hly hpar hcut⟩


end KahlerRigidity.ExtremalSplit
