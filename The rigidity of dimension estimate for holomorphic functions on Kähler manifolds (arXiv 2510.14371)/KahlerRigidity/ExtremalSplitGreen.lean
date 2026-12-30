import KahlerRigidity.ExtremalSplitBasic
import PoincareLib.Geometry.Riemannian.Elliptic.Dirichlet.WeakEquation
import PoincareLib.Geometry.Riemannian.ScalarOperators.Product

/-!
# Three localized integrations by parts

The cutoff errors contain only first derivatives of the cutoff, the heat
density and the harmonic function. This is crucial on a complete manifold
where the curvature need not be bounded. The interior Hessian contraction
will be tested by the matrix Harnack inequality.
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


variable {u v H χ : X → ℝ}

def pairing (D : LeviCivitaData g) (u v : X → ℝ) (x : X) :=
  g.inner x (D.gradient u x) (D.gradient v x)

theorem pairing_smooth (D : LeviCivitaData g)
    (hu : ContMDiff IR R ∞ u) (hv : ContMDiff IR R ∞ v) :
    ContMDiff IR R ∞ (pairing D u v) := D.contMDiff_inner_gradient hu hv

theorem pairing_symm (D : LeviCivitaData g) (u v : X → ℝ) (x : X) :
    pairing D u v x = pairing D v u x := g.symm x _ _

theorem pairing_mul (D : LeviCivitaData g) (hu : ContMDiff IR R ∞ u)
    (hv : ContMDiff IR R ∞ v) (w : X → ℝ) (x : X) :
    pairing D (fun y => u y * v y) w x =
      u x * pairing D v w x + v x * pairing D u w x := by
  unfold pairing
  rw [D.gradient_mul ((hu x).mdifferentiableAt (by simp)) ((hv x).mdifferentiableAt (by simp))]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]

theorem pairing_deriv (D : LeviCivitaData g) (hu : ContMDiff IR R ∞ u)
    (hv : ContMDiff IR R ∞ v) (w : X → ℝ) (x : X) :
    pairing D (pairing D u v) w x =
      D.hessian u x (D.gradient w x) (D.gradient v x) +
      D.hessian v x (D.gradient w x) (D.gradient u x) := by
  let : Bundle.RiemannianBundle (TangentSpace IR : X → Type _) := ⟨g.toRiemannianMetric⟩
  let a := D.gradient w x
  have h := D.metricCompatible.mvfderiv_inner_eq
    (FiberBundle.extend (EuclideanSpace ℝ (Fin m)) a)
    ((D.contMDiffAt_gradient (hu x)).mdifferentiableAt (by simp))
    ((D.contMDiffAt_gradient (hv x)).mdifferentiableAt (by simp))
  change mvfderiv IR (pairing D u v) x
    (FiberBundle.extend (EuclideanSpace ℝ (Fin m)) a x) =
      g.inner x (D.connection (D.gradient u) x
        (FiberBundle.extend (EuclideanSpace ℝ (Fin m)) a x)) (D.gradient v x) +
      g.inner x (D.gradient u x) (D.connection (D.gradient v) x
        (FiberBundle.extend (EuclideanSpace ℝ (Fin m)) a x)) at h
  simp only [FiberBundle.extend_apply_self] at h
  rw [pairing,D.inner_gradient,D.hessian_eq_inner_connection_gradient (hu x),
    D.hessian_eq_inner_connection_gradient (hv x)]
  rw [g.symm x (D.gradient u x)] at h
  exact h

def contraction (D : LeviCivitaData g) (H u : X → ℝ) (x : X) :=
  pairing D (pairing D u H) u x - (1/2) * pairing D (energy D u) H x

theorem contraction_smooth (D : LeviCivitaData g) (hH : ContMDiff IR R ∞ H)
    (hu : ContMDiff IR R ∞ u) : ContMDiff IR R ∞ (contraction D H u) :=
  (pairing_smooth D (pairing_smooth D hu hH) hu).sub
    (contMDiff_const.mul (pairing_smooth D (energy_smooth D hu) hH))

theorem contraction_eq (D : LeviCivitaData g) (hH : ContMDiff IR R ∞ H)
    (hu : ContMDiff IR R ∞ u) (x : X) :
    contraction D H u x = D.hessian H x (D.gradient u x) (D.gradient u x) := by
  unfold contraction energy
  rw [pairing_deriv D hu hH]
  have hh := pairing_deriv D hu hu H x
  unfold pairing at hh
  unfold pairing
  rw [hh,D.hessian_symm hu x (D.gradient u x)]
  ring

variable [MeasurableSpace X] [BorelSpace X]

def avg (g : RiemannianMetric m X) (χ F : X → ℝ) :=
  ∫ x, χ x * F x ∂g.volumeMeasure

theorem avg_integrable (g : RiemannianMetric m X)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hu : Continuous u) :
    Integrable (fun x => χ x * u x) g.volumeMeasure :=
  (hχ.mul hu).integrable_of_hasCompactSupport hc.mul_right

theorem avg_add (g : RiemannianMetric m X)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hu : Continuous u) (hv : Continuous v) :
    avg g χ (fun x => u x + v x) = avg g χ u + avg g χ v := by
  unfold avg
  simp_rw [mul_add]
  exact integral_add (avg_integrable g hχ hc hu) (avg_integrable g hχ hc hv)

theorem avg_sub (g : RiemannianMetric m X)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hu : Continuous u) (hv : Continuous v) :
    avg g χ (fun x => u x - v x) = avg g χ u - avg g χ v := by
  unfold avg
  simp_rw [mul_sub]
  exact integral_sub (avg_integrable g hχ hc hu) (avg_integrable g hχ hc hv)

theorem avg_smul (g : RiemannianMetric m X) (χ u : X → ℝ) (c : ℝ) :
    avg g χ (fun x => c * u x) = c * avg g χ u := by
  unfold avg
  simp_rw [mul_left_comm _ c]
  rw [integral_const_mul]

def boundary (D : LeviCivitaData g) (χ u v : X → ℝ) :=
  ∫ x, u x * pairing D χ v x ∂g.volumeMeasure

theorem boundary_integrable (D : LeviCivitaData g) (hχ : ContMDiff IR R ∞ χ)
    (hc : HasCompactSupport χ) (hu : Continuous u) (hv : ContMDiff IR R ∞ v) :
    Integrable (fun x => u x * pairing D χ v x) g.volumeMeasure := by
  apply (hu.mul (pairing_smooth D hχ hv).continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc.isCompact
  intro x hx
  by_contra h
  exact hx (by simp [pairing,D.gradient_eq_zero_of_notMem_tsupport h])

theorem weighted_green (D : LeviCivitaData g) (hχ : ContMDiff IR R ∞ χ)
    (hc : HasCompactSupport χ) (hu : ContMDiff IR R ∞ u) (hv : ContMDiff IR R ∞ v) :
    avg g χ (fun x => u x * D.laplacian v x) + avg g χ (pairing D u v) +
      boundary D χ u v = 0 := by
  have he := Dirichlet.integral_mul_laplacian_of_compact_test (D:=D) (hχ.mul hu) hv hc.mul_right
  change (∫ x, χ x * u x * D.laplacian v x ∂g.volumeMeasure) =
    -(∫ x, pairing D (fun y => χ y * u y) v x ∂g.volumeMeasure) at he
  simp_rw [pairing_mul D hχ hu,mul_assoc] at he
  rw [integral_add (avg_integrable g hχ.continuous hc (pairing_smooth D hu hv).continuous)
    (boundary_integrable D hχ hc hu.continuous hv)] at he
  unfold avg boundary
  linarith

/-- Three integrations by parts for one real harmonic function. The
Hessian contraction identity uses the previous gradient formula. -/
theorem moment_identities (D : LeviCivitaData g) (hχ : ContMDiff IR R ∞ χ)
    (hc : HasCompactSupport χ) (hu : ContMDiff IR R ∞ u) (hΔ : ∀ x, D.laplacian u x = 0)
    (hH : ContMDiff IR R ∞ H) :
    let I' := avg g χ (fun x => u x^2 * D.laplacian H x)
    let E := avg g χ (fun x => energy D u x * H x)
    let E' := avg g χ (fun x => energy D u x * D.laplacian H x)
    let P := avg g χ (fun x => u x * pairing D u H x)
    let J := avg g χ (contraction D H u)
    let G := boundary D χ (fun x => u x * H x) u
    I' - 2*E = 2*G - boundary D χ (fun x => u x^2) H ∧
    E' - 2*J = 2*boundary D χ (pairing D u H) u - boundary D χ (energy D u) H ∧
    P + E = -G := by
  intro I' E E' P J G
  have hs : ContMDiff IR R ∞ (fun x => u x^2) := by
    simpa only [sq] using! hu.mul hu
  have hpair := pairing_smooth D hu hH
  have he := energy_smooth D hu
  have h₁ := weighted_green D hχ hc hs hH
  have h₂ := weighted_green D hχ hc he hH
  have h₃ := weighted_green D hχ hc (u:=fun x => u x * H x) (hu.mul hH) hu
  have h₄ := weighted_green D hχ hc hpair hu
  have ha : pairing D (fun x => u x^2) H = fun x => 2 * (u x * pairing D u H x) := by
    funext x
    simp only [sq,pairing_mul D hu hu,two_mul]
  have hb : pairing D (fun x => u x * H x) u =
      fun x => u x * pairing D u H x + energy D u x * H x := by
    funext x
    rw [pairing_mul D hu hH,pairing_symm D H u,mul_comm (H x)]
    rfl
  rw [ha,avg_smul] at h₁
  rw [hb,avg_add g (u:=fun x => u x * pairing D u H x)
    (v:=fun x => energy D u x * H x) hχ.continuous hc (hu.continuous.mul hpair.continuous)
    (he.continuous.mul hH.continuous)] at h₃
  have hz (f : X → ℝ) : avg g χ (fun x => f x * D.laplacian u x) = 0 := by
    simp [avg,hΔ]
  rw [hz] at h₃ h₄
  have hj : J = avg g χ (pairing D (pairing D u H) u) -
      (1/2) * avg g χ (pairing D (energy D u) H) := by
    unfold J contraction
    rw [avg_sub g (v:=fun x => (1/2) * pairing D (energy D u) H x)
      hχ.continuous hc (pairing_smooth D hpair hu).continuous
      (continuous_const.mul (pairing_smooth D he hH).continuous),avg_smul]
  change I' + 2*P + _ = 0 at h₁
  change E' + _ + _ = 0 at h₂
  change 0 + (P + E) + G = 0 at h₃
  exact ⟨by linarith only [h₁,h₃],by linarith only [h₂,h₄,hj],by linarith only [h₃]⟩

end KahlerRigidity.ExtremalSplit
