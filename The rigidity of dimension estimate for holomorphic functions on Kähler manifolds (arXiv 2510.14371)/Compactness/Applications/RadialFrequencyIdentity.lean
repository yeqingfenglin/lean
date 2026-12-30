import Applications.RadialFrequencyVariation
import Applications.RadialFrequencyGreen

/-!
# Spatial terms in the derivative of frequency

The four integrations by parts use the same potential and the same
ball. The first two remove the radial derivative of the integrand in
the height identity. The last two remove all second derivatives of
the harmonic function from the energy identity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace CheegerColding.RadialFrequency

open PoincareMT PoincareMT.LeviCivitaData KahlerRigidity.ExtremalSplit
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "Iᵣ" => (𝓡 m)
local notation "I₀" => 𝓘(ℝ,ℝ)
local notation "TX" => TangentSpace (𝓡 m)

variable {u f : X → ℝ} {w : ℝ → ℝ} {r t R : ℝ}

def test (w : ℝ → ℝ) (u f : X → ℝ) (r : ℝ) (x : X) : ℝ :=
  w (u x / r^2) * f x

omit [IsManifold (𝓡 m) ∞ X] in
theorem test_smooth (hw : ContDiff ℝ ∞ w)
    (hu : ContMDiff Iᵣ I₀ ∞ u) (hf : ContMDiff Iᵣ I₀ ∞ f) (r : ℝ) :
    ContMDiff Iᵣ I₀ ∞ (test w u f r) :=
  ((hw.comp (contDiff_id.div_const (r^2))).contMDiff.comp hu).mul hf

theorem test_green (D : LeviCivitaData g) (hw : ContDiff ℝ ∞ w)
    (hu : ContMDiff Iᵣ I₀ ∞ u) (hf : ContMDiff Iᵣ I₀ ∞ f)
    (v : X → ℝ) (r : ℝ) (x : X) :
    green D (test w u f r) v x =
      w (u x/r^2) * green D f v x +
      deriv w (u x/r^2)/r^2 * f x * pairing D u v x := by
  let L := fun z : ℝ => w (z / r^2)
  have hs : ContDiff ℝ ∞ L := hw.comp (contDiff_id.div_const _)
  have hd : deriv L (u x) = deriv w (u x/r^2)/r^2 := by
    have h := ((hw.differentiable (by simp) (u x/r^2)).hasDerivAt.comp (u x)
      ((hasDerivAt_id' (u x)).div_const (r^2))).deriv
    simpa only [mul_one_div] using! h
  change green D (fun y => (L ∘ u) y * f y) v x = _
  unfold green
  rw [pairing_mul D (hs.contMDiff.comp hu) hf]
  unfold pairing
  rw [D.gradient_comp ((hu x).mdifferentiableAt (by simp))
    ((hs.differentiable (by simp)) _),hd,map_smul,smul_apply,smul_eq_mul]
  simp only [Function.comp_apply,L]
  ring

def firstCorrection (D : LeviCivitaData g) (u f : X → ℝ) (r : ℝ) (x : X) : ℝ :=
  (-1)*green D (test weight u (fun y => f y*f y) r) u x +
    (-(2*r^2))*green D (test kernel u f r) f x

def secondCorrection (D : LeviCivitaData g) (u f : X → ℝ) (r : ℝ) (x : X) : ℝ :=
  (-(r^2))*green D (test kernel u (energy D f) r) u x +
    (2*r^2)*green D (test kernel u (pairing D f u) r) f x

def fluxCorrection (D : LeviCivitaData g) (u f : X → ℝ) (r α : ℝ) (x : X) : ℝ :=
  2*secondCorrection D u f r x +
    ((2*α)*green D (test weight u (fun y => f y*f y) r) u x +
      (-(4*α*r^2))*green D (test kernel u f r) f x)

def firstError (D : LeviCivitaData g) (u f : X → ℝ) (r : ℝ) (x : X) : ℝ :=
  deriv weight (u x/r^2)/r^2 * (energy D u x - 2*u x) * f x^2

def secondError (D : LeviCivitaData g) (u f : X → ℝ) (r : ℝ) (x : X) : ℝ :=
  2*r^2 * kernel (u x/r^2) *
    (energy D f x - D.hessian u x (D.gradient f x) (D.gradient f x)) -
  weight (u x/r^2) * (energy D u x - 2*u x) * energy D f x

def fluxError (D : LeviCivitaData g) (u f : X → ℝ) (r α : ℝ) (x : X) : ℝ :=
  2*secondError D u f r x - 2*α * firstError D u f r x

def defect (D : LeviCivitaData g) (u f : X → ℝ) (α : ℝ) (x : X) : ℝ :=
  (pairing D f u x - α*f x)^2

theorem height_identity (D : LeviCivitaData g) (hu : ContMDiff Iᵣ I₀ ∞ u)
    (hf : ContMDiff Iᵣ I₀ ∞ f) (x : X) (hΔ : D.laplacian u x = m)
    (hh : D.laplacian f x = 0) (ht : 0 < t) (hr : 0 < R) (α : ℝ) :
    dHeight (m+2*α) R (u x) (f x) t - flux (m+2*α) α R (u x) (f x) (energy D f x) t / t =
      t^(-(m+2*α))/t * (firstError D u f (t*R) x + firstCorrection D u f (t*R) x) := by
  unfold dHeight flux height mass firstError firstCorrection
  rw [test_green D (f:=fun y => f y*f y) weight_smooth hu (hf.mul hf),test_green D kernel_smooth hu hf,kernel_deriv]
  unfold green
  rw [pairing_mul D hf hf,hΔ,hh,pairing_symm D u f]
  simp only [energy,pairing]
  field_simp
  ring

theorem flux_identity (D : LeviCivitaData g) (hu : ContMDiff Iᵣ I₀ ∞ u)
    (hf : ContMDiff Iᵣ I₀ ∞ f) (x : X) (hΔ : D.laplacian u x = m)
    (hh : D.laplacian f x = 0) (ht : 0 < t) (hr : 0 < R) (α : ℝ) :
    dFlux (m+2*α) α R (u x) (f x) (energy D f x) t =
      t^(-(m+2*α))/t * ((4*weight (u x/(t*R)^2)*defect D u f α x +
        fluxError D u f (t*R) α x) + fluxCorrection D u f (t*R) α x) := by
  unfold dFlux dHeight dMass defect fluxError firstError secondError fluxCorrection
    secondCorrection
  rw [test_green D (f:=fun y => f y*f y) weight_smooth hu (hf.mul hf),test_green D kernel_smooth hu hf,
    test_green D kernel_smooth hu (energy_smooth D hf),
    test_green D kernel_smooth hu (pairing_smooth D hf hu),
    kernel_deriv,←contraction_eq D hu hf]
  unfold green contraction
  rw [pairing_mul D hf hf,hΔ,hh,pairing_symm D u f]
  simp only [energy,pairing]
  field_simp
  ring

end CheegerColding.RadialFrequency
