import Applications.RadialFrequencyIdentity
import Applications.RadialFrequencyIntegral

/-!
# First and second variation formulas on a fixed ball

After spatial integrations by parts the derivatives of the two moments
contain only the Euler defect and the errors in the radial potential.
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

variable {u f : X → ℝ}

theorem firstError_continuous (D : LeviCivitaData g)
    (hu : ContMDiff Iᵣ I₀ ∞ u) (hf : ContMDiff Iᵣ I₀ ∞ f) (r : ℝ) :
    Continuous (firstError D u f r) := by
  have hw := (contDiff_infty_iff_deriv.mp weight_smooth).2.continuous
  have hg := (energy_smooth D hu).continuous
  have hu' := hu.continuous
  have hf' := hf.continuous
  unfold firstError
  fun_prop

theorem fluxError_continuous (D : LeviCivitaData g)
    (hu : ContMDiff Iᵣ I₀ ∞ u) (hf : ContMDiff Iᵣ I₀ ∞ f) (r α : ℝ) :
    Continuous (fluxError D u f r α) := by
  have hw := weight_smooth.continuous
  have hk := kernel_smooth.continuous
  have hf' := (energy_smooth D hf).continuous
  have hg := (energy_smooth D hu).continuous
  have he := firstError_continuous D hu hf r
  have hh := (contraction_smooth D hu hf).continuous
  have hu' := hu.continuous
  unfold fluxError secondError
  simp_rw [←contraction_eq D hu hf]
  fun_prop

theorem defect_continuous (D : LeviCivitaData g)
    (hu : ContMDiff Iᵣ I₀ ∞ u) (hf : ContMDiff Iᵣ I₀ ∞ f) (α : ℝ) :
    Continuous (defect D u f α) :=
  ((pairing_smooth D hf hu).continuous.sub (continuous_const.mul hf.continuous)).pow 2

def dissipation (D : LeviCivitaData g) (u f : X → ℝ) (r α : ℝ) (x : X) :=
  4*weight (u x/r^2)*defect D u f α x

theorem dissipation_continuous (D : LeviCivitaData g)
    (hu : ContMDiff Iᵣ I₀ ∞ u) (hf : ContMDiff Iᵣ I₀ ∞ f) (r α : ℝ) :
    Continuous (dissipation D u f r α) :=
  (continuous_const.mul (weight_smooth.continuous.comp
    (hu.continuous.div_const (r^2)))).mul (defect_continuous D hu hf α)

variable [MeasurableSpace X] [BorelSpace X] {p : X} {s r R t : ℝ}

def A (g : RiemannianMetric m X) (p : X) (u f : X → ℝ) (r R α t : ℝ) :=
  ∫ x in ball p r, height (m+2*α) R (u x) (f x) t ∂g.volumeMeasure

def B (D : LeviCivitaData g) (p : X) (u f : X → ℝ) (r R α t : ℝ) :=
  ∫ x in ball p r, flux (m+2*α) α R (u x) (f x) (energy D f x) t ∂g.volumeMeasure

variable [ProperSpace X]

theorem corrections_cancel (D : LeviCivitaData g) (hu : ContMDiff Iᵣ I₀ ∞ u)
    (hf : ContMDiff Iᵣ I₀ ∞ f) (hs : s < r) (ρ α : ℝ)
    (hout : ∀ x ∈ ball p r, x ∉ closedBall p s → 2 ≤ u x/ρ^2) :
    Cancels g.volumeMeasure (ball p r) (firstCorrection D u f ρ) ∧
    Cancels g.volumeMeasure (ball p r) (fluxCorrection D u f ρ α) := by
  have h₁ := green_cancels (p:=p) D (test_smooth weight_smooth hu
    (f:=fun x => f x*f x) (hf.mul hf) ρ) hu hs
    (fun x hx hy => by rw [test,weight_zero (hout x hx hy),zero_mul])
  have h₂ := green_cancels (p:=p) D (test_smooth kernel_smooth hu hf ρ) hf hs
    (fun x hx hy => by rw [test,kernel_zero (hout x hx hy),zero_mul])
  have h₃ := green_cancels (p:=p) D (test_smooth kernel_smooth hu (energy_smooth D hf) ρ)
    hu hs (fun x hx hy => by rw [test,kernel_zero (hout x hx hy),zero_mul])
  have h₄ := green_cancels (p:=p) D (test_smooth kernel_smooth hu (pairing_smooth D hf hu) ρ)
    hf hs (fun x hx hy => by rw [test,kernel_zero (hout x hx hy),zero_mul])
  refine ⟨h₁.combine h₂ (-1) (-(2*ρ^2)),?_⟩
  have hh := (h₃.combine h₄ (-(ρ^2)) (2*ρ^2)).combine (h₁.combine h₂ (2*α) (-(4*α*ρ^2))) 2 1
  simpa only [one_mul] using! hh

theorem moment_derivatives (D : LeviCivitaData g) (hu : ContMDiff Iᵣ I₀ ∞ u)
    (hf : ContMDiff Iᵣ I₀ ∞ f) (hh : ∀ x, D.laplacian f x = 0)
    (hΔ : ∀ x ∈ ball p r, D.laplacian u x = m)
    (hs : s < r) (ht : 0 < t) (hr : 0 < R) (α : ℝ)
    (hout : ∀ x ∈ ball p r, x ∉ closedBall p s → 2 ≤ u x/(t*R)^2) :
    let c := t^(-(m+2*α))/t
    HasDerivAt (A g p u f r R α) (B D p u f r R α t / t +
      c * ∫ x in ball p r, firstError D u f (t*R) x ∂g.volumeMeasure) t ∧
    HasDerivAt (B D p u f r R α)
      (c * ((∫ x in ball p r, dissipation D u f (t*R) α x ∂g.volumeMeasure) +
        ∫ x in ball p r, fluxError D u f (t*R) α x ∂g.volumeMeasure)) t := by
  intro c
  let _ := g.volumeMeasure_isLocallyFinite
  obtain ⟨h₁,h₂⟩ := corrections_cancel D hu hf hs _ α hout
  have hi := integrable_ball_of_continuous (ν:=g.volumeMeasure)
    (firstError_continuous D hu hf (t*R)) p r
  have hj := integrable_ball_of_continuous (ν:=g.volumeMeasure)
    (fluxError_continuous D hu hf (t*R) α) p r
  have hk := integrable_ball_of_continuous (ν:=g.volumeMeasure)
    (dissipation_continuous D hu hf (t*R) α) p r
  let G := fun x => flux (m+2*α) α R (u x) (f x) (energy D f x) t
  have hG : IntegrableOn G (ball p r) g.volumeMeasure :=
    integrable_ball_of_continuous (flux_continuous hu.continuous hf.continuous
      (energy_smooth D hf).continuous _ _ _ _) _ _
  constructor
  · convert! height_integral_deriv g.volumeMeasure p r ht hr (m+2*α)
      hu.continuous hf.continuous using 1
    have he := setIntegral_congr_fun (μ:=g.volumeMeasure) measurableSet_ball
      (f:=fun x => dHeight (m+2*α) R (u x) (f x) t)
      (g:=fun x => G x/t + c * (firstError D u f (t*R) x + firstCorrection D u f (t*R) x))
      (fun x hx => (sub_eq_iff_eq_add.mp (height_identity D hu hf x
        (hΔ x hx) (hh x) ht hr α)).trans (add_comm _ _))
    rw [he,integral_add (f:=fun x => G x/t) (g:=fun x => c * (firstError D u f (t*R) x + firstCorrection D u f (t*R) x)) (hG.div_const _) ((hi.add h₁.integrable).const_mul _),
      integral_div,integral_const_mul,integral_add hi h₁.integrable,h₁.zero,add_zero]
    rfl
  · convert! flux_integral_deriv g.volumeMeasure p r ht hr (m+2*α) α
      hu.continuous hf.continuous (energy_smooth D hf).continuous using 1
    have he := setIntegral_congr_fun (μ:=g.volumeMeasure) measurableSet_ball
      (f:=fun x => dFlux (m+2*α) α R (u x) (f x) (energy D f x) t)
      (g:=fun x => c * ((dissipation D u f (t*R) α x + fluxError D u f (t*R) α x)
        + fluxCorrection D u f (t*R) α x))
      (fun x hx => flux_identity D hu hf x (hΔ x hx) (hh x) ht hr α)
    rw [he,integral_const_mul,integral_add (f:=fun x => dissipation D u f (t*R) α x + fluxError D u f (t*R) α x) (hk.add hj) h₂.integrable,h₂.zero,add_zero,
      integral_add hk hj]

end CheegerColding.RadialFrequency
