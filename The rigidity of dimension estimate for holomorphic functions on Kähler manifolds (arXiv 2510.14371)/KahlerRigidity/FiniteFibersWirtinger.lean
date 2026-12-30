import KahlerRigidity.FiniteFibersKernel

/-!
# Directional Wirtinger derivatives

The two real line derivatives along h and i h determine the complex
linear and conjugate-linear parts. We record the elementary product,
quotient, conjugation and logarithm rules to compute a Levi matrix.
-/

noncomputable section
set_option autoImplicit false

open Filter Set Complex
open scoped ComplexConjugate Topology ENNReal

namespace KahlerRigidity.CheegerColding.HolomorphicImage

variable {n : ℕ}
local notation "E" => (Fin n → ℂ)

def directional (f : E → ℂ) (x h : E) : ℂ :=
  deriv (fun t : ℝ => f (x + t • h)) 0

def wirtinger (f : E → ℂ) (x h : E) : ℂ :=
  (directional f x h - I * directional f x (I • h)) / 2

def antiWirtinger (f : E → ℂ) (x h : E) : ℂ :=
  (directional f x h + I * directional f x (I • h)) / 2

def HasWirtinger (f : E → ℂ) (x h : E) (a b : ℂ) : Prop :=
  HasDerivAt (fun t : ℝ => f (x + t • h)) (a + b) 0 ∧
    HasDerivAt (fun t : ℝ => f (x + t • I • h)) (I * (a-b)) 0

namespace HasWirtinger

variable {f g : (Fin n → ℂ) → ℂ} {x h : Fin n → ℂ} {a b c d : ℂ}

theorem first (hf : HasWirtinger f x h a b) : wirtinger f x h = a := by
  rw [wirtinger,directional,directional,hf.1.deriv,hf.2.deriv,← mul_assoc,I_mul_I]
  ring

theorem second (hf : HasWirtinger f x h a b) : antiWirtinger f x h = b := by
  rw [antiWirtinger,directional,directional,hf.1.deriv,hf.2.deriv,← mul_assoc,I_mul_I]
  ring

theorem congr (hf : HasWirtinger f x h a b) (he : g =ᶠ[𝓝 x] f) : HasWirtinger g x h a b := by
  have hm (v : E) : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • v) from by fun_prop).tendsto 0
  exact ⟨hf.1.congr_of_eventuallyEq (he.comp_tendsto (hm _)),
    hf.2.congr_of_eventuallyEq (he.comp_tendsto (hm _))⟩

theorem holomorphic (hf : DifferentiableAt ℂ f x) (h : E) :
    HasWirtinger f x h (fderiv ℂ f x h) 0 := by
  have hd (v : E) : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℂ f x v) 0 := by
    have hh : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
    exact (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq _ hh (by simp)
  exact ⟨by simpa using hd h,by simpa using hd (I • h)⟩

theorem const (x h : E) (c : ℂ) : HasWirtinger (fun _ => c) x h 0 0 := by
  simp [HasWirtinger,hasDerivAt_const]

theorem add (hf : HasWirtinger f x h a b) (hg : HasWirtinger g x h c d) :
    HasWirtinger (fun y => f y + g y) x h (a+c) (b+d) := by
  constructor
  · rw [show a+c+(b+d) = (a+b)+(c+d) by ring]
    exact hf.1.add hg.1
  · rw [show I * (a+c-(b+d)) = I*(a-b)+I*(c-d) by ring]
    exact hf.2.add hg.2

theorem mul (hf : HasWirtinger f x h a b) (hg : HasWirtinger g x h c d) :
    HasWirtinger (fun y => f y * g y) x h (a * g x + f x * c) (b * g x + f x * d) := by
  constructor
  · convert hf.1.mul hg.1 using 1
    all_goals try rfl
    simp only [zero_smul,add_zero]
    ring
  · convert hf.2.mul hg.2 using 1
    all_goals try rfl
    simp only [zero_smul,add_zero]
    ring

theorem div (hf : HasWirtinger f x h a b) (hg : HasWirtinger g x h c d) (hne : g x ≠ 0) :
    HasWirtinger (fun y => f y / g y) x h ((a * g x - f x * c) / (g x)^2)
      ((b * g x - f x * d) / (g x)^2) := by
  constructor
  · convert hf.1.div hg.1 (by simpa using hne) using 1
    all_goals try rfl
    simp only [zero_smul,add_zero]
    ring
  · convert hf.2.div hg.2 (by simpa using hne) using 1
    all_goals try rfl
    simp only [zero_smul,add_zero]
    ring

theorem conjugate (hf : HasWirtinger f x h a b) :
    HasWirtinger (fun y => conj (f y)) x h (conj b) (conj a) := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hd {v : E} {c : ℂ} (hh : HasDerivAt (fun t : ℝ => f (x + t • v)) c 0) :
      HasDerivAt (fun t : ℝ => conj (f (x + t • v))) (conj c) 0 :=
    L.hasFDerivAt.comp_hasDerivAt _ hh
  constructor
  · simpa [add_comm] using hd hf.1
  · convert hd hf.2 using 1
    simp only [map_mul,map_sub,conj_I]
    ring

theorem sum {ι : Type*} [Fintype ι] {f : ι → E → ℂ} {a b : ι → ℂ}
    (hf : ∀ i, HasWirtinger (f i) x h (a i) (b i)) :
    HasWirtinger (fun y => ∑ i, f i y) x h (∑ i, a i) (∑ i, b i) := by
  constructor
  · rw [← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun i _ => (hf i).1
  · rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact HasDerivAt.fun_sum fun i _ => (hf i).2

private theorem log_line {f : ℝ → ℝ} {a : ℂ}
    (hf : HasDerivAt (fun t => (f t : ℂ)) a 0) (hne : f 0 ≠ 0) :
    HasDerivAt (fun t => (Real.log (f t) : ℂ)) (a / f 0) 0 := by
  have hr : HasDerivAt f a.re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hf
  have he := hf.unique hr.ofReal_comp
  simpa only [ofReal_div,← he] using (hr.log hne).ofReal_comp

theorem log {f : E → ℝ} (hf : HasWirtinger (fun y => (f y : ℂ)) x h a b) (hne : f x ≠ 0) :
    HasWirtinger (fun y => (Real.log (f y) : ℂ)) x h (a / f x) (b / f x) := by
  constructor
  · convert log_line (f := fun t => f (x + t • h)) hf.1 (by simpa using hne) using 1
    simp only [zero_smul,add_zero]
    ring
  · convert log_line (f := fun t => f (x + t • I • h)) hf.2 (by simpa using hne) using 1
    simp only [zero_smul,add_zero]
    ring

end HasWirtinger

end KahlerRigidity.CheegerColding.HolomorphicImage
