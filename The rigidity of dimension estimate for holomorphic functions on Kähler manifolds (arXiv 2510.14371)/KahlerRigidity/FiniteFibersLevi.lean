import KahlerRigidity.FiniteFibersWirtinger

/-!
# The Levi matrix of the logarithmic potential

The potential is log of the squared Euclidean distance of the
holomorphic map from a prescribed target, regularized by adding r²
before taking the logarithm. The two derivatives below are the actual
Wirtinger derivatives computed along real lines.
-/

noncomputable section
set_option autoImplicit false

open Filter Set Complex
open scoped ComplexConjugate Topology ENNReal

namespace KahlerRigidity.CheegerColding.HolomorphicImage

variable {n : ℕ}
local notation "E" => (Fin n → ℂ)

variable {G : (Fin n → ℂ) → Fin n → ℂ} {x : Fin n → ℂ}

def charge (G : E → E) (z : E) (r : ℝ) (x : E) : ℝ :=
  r^2 + squareNorm (G x - z)

def logPotential (G : E → E) (z : E) (r : ℝ) (x : E) : ℂ :=
  Real.log (charge G z r x)

def pairing (u v : E) : ℂ := ∑ i, conj (u i) * v i

theorem charge_pos (G : E → E) (z x : E) {r : ℝ} (hr : 0 < r) :
    0 < charge G z r x := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (squareNorm_nonneg _)

theorem charge_ne (G : E → E) (z x : E) {r : ℝ} (hr : 0 < r) :
    (charge G z r x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (charge_pos G z x hr).ne'

private theorem coord_derivative (hg : DifferentiableAt ℂ G x) (z h : E) (i : Fin n) :
    HasWirtinger (fun y => (G y - z) i) x h (fderiv ℂ G x h i) 0 := by
  let L : E →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hd : HasFDerivAt (fun y => (G y - z) i) (L.comp (fderiv ℂ G x)) x :=
    L.hasFDerivAt.comp x (hg.hasFDerivAt.sub_const z)
  have h' := HasWirtinger.holomorphic hd.differentiableAt h
  rw [hd.fderiv] at h'
  exact h'

theorem charge_derivative (hg : DifferentiableAt ℂ G x) (z h : E) (r : ℝ) :
    HasWirtinger (fun y => (charge G z r y : ℂ)) x h
      (pairing (G x-z) (fderiv ℂ G x h)) (pairing (fderiv ℂ G x h) (G x-z)) := by
  have he := (HasWirtinger.const x h ((r^2 : ℝ) : ℂ)).add
    (HasWirtinger.sum (fun i => (coord_derivative hg z h i).conjugate.mul
      (coord_derivative hg z h i)))
  simp only [map_zero,zero_mul,mul_zero,zero_add,add_zero] at he
  apply he.congr
  exact Eventually.of_forall fun y => by
    simp only [charge,squareNorm,ofReal_add,ofReal_sum,ofReal_pow,Complex.conj_mul']

theorem logPotential_first (hg : DifferentiableAt ℂ G x) (z h : E)
    {r : ℝ} (hr : 0 < r) :
    wirtinger (logPotential G z r) x h =
      pairing (G x-z) (fderiv ℂ G x h) / charge G z r x :=
  ((charge_derivative hg z h r).log (charge_pos _ _ _ hr).ne').first

private theorem pairing_second (hg : AnalyticAt ℂ G x) (z h k : E) :
    ∃ b, HasWirtinger (fun y => pairing (G y-z) (fderiv ℂ G y h)) x k b
      (pairing (fderiv ℂ G x k) (fderiv ℂ G x h)) := by
  have hd (i : Fin n) : DifferentiableAt ℂ (fun y => fderiv ℂ G y h i) x := by
    let L : E →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact L.differentiableAt.comp x
      (hg.fderiv.differentiableAt.clm_apply (differentiableAt_const h))
  have he := HasWirtinger.sum (fun i => (coord_derivative hg.differentiableAt z k i).conjugate.mul
    (HasWirtinger.holomorphic (hd i) k))
  simp only [mul_zero,add_zero] at he
  exact ⟨_,he⟩

theorem logPotential_second (hg : AnalyticAt ℂ G x) (z h k : E)
    {r : ℝ} (hr : 0 < r) :
    antiWirtinger (fun y => wirtinger (logPotential G z r) y h) x k =
      (pairing (fderiv ℂ G x k) (fderiv ℂ G x h) * charge G z r x -
        pairing (G x-z) (fderiv ℂ G x h) * pairing (fderiv ℂ G x k) (G x-z)) /
      (charge G z r x : ℂ)^2 := by
  obtain ⟨b,hb⟩ := pairing_second hg z h k
  have he := hb.div (charge_derivative hg.differentiableAt z k r) (charge_ne _ _ _ hr)
  apply HasWirtinger.second
    (a := (b * charge G z r x - pairing (G x-z) (fderiv ℂ G x h) *
      pairing (G x-z) (fderiv ℂ G x k)) / (charge G z r x : ℂ)^2)
  exact he.congr (hg.eventually_analyticAt.mono fun _ hh => logPotential_first
    hh.differentiableAt _ _ hr)

/-- Row i is the conjugate derivative and column j the complex derivative. -/
def leviMatrix (u : E → ℂ) (x : E) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    antiWirtinger (fun y => wirtinger u y (Pi.single j 1)) x (Pi.single i 1)

end KahlerRigidity.CheegerColding.HolomorphicImage
