import KahlerRigidity.FiniteFibersLevi

/-!
# Complex Monge–Ampère density of the logarithmic potential

The rank-one determinant identity computes the Levi determinant exactly,
including at critical points of the holomorphic map. This is the
Jacobian density integrated in the weighted area formula.
-/

noncomputable section
set_option autoImplicit false

open Filter Set Complex
open scoped ComplexConjugate Topology ENNReal

namespace KahlerRigidity.CheegerColding.HolomorphicImage

variable {n : ℕ}
local notation "E" => (Fin n → ℂ)

open Matrix

private def column (u : E) : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ => u i

def metricMatrix (u : E) (c : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  c⁻¹ • (1 - column u * (c⁻¹ • (column u)ᴴ))

private theorem metric_det (u : E) (r : ℝ) {c : ℂ}
    (hc : c = ((r^2 + squareNorm u : ℝ) : ℂ)) (hne : c ≠ 0) :
    (metricMatrix u c).det = (r:ℂ)^2 / c^(n+1) := by
  rw [metricMatrix,Matrix.det_smul,det_one_sub_mul_comm,Matrix.det_fin_one,
    Fintype.card_fin,Matrix.sub_apply,Matrix.one_apply_eq,Matrix.smul_mul,Matrix.smul_apply,
    smul_eq_mul]
  have hs : ((column u)ᴴ * column u) 0 0 = (squareNorm u : ℂ) := by
    simp only [Matrix.mul_apply,column,Matrix.conjTranspose_apply,Matrix.of_apply,
      Complex.star_def,Complex.conj_mul',squareNorm,ofReal_sum,ofReal_pow]
  rw [hs]
  have h : (squareNorm u : ℂ) = c - (r:ℂ)^2 := by
    rw [hc,ofReal_add,ofReal_pow]
    ring
  rw [h,pow_succ c n,inv_pow]
  field_simp
  ring

private theorem metric_entry (L : E →L[ℂ] E) (u : E) (c : ℂ) (i j : Fin n) :
    let A := LinearMap.toMatrix' L.toLinearMap
    (Aᴴ * metricMatrix u c * A) i j =
      (pairing (L (Pi.single i 1)) (L (Pi.single j 1)) * c -
        pairing u (L (Pi.single j 1)) * pairing (L (Pi.single i 1)) u) / c^2 := by
  intro A
  rw [metricMatrix,mul_smul_comm,Matrix.smul_mul,mul_sub,mul_one,sub_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc (Aᴴ * column u),Matrix.smul_mul,
    Matrix.smul_apply,Matrix.sub_apply,
    Matrix.mul_apply (M := Aᴴ * column u),Fintype.sum_unique,Matrix.smul_apply]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,column,Matrix.of_apply,A,
    LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe,Complex.star_def,pairing,smul_eq_mul]
  by_cases hc : c = 0
  · simp [hc]
  field_simp

variable {G : (Fin n → ℂ) → Fin n → ℂ} {x : Fin n → ℂ}

theorem leviMatrix_log (hg : AnalyticAt ℂ G x) (z : E) {r : ℝ} (hr : 0 < r) :
    let A := LinearMap.toMatrix' (fderiv ℂ G x).toLinearMap
    leviMatrix (logPotential G z r) x =
      Aᴴ * metricMatrix (G x-z) (charge G z r x) * A := by
  intro A
  ext i j
  rw [leviMatrix,Matrix.of_apply,logPotential_second hg _ _ _ hr]
  exact (metric_entry _ _ _ _ _).symm

theorem levi_det_log (hg : AnalyticAt ℂ G x) (z : E) {r : ℝ} (hr : 0 < r) :
    (leviMatrix (logPotential G z r) x).det =
      ((‖(fderiv ℂ G x).det‖^2 * (r^2 / (charge G z r x)^(n+1)) : ℝ) : ℂ) := by
  rw [leviMatrix_log hg _ hr,det_mul,det_mul,det_conjTranspose,LinearMap.det_toMatrix',
    metric_det (G x-z) r (c := (charge G z r x : ℂ)) rfl (charge_ne G z x hr),Complex.star_def]
  rw [show LinearMap.det (fderiv ℂ G x).toLinearMap = (fderiv ℂ G x).det from rfl]
  rw [ofReal_mul,ofReal_div,ofReal_pow,ofReal_pow,ofReal_pow,← Complex.conj_mul']
  ring

theorem levi_density_log (hg : AnalyticAt ℂ G x) (z : E) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (leviMatrix (logPotential G z r) x).det.re =
      ENNReal.ofReal (‖(fderiv ℂ G x).det‖^2) * kernel z r (G x) := by
  rw [levi_det_log hg z hr,ofReal_re,ENNReal.ofReal_mul (sq_nonneg _)]
  rfl

end KahlerRigidity.CheegerColding.HolomorphicImage
