import HessianEstimates.Operator
import HessianEstimates.DeGiorgi

/-!
# Passing to the limit in the boundary-relative ABP estimate

The contact region is measured from the boundary supremum. This is
necessary when that supremum is negative (see Boundary.lean).
-/

noncomputable section
namespace HessianEstimates.Classical
open Filter Set MeasureTheory
open scoped Topology

variable {n k : ℕ} {Ω : Set (Space n)} {u : Space n → ℝ}

/-- The corrected positive set after subtracting the boundary value b. -/
def region (Ω : Set (Space n)) (k : ℕ) (u : Space n → ℝ) (b : ℝ) :=
  {x ∈ Ω | b < u x ∧ 0 < S k (-u) x}

theorem shift_region (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (b : ℝ) :
    region Ω k (fun x => u x - b) 0 = region Ω k u b := by
  ext x
  simp only [region, mem_ofPred_eq, sub_pos]
  apply and_congr_right
  intro hx
  have hh : hessian (-(fun y => u y - b)) x = hessian (-u) x := by
    rw [show -(fun y => u y - b) = -u + (fun _ => b) by
      funext y; simp; ring]
    have h : ContDiffAt ℝ (↑(2:ℕ)) (-u) x := by
      norm_num
      exact (hu x hx).neg
    simp only [hessian, iteratedFDeriv_add_apply h (contDiffAt_const (c := b)),
      iteratedFDeriv_const_of_ne two_ne_zero, Pi.zero_apply, add_zero]
  simp only [S, hh]

/-- The pointwise dichotomy used to construct the weight F in Section 3. -/
theorem auxiliary_dichotomy {Φ : ℝ → ℝ} (hp : ∀ z, 0 < Φ z) (hm : Monotone Φ)
    {g t H : ℝ} (h : Real.exp g * Φ g / Φ t ≤ H) :
    Real.exp g ≤ H + min (Real.exp t) (Real.exp g) := by
  have hH := (div_pos (mul_pos (Real.exp_pos g) (hp g)) (hp t)).le.trans h
  rcases le_total g t with hl | hl
  · rw [min_eq_right (Real.exp_le_exp.mpr hl)]
    exact le_add_of_nonneg_left hH
  · refine le_trans (le_trans ?_ h) (le_add_of_nonneg_right (by positivity))
    exact (le_div_iff₀ (hp t)).mpr
      (mul_le_mul_of_nonneg_left (hm hl) (Real.exp_pos _).le)

/-- The approximating densities enter only through their total weighted
integrals and the auxiliary weighted moments. The constants are uniform in i. -/
theorem abp_of_moments (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hk : 0 < k) {Φ : ℝ → ℝ} {p D M L b : ℝ}
    (hp : (k:ℝ)+1 < p) (hD : 0 < D)
    {N : ℕ → ℝ} {μ : ℕ → Measure (Space n)} {ψ : ℕ → Space n → ℝ}
    (hb : b = sSup (u '' frontier Ω))
    (hn : Tendsto N atTop (𝓝 (∫ x in region Ω k u b,
      S k (-u) x * Φ (Real.log (S k (-u) x)))))
    (hfin : ∀ i, μ i Ω ≠ ⊤) (hm : ∀ i, (μ i).real Ω ≤ M)
    (hsupp : ∀ i V, V ⊆ Ω → IsOpen V → V.Nonempty → 0 < μ i V)
    (hψ : ∀ i, ∀ x ∈ Ω, 0 ≤ ψ i x)
    (hc : ∀ i, ContinuousOn ((fun x => u x - b) + ψ i) Ω)
    (hmom : ∀ i, ∀ s ≥ L * N i ^ (k:ℝ)⁻¹,
      let w := (fun x => u x - b) + ψ i
      let V := above Ω w s
      let A := ∫ x in V, w x - s ∂μ i
      IntegrableOn (fun x => w x - s) V (μ i) ∧
      A ≤ A ^ (1/((k:ℝ)+1)) * (D * (μ i).real V ^ (1 - 1/p))) :
    let δ := (1 - 1/p)*(((k:ℝ)+1)/k)-1
    sSup (u '' Ω) ≤ sSup (u '' frontier Ω) +
      2 * D^(((k:ℝ)+1)/k) * M^δ / (1 - (2:ℝ)^(-δ)) +
      L * (∫ x in region Ω k u b, S k (-u) x * Φ (Real.log (S k (-u) x))) ^ (k:ℝ)⁻¹ := by
  intro δ
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp' : 0 < p := by linarith
  have hd : 0 < δ := by unfold δ; field_simp; nlinarith
  have hd' : 0 < 1 - (2:ℝ)^(-δ) := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
    exact sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hd)
  rw [← hb]
  apply csSup_le (hne.image u)
  rintro _ ⟨x,hx,rfl⟩
  let C := 2 * D^(((k:ℝ)+1)/k) * M^δ / (1 - (2:ℝ)^(-δ))
  apply ge_of_tendsto' (((hn.rpow_const (Or.inr (by positivity : 0 ≤ (k:ℝ)⁻¹))).const_mul L).const_add (b+C))
  intro i
  have h := abp_iteration hΩ (hfin i) (hsupp i) (hψ i) (hc i) hD hk' hp
    (fun s hs => (hmom i s hs).1) (fun s hs => (hmom i s hs).2) x hx
  have hle : 2 * D^(((k:ℝ)+1)/k) * (μ i).real Ω^δ / (1 - (2:ℝ)^(-δ)) ≤ C := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow measureReal_nonneg (hm i) hd.le) (by positivity)) hd'.le
  change u x ≤ b + C + L * N i ^ (k:ℝ)⁻¹
  rw [add_assoc]
  exact sub_le_iff_le_add'.mp (h.trans (add_le_add_left hle _))

end HessianEstimates.Classical
