import CriticalMT.WeakRatio

/-!
# Uniqueness for solutions of controlled depth

Order the partition functions first. A one-sided error d in the
potentials costs a factor exp(d/n) under comparison. The strict
exponential tangent inequality then rules out a positive error, even
at the endpoint of the depth bound.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT.Weak

variable {n : ℕ} {Λ : ℝ} {u v : ComplexModel n → EReal}

private theorem tangent {a b N : ℝ} (hn : 0 < N) (hb : -N ≤ b)
    (hd : 0 < a - b) (hr : Real.exp ((a-b)/N) * a ≤ b) : False := by
  let r := (a-b)/N
  have h : 0 < r := div_pos hd hn
  have hi := mul_le_mul_of_nonneg_left hr (Real.exp_pos (-r)).le
  rw [← mul_assoc,← Real.exp_add,show -r+(a-b)/N = 0 by unfold r; ring,
    Real.exp_zero,one_mul] at hi
  have hl : 1 - Real.exp (-r) < r := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr h.ne')]
  have hp : 0 ≤ 1 - Real.exp (-r) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have he : r*N = a-b := div_mul_cancel₀ _ hn.ne'
  exact (lt_irrefl (a-b)) (calc
    a-b ≤ (1 - Real.exp (-r)) * (-b) := by linarith
    _ ≤ (1 - Real.exp (-r)) * N := mul_le_mul_of_nonneg_left (by linarith) hp
    _ < r*N := mul_lt_mul_of_pos_right hl hn
    _ = a-b := he)

theorem ordered_le (hn : 0 < n) (hu : Solution Λ u) (hv : Solution Λ v)
    (hdepth : ∀ x ∈ complexUnitBall n, -(n:ℝ) ≤ (v x).toReal)
    (hz : Z u ≤ Z v) :
    ∀ x ∈ complexUnitBall n, (u x).toReal ≤ (v x).toReal := by
  intro x hx
  by_contra! hp
  let B : Set (ComplexModel n) := complexUnitBall n
  let F (z : ComplexModel n) := extension u z - extension v z
  have hc : Continuous F := (hu.continuous hn).sub (hv.continuous hn)
  have he (z) (hz : z ∈ B) : F z = (u z).toReal - (v z).toReal := by
    unfold B at hz
    simp only [F,extension,indicator_of_mem hz]
  obtain ⟨y,_,hy⟩ := (isCompact_closure_complexUnitBall n).exists_isMaxOn
    ⟨x,subset_closure hx⟩ hc.continuousOn
  have hd : 0 < F y := (sub_pos.mpr hp).trans_le ((he x hx).symm.trans_le (hy (subset_closure hx)))
  have hy' : y ∈ B := by
    by_contra h
    unfold B at h
    simp only [F,extension,indicator_of_notMem h,sub_zero,lt_self_iff_false] at hd
  have hmax (z) (hz : z ∈ B) : (u z).toReal - (v z).toReal ≤ F y :=
    (he z hz).symm.trans_le (hy (subset_closure hz))
  have hr := ratio_ordered hn hu hv hz hmax y hy'
  rw [he y hy'] at hd hr
  exact tangent (by positivity) (hdepth y hy') hd hr


/-- Two finite-energy solutions of the same normalized equation coincide
if each is bounded below by minus the complex dimension. -/
theorem uniqueness_of_depth (hn : 0 < n) (hu : Solution Λ u) (hv : Solution Λ v)
    (hdu : ∀ x ∈ complexUnitBall n, -(n:ℝ) ≤ (u x).toReal)
    (hdv : ∀ x ∈ complexUnitBall n, -(n:ℝ) ≤ (v x).toReal) :
    EqOn u v (complexUnitBall n) := by
  have hz : Z u = Z v := by
    rcases le_total (Z u) (Z v) with h|h
    · exact le_antisymm h (Z_antitone hn hu hv (ordered_le hn hu hv hdv h))
    exact le_antisymm (Z_antitone hn hv hu (ordered_le hn hv hu hdu h)) h
  intro x hx
  have he := le_antisymm (ordered_le hn hu hv hdv hz.le x hx)
    (ordered_le hn hv hu hdu hz.ge x hx)
  have hu' := (real_valued hn hu.mem (hu.coeff_pos hn) hu.equation).1 x hx
  have hv' := (real_valued hn hv.mem (hv.coeff_pos hn) hv.equation).1 x hx
  exact hu'.symm.trans ((congrArg (fun z : ℝ => (z : EReal)) he).trans hv')

/-- In the controlled-depth range the unique solution is the explicit
radial one. The parameter test is its depth at the origin. -/
theorem classification_of_depth (hn : 0 < n) (h : Solution Λ u)
    (hd : ∀ x ∈ complexUnitBall n, -(n:ℝ) ≤ (u x).toReal)
    (hlt : Λ < MeanField.criticalMass n)
    (hb : ((n:ℝ)+1) * Real.log (1 + MeanField.parameter n Λ) ≤ n) :
    EqOn u (realModelPotential (radialPotential n (MeanField.parameter n Λ)))
      (complexUnitBall n) := by
  apply uniqueness_of_depth hn h (explicit_solution hn h.positive hlt) hd
  let b := MeanField.parameter n Λ
  have hΛ := h.positive
  have hp : 0 < b := by
    have hr : Λ ^ (1/(n:ℝ)) < 2 * Real.pi * ((n:ℝ)+1) := by
      apply lt_of_not_ge
      intro hh
      have he : (Λ ^ (1/(n:ℝ)))^n = Λ := by
        rw [one_div,Real.rpow_inv_natCast_pow hΛ.le hn.ne']
      exact hlt.not_ge ((pow_le_pow_left₀ (by positivity) hh n).trans_eq he)
    exact div_pos (by positivity) (sub_pos.mpr hr)
  intro x hx
  simp only [realModelPotential,EReal.toReal_coe,radialPotential]
  let z := (complexCoordinates n).symm x
  have hlog : 0 ≤ Real.log (1 + b * ‖z‖ ^ 2) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  change -(n:ℝ) ≤ ((n:ℝ)+1) * Real.log ((1 + b * ‖z‖ ^ 2) / (1+b))
  rw [Real.log_div (by positivity) (by positivity),mul_sub]
  exact le_trans (neg_le_neg hb) (by
    change -(((n:ℝ)+1) * Real.log (1+b)) ≤ _
    linarith [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) hlog])

end CriticalMT.Weak
