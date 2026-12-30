import KahlerRigidity.ExtremalSplitConvex

/-!
# Localized heat moments and the nonnegative frequency defect

For a complex-valued harmonic map write I and E for its squared norm and
energy integrated against the heat kernel with a spatial cutoff. P is
the radial pairing with the logarithmic heat gradient and J the pairing
of the two gradients with the heat Hessian. The scalar lemma below
tracks the three boundary terms in the unnormalized integrals.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit


private theorem ratio_deriv {f : ℝ → ℝ} {t df : ℝ} (h : HasDerivAt f df t)
    (ht : 0 < t) (d : ℕ) :
    HasDerivAt (fun s => f s / s^d)
      ((df - (d : ℝ) * f t / t) / t^d) t := by
  convert! h.div (hasDerivAt_pow d t) (by positivity) using 1
  have he : (d:ℝ)*t^(d-1) = (d:ℝ) * t^d / t := by
    cases d with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one,pow_succ]
      field_simp
  rw [he]
  field_simp

/-- The part of the frequency derivative supported in the interior. -/
def defect (d t I E P J : ℝ) :=
  J + E/(2*t) + d/t * P + (d/(2*t))^2 * I

private theorem defect_identity {t : ℝ} (ht : 0 < t)
    (d I E P J di de : ℝ) :
    2*E + 2*t*de - d*di - d*(2*t*E - d*I)/t =
      4*t*defect d t I E P J - 4*d*(P + E) + 2*t*(de-2*J) - d*(di-2*E) := by
  unfold defect
  field_simp
  ring

/-- The errors are derivatives of small functions on any fixed slab.
By taking the cutoff farther out one may take the same primitive T
for all three error estimates. -/
def MomentEstimate (d : ℕ) (u v δ C ε a b : ℝ) (I E P J T : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc a b, |I t| ≤ C*t^d ∧ |T t| ≤ ε ∧
    ∃ di de dt : ℝ, HasDerivAt I di t ∧ HasDerivAt E de t ∧ HasDerivAt T dt t ∧
      |di - 2*E t| ≤ dt ∧ |de - 2*J t| ≤ dt ∧ |P t + E t| ≤ dt ∧
      0 ≤ defect d t (I t) (E t) (P t) (J t) ∧
      (t ∈ Icc u v → δ ≤ defect d t (I t) (E t) (P t) (J t))

private theorem error_bound {t d b ε α β γ : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (htb : t ≤ b)
    (hα : |α| ≤ ε) (hβ : |β| ≤ ε) (hγ : |γ| ≤ ε) :
    -(1+5*d+2*b)*ε ≤ -(4*d*γ) + 2*t*β - d*α := by
  have hε := (abs_nonneg _).trans hα
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hγ).2 (show 0 ≤ 4*d by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hβ).1 (show 0 ≤ 2*t by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hα).2 hd
  linarith [mul_le_mul_of_nonneg_right htb hε]

/-- Scale-invariant growth at zero and infinity leaves no room
for a strictly positive frequency defect on a fixed time interval. -/
theorem no_positive_defect {u v δ C : ℝ} (hu : 0 < u) (huv : u < v)
    (hδ : 0 < δ) (hC : 0 ≤ C) (d : ℕ)
    (h : ∀ a b : ℝ, 0 < a → a < u → v < b → ∀ ε : ℝ, 0 < ε →
      ∃ I E P J T, MomentEstimate d u v δ C ε a b I E P J T) : False := by
  have hv := hu.trans huv
  apply no_positive_dissipation hu huv (show 0 < 4*u*δ / v^d by positivity) hC
  intro a b ha hau hvb ε hε
  have hb := hv.trans hvb
  let L := (1+5*(d:ℝ)+2*b) / a^d
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨I,E,P,J,T,hh⟩ := h a b ha hau hvb (ε/L) (by positivity)
  let A := fun t => I t / t^d
  let B := fun t => (2*t*E t - d*I t) / t^d
  refine ⟨A,B,fun t => L*T t,?_⟩
  intro t ht
  have ht₀ := ha.trans_le ht.1
  obtain ⟨hI,hT,di,de,dt,hi,he,hdt,hα,hβ,hγ,hpos,hδ'⟩ := hh t ht
  have hn := (abs_nonneg _).trans hα
  have hL' : (1+5*(d:ℝ)+2*t)/t^d ≤ L := by
    unfold L
    gcongr <;> first | exact ht.2 | exact ht.1
  have hbder : HasDerivAt (fun s => 2*s*E s - d*I s)
      (2*E t+2*t*de-(d:ℝ)*di) t := by
    simpa [mul_comm de] using! (((hasDerivAt_id t).const_mul 2).mul he).sub
      (hi.const_mul (d:ℝ))
  refine ⟨?_,?_,_,_,_,ratio_deriv hi ht₀ d,ratio_deriv hbder ht₀ d,hdt.const_mul L,?_,?_⟩
  · unfold A
    rw [abs_div,abs_of_pos (by positivity : 0 < t^d)]
    exact (div_le_iff₀ (by positivity)).mpr hI
  · rw [abs_mul,abs_of_pos hL,mul_comm]
    exact (le_div_iff₀ hL).mp hT
  · have hEq : (di - d * I t / t) / t^d - B t / t = (di-2*E t)/t^d := by
      unfold B
      field_simp
      ring
    rw [hEq,abs_div,abs_of_pos (by positivity : 0 < t^d)]
    calc
      _ ≤ dt / t^d := div_le_div_of_nonneg_right hα (by positivity)
      _ ≤ (1+5*(d:ℝ)+2*t)/t^d * dt := by
        rw [div_mul_eq_mul_div]
        gcongr
        exact le_mul_of_one_le_left hn (by linarith [Nat.cast_nonneg (α:=ℝ) d])
      _ ≤ _ := mul_le_mul_of_nonneg_right hL' hn
  let D := defect d t (I t) (E t) (P t) (J t)
  have herr := error_bound ht₀ (Nat.cast_nonneg (α:=ℝ) d) ht.2 hα hβ hγ
  have hbound : 4*t*D/t^d ≤
      (2*E t+2*t*de-(d:ℝ)*di-(d:ℝ)*(2*t*E t-d*I t)/t)/t^d + L*dt := by
    rw [defect_identity ht₀]
    have h₁ : (1+5*(d:ℝ)+2*b)/t^d ≤ L := by
      unfold L
      gcongr
      exact ht.1
    have h₂ := (div_le_iff₀ (show 0 < t^d by positivity)).mp h₁
    rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    unfold D
    linarith [mul_le_mul_of_nonneg_right h₂ hn]
  refine ⟨le_trans (by unfold D; positivity) hbound, ?_⟩
  intro ht'
  apply le_trans _ hbound
  have hD : δ ≤ D := hδ' ht'
  gcongr <;> first | exact ht'.1 | exact ht'.2

end KahlerRigidity.ExtremalSplit
