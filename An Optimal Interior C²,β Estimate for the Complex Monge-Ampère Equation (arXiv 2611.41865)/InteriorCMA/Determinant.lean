import InteriorCMA.Contact
import InteriorCMA.Matrix

/-!
# From mixed trace inequalities to the determinant and the eigenvalue bound

Section 2 uses (2.6) even before the averaged Hessian is known to be
invertible. We first use the determinant-one inverse test in the definite
case and then decrease H + εI to H.
-/
set_option autoImplicit false
open Filter Matrix
open scoped Topology ComplexOrder MatrixOrder

namespace InteriorCMA

variable {n : ℕ} {H : Herm n} {g : ℝ}

theorem mixed_trace_definite (hn : 0 < n) (hH : H.PosDef) (hg : 0 ≤ g)
    (hmix : ∀ M : Herm n, M.PosDef → M.det = 1 →
      (n:ℝ) * g ≤ (M * H).trace.re) :
    g^n ≤ H.det.re := by
  let a := H.det.re ^ (n:ℝ)⁻¹
  have hd : 0 < H.det.re := (RCLike.pos_iff.mp hH.det_pos).1
  have ha : 0 < a := by dsimp [a]; positivity
  have he : a^n = H.det.re := Real.rpow_inv_natCast_pow hd.le hn.ne'
  have hdet : H.det = (H.det.re : ℂ) := by
    rw [hH.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  let M : Herm n := (a:ℂ) • H⁻¹
  have hM : M.PosDef := hH.inv.smul (show (0:ℂ) < a by exact_mod_cast ha)
  have hprod : M * H = (a:ℂ) • (1 : Herm n) := by
    unfold M
    rw [Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu]
  have hMdet : M.det = 1 := by
    apply mul_right_cancel₀ hu.ne_zero
    rw [← Matrix.det_mul, hprod, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
      mul_one, ← Complex.ofReal_pow, he, one_mul]
    exact hdet.symm
  have h := hmix M hM hMdet
  rw [hprod, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.natCast_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_comm a] at h
  rw [← he]
  exact pow_le_pow_left₀ hg (le_of_mul_le_mul_left h
    (by exact_mod_cast hn : 0 < (n:ℝ))) n

/-- The lower-bound direction of (2.6), including singular Hessians. -/
theorem mixed_trace_det (hn : 0 < n) (hH : H.PosSemidef) (hg : 0 ≤ g)
    (hmix : ∀ M : Herm n, M.PosDef → M.det = 1 →
      (n:ℝ) * g ≤ (M * H).trace.re) :
    g^n ≤ H.det.re := by
  have hc : Continuous (fun ε : ℝ => (H + ε • (1 : Herm n)).det.re) :=
    Complex.continuous_re.comp
      (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have ht : Tendsto (fun ε : ℝ => (H + ε • (1 : Herm n)).det.re)
      (𝓝[>] 0) (𝓝 H.det.re) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  apply mixed_trace_definite hn (Matrix.PosDef.posSemidef_add hH (Matrix.PosDef.one.smul he)) hg
  intro M hM hdet
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
    Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]
  exact (hmix M hM hdet).trans (le_add_of_nonneg_right
    (mul_nonneg he.le (RCLike.nonneg_iff.mp hM.posSemidef.trace_nonneg).1))

/-- An upper trace bound and a determinant floor control every eigenvalue. -/
theorem trace_floor {m R : ℝ} (hH : H.PosSemidef)
    (hm : m ≤ H.det.re) (hR : 0 < R) (htr : H.trace.re ≤ R) :
    (H - (m / R^(n-1)) • (1 : Herm n)).PosSemidef := by
  let b := hH.isHermitian.eigenvalues
  have hb (i) : 0 ≤ b i := hH.eigenvalues_nonneg i
  have hprod : m ≤ ∏ i, b i := by
    rw [hH.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod] at hm
    exact hm
  have hsum : (∑ i, b i) ≤ R := by
    rw [hH.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum] at htr
    exact htr
  have hu (i) : b i ≤ R :=
    (Finset.single_le_sum (f := b) (fun j _ => hb j) (Finset.mem_univ i)).trans hsum
  apply lower_matrix hH
  intro i
  have htail : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, b j) ≤ R^(n-1) := by
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)).erase i)
      (f := b) (g := fun _ => R) (fun j _ => hb j) (fun j _ => hu j)
    simpa only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin] using h
  rw [div_le_iff₀ (by positivity)]
  rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)] at hprod
  exact hprod.trans (mul_le_mul_of_nonneg_left htail (hb i))

/-- The power (n−1)δ in (2.2), with a trace-based constant. -/
theorem scaled_floor (hn : 0 < n) {m K s δ : ℝ} (hK : 0 < K) (hs : 0 < s)
    (hH : H.PosSemidef) (hm : m ≤ H.det.re)
    (htr : H.trace.re ≤ (n:ℝ) * K * s^(-δ)) :
    (H - ((m / ((n:ℝ)*K)^(n-1)) * s^(((n:ℝ)-1)*δ)) • (1 : Herm n)).PosSemidef := by
  have he : (n:ℝ)-1 = ((n-1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn, Nat.cast_one]
  have heq : m / ((n:ℝ)*K*s^(-δ))^(n-1) =
      (m/((n:ℝ)*K)^(n-1))*s^(((n:ℝ)-1)*δ) := by
    rw [mul_pow, Real.rpow_neg hs.le, inv_pow, he, mul_comm ((↑(n-1:ℕ)):ℝ),
      Real.rpow_mul_natCast hs.le, div_mul_eq_div_div, div_inv_eq_mul]
  rw [← heq]
  exact trace_floor hH hm (by positivity) htr

/-- A one-sided root error suffices to control the determinant error. -/
theorem root_deficit {a b M e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : a ≤ M)
    (he : 0 ≤ e) (herr : a-e ≤ b) :
    a^n - e * n * M^(n-1) ≤ b^n := by
  have hM0 := ha.trans hM
  rcases le_total a b with hab | hba
  · exact (sub_le_self _ (by positivity)).trans (pow_le_pow_left₀ ha hab _)
  have h := abs_pow_sub_pow_le a b n
  rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg ha, abs_of_nonneg hb,
    max_eq_left hba] at h
  have h' : (a-b)*(n:ℝ)*a^(n-1) ≤ e*n*M^(n-1) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (pow_le_pow_left₀ ha hM _) (by positivity) (by positivity)
  linarith [le_abs_self (a^n-b^n)]

end InteriorCMA
