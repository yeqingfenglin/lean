import KEBall.CegrellBoundedEnergy

/-!
# A cross energy estimate on the disc

The compact cutoff argument and decreasing shifts follow KE-ball's
CegrellBoundedEnergy and CegrellTruncatedLimit (Apache 2.0).
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Topology
open KEBall KEBall.Cegrell KEBall.BedfordTaylor
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)

namespace CriticalMT

variable {n k : ℕ} {Ω : Opens (ComplexModel n)}

private theorem diag_congr {S T : CoordinateDistributions Ω k k}
    (hS : IsPositiveMatrixDistribution S) (hT : IsPositiveMatrixDistribution T)
    (he : S = T) (I : CoordinateTuple n k) :
    diagonalMeasure hS I = diagonalMeasure hT I := by
  subst T
  rfl

private theorem cutoff_eq {u v : ComplexModel n → ℝ}
    (hu : IsLocallyBoundedPshOn Ω u)
    (hv : IsLocallyBoundedPshOn Ω v) (hneg : ∀ x ∈ Ω, v x ≤ 0)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x, 0 ≤ χ x) :
    (∫⁻ x, ENNReal.ofReal (χ x * -v x) ∂topMeasure hu) =
      ENNReal.ofReal (-(∫ x, χ x * v x ∂topMeasure hu)) := by
  have hInt := (integrable_test_mul_topMeasure hv hu χ).neg
  have ha : ∀ᵐ x ∂topMeasure hu, x ∈ Ω := by
    rw [ae_iff]
    exact topMeasure_compl hu
  have hnonneg : 0 ≤ᵐ[topMeasure hu] fun x => -(χ x * v x) := by
    filter_upwards [ha] with x hx
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hχ x) (hneg x hx))
  have he := (ofReal_integral_eq_lintegral_ofReal hInt hnonneg).symm
  simp only [Pi.neg_apply, mul_neg, integral_neg] at he ⊢
  exact he

private theorem swap_disc {U : Opens (ComplexModel 1)} {u v : ComplexModel 1 → ℝ}
    (hu : IsLocallyBoundedPshOn U u) (hv : IsLocallyBoundedPshOn U v)
    {K : Set (ComplexModel 1)} (hK : IsCompact K) (hKU : K ⊆ U)
    (he : EqOn u v (U \ K)) (χ : 𝓓(U, ℝ))
    (hχ : ∀ x ∈ K, (χ : ComplexModel 1 → ℝ) =ᶠ[𝓝 x] 1) :
    (∫ x, χ x * u x ∂topMeasure hv) = ∫ x, χ x * v x ∂topMeasure hu := by
  rw [integral_topMeasure_map, integral_topMeasure_map]
  let w : Fin 0 → ComplexModel 1 → ℝ := fun _ => u
  have hw : ∀ i, IsLocallyBoundedPshOn U (w i) := fun _ => hu
  have hswap := integral_diagonalMeasure_mixedProduct_swap_bounded hu hv hw hK hKU he χ hχ id
  have ht (a : ComplexModel 1 → ℝ) :
      Fin.cons (α := fun _ : Fin (0+1) => ComplexModel 1 → ℝ) a w = (fun _ => a) := by
    funext i
    have hi : i = 0 := by omega
    rw [hi, Fin.cons_zero]
  rw [diag_congr _ (mixedProduct_positive (fun _ => hv)) (mixedProduct_congr_tuple (ht v) _ _) id,
    diag_congr _ (mixedProduct_positive (fun _ => hu)) (mixedProduct_congr_tuple (ht u) _ _) id] at hswap
  rw [hswap]

private theorem disc_cutoff_bound {u v : ComplexModel 1 → ℝ}
    (hu : IsE0 (complexUnitBall 1) u) (hv : IsE0 (complexUnitBall 1) v)
    (hle : ∀ x ∈ complexUnitBall 1, u x ≤ v x)
    {K : Set (ComplexModel 1)} (hK : IsCompact K) (hKU : K ⊆ complexUnitBall 1)
    (he : EqOn u v ((complexUnitBall 1 : Set (ComplexModel 1)) \ K))
    (χ : 𝓓(complexUnitBall 1, ℝ)) (hχ : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    (∫ x, u x ∂topMeasure hu.locallyBoundedPsh) ≤
      ∫ x, χ x * u x ∂topMeasure hv.locallyBoundedPsh := by
  let U := complexUnitBall 1
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure
    (hK.union χ.hasCompactSupport) U.isOpen (union_subset hKU χ.tsupport_subset)
  obtain ⟨ψ, hψ, hψone⟩ := exists_testFunction_one_on hWc hWU
  have hψK (x : ComplexModel 1) (hx : x ∈ K) : (ψ : ComplexModel 1 → ℝ) =ᶠ[𝓝 x] 1 := by
    filter_upwards [hWo.mem_nhds (hKW (Or.inl hx))] with y hy
    exact hψone (subset_closure hy)
  have hχψ (x : ComplexModel 1) : χ x ≤ ψ x := by
    by_cases hx : x ∈ tsupport χ
    · rw [hψone (subset_closure (hKW (Or.inr hx)))]
      exact (hχ x).2
    rw [image_eq_zero_of_notMem_tsupport hx]
    exact (hψ x).1
  have hm {w : ComplexModel 1 → ℝ} (hw : IsE0 U w) :
      ∀ᵐ x ∂topMeasure hw.locallyBoundedPsh, x ∈ U := by
    rw [ae_iff]; exact topMeasure_compl hw.locallyBoundedPsh
  calc
    _ ≤ (∫ x, ψ x * v x ∂topMeasure hu.locallyBoundedPsh) := by
      apply integral_mono_ae (hu.integrable_against_topMeasure hu)
        (integrable_test_mul_topMeasure hv.locallyBoundedPsh hu.locallyBoundedPsh ψ)
      filter_upwards [hm hu] with x hx
      exact (hle x hx).trans
        (le_mul_of_le_one_left (hv.nonpositive_unitBall (by decide) x hx) (hψ x).2)
    _ = ∫ x, ψ x * u x ∂topMeasure hv.locallyBoundedPsh :=
      (swap_disc hu.locallyBoundedPsh hv.locallyBoundedPsh hK hKU he ψ hψK).symm
    _ ≤ _ := by
      apply integral_mono_ae (integrable_test_mul_topMeasure hu.locallyBoundedPsh hv.locallyBoundedPsh ψ)
        (integrable_test_mul_topMeasure hu.locallyBoundedPsh hv.locallyBoundedPsh χ)
      filter_upwards [hm hv] with x hx
      exact mul_le_mul_of_nonpos_right (hχψ x) (hu.nonpositive_unitBall (by decide) x hx)

/-- Cross energy against an upper potential is bounded by the lower energy. -/
theorem disc_cross {u v : ComplexModel 1 → ℝ}
    (hu : IsE0 (complexUnitBall 1) u) (hv : IsE0 (complexUnitBall 1) v)
    (hle : ∀ x ∈ complexUnitBall 1, u x ≤ v x) :
    crossEnergy hv u ≤ boundedEnergy hu := by
  have hn : 0 < (1 : ℕ) := by decide
  let B := complexUnitBall 1
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεAnti : Antitone ε := fun i j hij => one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hεLim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1
  let q (j : ℕ) (x : ComplexModel 1) := max (u x) (v x + -ε j)
  have hq (j : ℕ) : IsE0 B (q j) ∧
      ∃ K : Set (ComplexModel 1), IsCompact K ∧ K ⊆ B ∧ EqOn u (q j) (B \ K) :=
    hu.max_shift (isCompact_closure_complexUnitBall 1) hv.locallyBoundedPsh
      (hu.nonpositive_unitBall hn) (hv.nonpositive_unitBall hn) (hε j)
  let hqE (j : ℕ) := (hq j).1
  let p (j : ℕ) (x : ComplexModel 1) := q j x + ε j
  let hp (j : ℕ) := locallyBoundedPsh_add_const (hqE j).locallyBoundedPsh (ε j)
  have hEq (j : ℕ) (x : ComplexModel 1) : p j x = max (u x + ε j) (v x) := by
    change max (u x) (v x + -ε j) + ε j = _
    rw [← max_add_add_right]
    simp only [neg_add_cancel_right]
  have hAnti (x : ComplexModel 1) (_ : x ∈ B) : Antitone (fun j => p j x) := by
    intro i j hij
    change p j x ≤ p i x
    rw [hEq, hEq]
    exact max_le_max_right _ (add_le_add le_rfl (hεAnti hij))
  have hLim (x : ComplexModel 1) (hx : x ∈ B) :
      Tendsto (fun j => p j x) atTop (𝓝 (v x)) := by
    simp_rw [hEq]
    simpa only [add_zero, max_eq_right (hle x hx)] using
      ((tendsto_const_nhds (x := u x)).add hεLim).max (tendsto_const_nhds (x := v x))
  apply lintegral_energy_le_of_cutoff_bound (topMeasure_compl hv.locallyBoundedPsh)
  intro χ hχ
  have hχnonneg (x : ComplexModel 1) : 0 ≤ χ x := (hχ x).1
  have hlim := tendsto_weightedTopMeasure_of_decreasing hu.locallyBoundedPsh
    hv.locallyBoundedPsh (fun _ => hu.locallyBoundedPsh) hp
    (fun _ _ _ _ _ => le_rfl) hAnti (fun _ _ => tendsto_const_nhds) hLim χ
  change _ ≤ crossEnergy hu u
  rw [cutoff_eq hv.locallyBoundedPsh hu.locallyBoundedPsh (hu.nonpositive_unitBall hn) χ hχnonneg,
    crossEnergy_eq_ofReal hu hu (hu.nonpositive_unitBall hn)]
  apply ENNReal.ofReal_le_ofReal
  apply neg_le_neg
  apply ge_of_tendsto' hlim
  intro j
  obtain ⟨K, hK, hKB, he⟩ := (hq j).2
  rw [show topMeasure (hp j) = topMeasure (hqE j).locallyBoundedPsh from
    topMeasure_add_const (hqE j).locallyBoundedPsh _]
  exact disc_cutoff_bound hu (hqE j) (fun _ _ => le_max_left _ _) hK hKB he χ hχ

end CriticalMT
