import CriticalMT.Gap
import KEBall.CegrellBoundedEnergy
import KEBall.CegrellShiftedApproximation

/-!
# A one-sided first variation estimate for bounded energy

The tuple permutation and cutoff argument are adapted from HongyuChern's
KE-ball-symmetry-lean (Apache 2.0), BedfordTaylorEnergyComparison,
CegrellBoundedEnergy, and MoserTrudingerWeakGibbsExtension. The additional
gap inequality gives a bound on the full increment, including all n+1 slots.
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology ENNReal

namespace CriticalMT

open KEBall KEBall.BedfordTaylor KEBall.Cegrell

open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)

variable {n k : ℕ} {Ω : Opens (ComplexModel n)}

private theorem diagonalMeasure_congr {S T : CoordinateDistributions Ω k k}
    (hS : IsPositiveMatrixDistribution S) (hT : IsPositiveMatrixDistribution T)
    (he : S = T) (I : CoordinateTuple n k) :
    diagonalMeasure hS I = diagonalMeasure hT I := by
  subst T
  rfl

private theorem update_pairing
    {w : Fin (k + 1) → ComplexModel n → ℝ} (hw : ∀ i, IsLocallyBoundedPshOn Ω (w i))
    (i : Fin (k + 1)) {p : ComplexModel n → ℝ} (hp : IsLocallyBoundedPshOn Ω p)
    {K : Set (ComplexModel n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (he : EqOn (w i) p (Ω \ K)) (hle : ∀ x ∈ Ω, w i x ≤ p x)
    (huc : ContinuousOn (w i) Ω) (hpc : ContinuousOn p Ω)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x ∈ K, (χ : ComplexModel n → ℝ) =ᶠ[𝓝 x] 1)
    (hχnonneg : ∀ x ∈ Ω, 0 ≤ χ x) (I : CoordinateTuple n (k + 1)) :
    let μ := diagonalMeasure (mixedProduct_positive hw) I
    let ν := diagonalMeasure
      (mixedProduct_positive (locallyBoundedPsh_update (u := w) hw i hp)) I
    (∫ x : Ω, χ x * w i x ∂ν) = (∫ x : Ω, χ x * p x ∂μ) ∧
    (∫ x : Ω, χ x * p x ∂ν) - (∫ x : Ω, χ x * w i x ∂ν) ≤
    (∫ x : Ω, χ x * p x ∂μ) - (∫ x : Ω, χ x * w i x ∂μ) := by
  let σ := Equiv.swap (0 : Fin (k + 1)) i
  let t (j : Fin k) := w (σ j.succ)
  let ht (j : Fin k) := hw (σ j.succ)
  let hwp := locallyBoundedPsh_update (u := w) hw i hp
  have h₁ : Fin.cons (w i) t = w ∘ σ := by
    funext j
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero, Function.comp_apply, σ, Equiv.swap_apply_left]
    | succ j => rfl
  have h₂ : Fin.cons p t = Function.update w i p ∘ σ := by
    funext j
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero, Function.comp_apply, σ, Equiv.swap_apply_left,
        Function.update_self]
    | succ j =>
      have hne : σ j.succ ≠ i := fun h => Fin.succ_ne_zero j
        (σ.injective (h.trans (Equiv.swap_apply_left _ _).symm))
      simp only [Fin.cons_succ, t, Function.comp_apply, Function.update_of_ne hne]
  have h₁prod : mixedProduct (locallyBoundedPsh_cons (hw i) ht) = mixedProduct hw :=
    (mixedProduct_congr_tuple h₁ _ (fun j => hw (σ j))).trans
      (mixedProductSymmetric n (k + 1) Ω w hw σ)
  have h₂prod : mixedProduct (locallyBoundedPsh_cons hp ht) = mixedProduct hwp :=
    (mixedProduct_congr_tuple h₂ _ (fun j => hwp (σ j))).trans
      (mixedProductSymmetric n (k + 1) Ω (Function.update w i p) hwp σ)
  have hs := integral_diagonalMeasure_mixedProduct_swap_bounded (hw i) hp ht hK hKΩ he χ hχ I
  rw [diagonalMeasure_congr _ (mixedProduct_positive hwp) h₂prod I,
    diagonalMeasure_congr _ (mixedProduct_positive hw) h₁prod I] at hs
  have hg := integral_gap_mono (hw i) hp ht hK hKΩ he hle huc hpc χ hχ hχnonneg I
  rw [diagonalMeasure_congr _ (mixedProduct_positive hwp) h₂prod I,
    diagonalMeasure_congr _ (mixedProduct_positive hw) h₁prod I] at hg
  exact ⟨hs, hg⟩

private theorem pairing_bound
    {u v : ComplexModel n → ℝ} (hu : IsLocallyBoundedPshOn Ω u)
    (hv : IsLocallyBoundedPshOn Ω v)
    {K : Set (ComplexModel n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (he : EqOn u v (Ω \ K)) (hle : ∀ x ∈ Ω, u x ≤ v x)
    (huc : ContinuousOn u Ω) (hvc : ContinuousOn v Ω)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x ∈ K, (χ : ComplexModel n → ℝ) =ᶠ[𝓝 x] 1)
    (hχnonneg : ∀ x ∈ Ω, 0 ≤ χ x) (I : CoordinateTuple n k) :
    let μ := diagonalMeasure (mixedProduct_positive
      (u := fun _ : Fin k => u) (fun _ => hu)) I
    let ν := diagonalMeasure (mixedProduct_positive
      (u := fun _ : Fin k => v) (fun _ => hv)) I
    (∫ x : Ω, χ x * v x ∂ν) - (∫ x : Ω, χ x * u x ∂μ) ≤
    ((k : ℝ)+1) * ((∫ x : Ω, χ x * v x ∂μ) - (∫ x : Ω, χ x * u x ∂μ)) := by
  dsimp only
  cases k with
  | zero =>
    rw [diagonalMeasure_congr _ (mixedProduct_positive (u := fun _ : Fin 0 => v) (fun _ => hv))
      (mixedProduct_congr_tuple (funext fun i => Fin.elim0 i) (fun _ => hu) (fun _ => hv)) I]
    simp
  | succ k =>
    classical
    let f (s : Finset (Fin (k + 1))) (i : Fin (k + 1)) := if i ∈ s then v else u
    have hf (s : Finset (Fin (k + 1))) (i : Fin (k + 1)) : IsLocallyBoundedPshOn Ω (f s i) := by
      by_cases hi : i ∈ s <;> simp [f, hi, hu, hv]
    let G (s : Finset (Fin (k + 1))) (a : ComplexModel n → ℝ) :=
      ∫ x : Ω, χ x * a x ∂diagonalMeasure (mixedProduct_positive (hf s)) I
    have hinsert (s : Finset (Fin (k+1))) (i : Fin (k+1)) (hi : i ∉ s) :
        G (insert i s) u = G s v ∧
        G (insert i s) v - G (insert i s) u ≤ G s v - G s u := by
      have hfi : f s i = u := if_neg hi
      have hstep := update_pairing (hf s) i hv hK hKΩ
        (by simpa only [hfi] using he) (by simpa only [hfi] using hle)
        (by simpa only [hfi] using huc) hvc χ hχ hχnonneg I
      have hfun : Function.update (f s) i v = f (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [f]
        · simp [f, hj]
      dsimp only at hstep
      rw [diagonalMeasure_congr _ (mixedProduct_positive (hf (insert i s)))
        (mixedProduct_congr_tuple hfun _ _) I, hfi] at hstep
      exact hstep
    have hmain (s : Finset (Fin (k+1))) :
        G s v - G s u ≤ G ∅ v - G ∅ u ∧
        G s v - G ∅ u ≤ ((s.card : ℝ)+1)*(G ∅ v - G ∅ u) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        obtain ⟨heq, hgap⟩ := hinsert s i hi
        refine ⟨hgap.trans ih.1, ?_⟩
        rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        linarith [ih.1, ih.2]
    have hzero : f ∅ = fun _ => u := by funext i; simp [f]
    have hall : f Finset.univ = fun _ => v := by funext i; simp [f]
    have h := (hmain Finset.univ).2
    dsimp only [G] at h
    rw [Finset.card_univ, Fintype.card_fin,
      diagonalMeasure_congr _ (mixedProduct_positive (fun _ => hu))
        (mixedProduct_congr_tuple hzero _ _) I,
      diagonalMeasure_congr _ (mixedProduct_positive (fun _ => hv))
        (mixedProduct_congr_tuple hall _ _) I] at h
    exact h

variable {u v : ComplexModel n → ℝ}

private theorem integral_increment (hu : IsE0 Ω u) (hv : IsE0 Ω v)
    (hle : ∀ x ∈ Ω, u x ≤ v x) (huc : ContinuousOn u Ω) (hvc : ContinuousOn v Ω)
    {K : Set (ComplexModel n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (he : EqOn u v (Ω \ K)) :
    (∫ x, v x ∂topMeasure hv.locallyBoundedPsh) - (∫ x, u x ∂topMeasure hu.locallyBoundedPsh) ≤
      ((n:ℝ)+1)*((∫ x, v x ∂topMeasure hu.locallyBoundedPsh) -
        ∫ x, u x ∂topMeasure hu.locallyBoundedPsh) := by
  obtain ⟨W, hWo, hKW, hWΩ, hWc⟩ := exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  obtain ⟨χ, hχrange, hχone⟩ := exists_testFunction_one_on hWc hWΩ
  have hχ (x : ComplexModel n) (hx : x ∈ K) : (χ : ComplexModel n → ℝ) =ᶠ[𝓝 x] 1 := by
    filter_upwards [hWo.mem_nhds (hKW hx)] with y hy
    exact hχone (subset_closure hy)
  let μ := topMeasure hu.locallyBoundedPsh
  let ν := topMeasure hv.locallyBoundedPsh
  have hterm : (∫ x, χ x * v x ∂ν) - (∫ x, χ x * u x ∂μ) ≤
      ((n:ℝ)+1)*((∫ x, χ x * v x ∂μ) - ∫ x, χ x * u x ∂μ) := by
    dsimp only [μ, ν]
    rw [integral_topMeasure_map, integral_topMeasure_map, integral_topMeasure_map,
      ← mul_sub, ← mul_sub, mul_left_comm ((n:ℝ)+1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pairing_bound hu.locallyBoundedPsh hv.locallyBoundedPsh hK hKΩ he hle huc hvc
      χ hχ (fun x _ => (hχrange x).1) id
  have hcompl : μ.restrict Kᶜ = ν.restrict Kᶜ :=
    topMeasure_restrict_compl_eq_of_eq_off_compact hu.locallyBoundedPsh hv.locallyBoundedPsh hK he
  have hzero (x : ComplexModel n) (hx : x ∉ Kᶜ) : (1 - χ x) * v x = 0 := by
    rw [show χ x = 1 from (hχ x (by simpa using hx)).eq_of_nhds, sub_self, zero_mul]
  have hcomp : (∫ x, (1 - χ x) * v x ∂μ) = ∫ x, (1 - χ x) * v x ∂ν := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) hzero,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) hzero, hcompl]
  have hcomp' : (∫ x, (1 - χ x) * v x ∂μ) = ∫ x, (1 - χ x) * u x ∂μ := by
    have ha : ∀ᵐ x ∂μ, x ∈ Ω := by rw [ae_iff]; exact topMeasure_compl hu.locallyBoundedPsh
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    by_cases h : x ∈ K
    · rw [show χ x = 1 from (hχ x h).eq_of_nhds, sub_self, zero_mul, zero_mul]
    · rw [he ⟨hx, h⟩]
  have hsplit {p a : ComplexModel n → ℝ} (hp : IsE0 Ω p) (ha : IsE0 Ω a) :
      (∫ x, (1 - χ x) * a x ∂topMeasure hp.locallyBoundedPsh) =
        (∫ x, a x ∂topMeasure hp.locallyBoundedPsh) -
          ∫ x, χ x * a x ∂topMeasure hp.locallyBoundedPsh := by
    simp only [sub_mul, one_mul]
    exact integral_sub (ha.integrable_against_topMeasure hp)
      (integrable_test_mul_topMeasure ha.locallyBoundedPsh hp.locallyBoundedPsh χ)
  rw [hsplit hu hv, hsplit hv hv] at hcomp
  rw [hsplit hu hv, hsplit hu hu] at hcomp'
  dsimp only [μ, ν] at hterm
  linarith only [hcomp, hcomp', hterm, congrArg (fun z : ℝ => ((n:ℝ)+1)*z) hcomp']

private theorem energy_increment_compact (hn : 0 < n)
    (hu : IsE0 (complexUnitBall n) u) (hv : IsE0 (complexUnitBall n) v)
    (hle : ∀ x ∈ complexUnitBall n, u x ≤ v x)
    (huc : ContinuousOn u (complexUnitBall n)) (hvc : ContinuousOn v (complexUnitBall n))
    {K : Set (ComplexModel n)} (hK : IsCompact K) (hKΩ : K ⊆ complexUnitBall n)
    (he : EqOn u v ((complexUnitBall n : Set (ComplexModel n)) \ K)) :
    boundedEnergy hu ≤ boundedEnergy hv + ENNReal.ofReal ((n:ℝ)+1) *
      (∫⁻ x, ENNReal.ofReal (v x - u x) ∂topMeasure hu.locallyBoundedPsh) := by
  let μ := topMeasure hu.locallyBoundedPsh
  let ν := topMeasure hv.locallyBoundedPsh
  have hμ : ∀ᵐ x ∂μ, x ∈ complexUnitBall n := by
    rw [ae_iff]; exact topMeasure_compl hu.locallyBoundedPsh
  have hν : ∀ᵐ x ∂ν, x ∈ complexUnitBall n := by
    rw [ae_iff]; exact topMeasure_compl hv.locallyBoundedPsh
  have hneg : 0 ≤ -(∫ x, v x ∂ν) := neg_nonneg.mpr (integral_nonpos_of_ae (by
    filter_upwards [hν] with x hx
    exact hv.nonpositive_unitBall hn x hx))
  have hgap : 0 ≤ᵐ[μ] fun x => v x - u x := by
    filter_upwards [hμ] with x hx
    exact sub_nonneg.mpr (hle x hx)
  have hint := (hv.integrable_against_topMeasure hu).sub (hu.integrable_against_topMeasure hu)
  have heq := ofReal_integral_eq_lintegral_ofReal hint hgap
  simp only [Pi.sub_apply] at heq
  have hpos := integral_nonneg_of_ae hgap
  change crossEnergy hu u ≤ crossEnergy hv v + _
  rw [crossEnergy_eq_ofReal hu hu (hu.nonpositive_unitBall hn),
    crossEnergy_eq_ofReal hv hv (hv.nonpositive_unitBall hn), ← heq,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)+1),
    ← ENNReal.ofReal_add hneg (mul_nonneg (by positivity) hpos)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_sub (hv.integrable_against_topMeasure hu) (hu.integrable_against_topMeasure hu)]
  linarith only [integral_increment hu hv hle huc hvc hK hKΩ he]

open PshLines

private theorem e0_congr {n : ℕ} {Ω : Opens (ComplexModel n)}
    {u v : ComplexModel n → ℝ} (hu : IsE0 Ω u) (he : EqOn u v Ω) :
    IsE0 Ω v := by
  have hp : PlurisubharmonicOn (fun x => (v x : EReal)) Ω := by
    intro x hx
    apply (hu.psh x hx).congr
    filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
    exact congrArg (fun t : ℝ => (t : EReal)) (he hy)
  have hb : ∃ C : ℝ, ∀ x ∈ Ω, |v x| ≤ C := by
    obtain ⟨C, hC⟩ := hu.bounded
    exact ⟨C, fun x hx => (he hx) ▸ hC x hx⟩
  refine ⟨hp, hb, ?_, ?_⟩
  · intro z hz
    apply (hu.boundary z hz).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact he hx
  · have hv : IsLocallyBoundedPshOn Ω v := by
      refine ⟨hp, ?_⟩
      obtain ⟨C, hC⟩ := hb
      exact fun x hx => ⟨Ω, hx, le_rfl, C, hC⟩
    rw [← topMeasure_congr hu.locallyBoundedPsh hv he]
    exact hu.finiteMass

/-- The first variation bound at the lower of two ordered potentials. -/
theorem energy_increment (hn : 0 < n)
    (hu : IsE0 (complexUnitBall n) u) (hv : IsE0 (complexUnitBall n) v)
    (hle : ∀ x ∈ complexUnitBall n, u x ≤ v x)
    (huc : ContinuousOn u (complexUnitBall n)) (hvc : ContinuousOn v (complexUnitBall n)) :
    boundedEnergy hu ≤ boundedEnergy hv + ENNReal.ofReal ((n:ℝ)+1) *
      (∫⁻ x, ENNReal.ofReal (v x - u x) ∂topMeasure hu.locallyBoundedPsh) := by
  let B := complexUnitBall n
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεAnti : Antitone ε := fun i j hij => one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hεLim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1
  let q (j : ℕ) (x : ComplexModel n) := max (u x) (v x + -ε j)
  have hq (j : ℕ) : IsE0 B (q j) ∧
      ∃ K : Set (ComplexModel n), IsCompact K ∧ K ⊆ B ∧ EqOn u (q j) (B \ K) :=
    hu.max_shift (isCompact_closure_complexUnitBall n) hv.locallyBoundedPsh
      (hu.nonpositive_unitBall hn) (hv.nonpositive_unitBall hn) (hε j)
  let hqE (j : ℕ) := (hq j).1
  have heq : EqOn v (fun x => max (u x) (v x)) B :=
    fun x hx => (max_eq_right (hle x hx)).symm
  have hw := e0_congr hv heq
  have hE : boundedEnergy hw = boundedEnergy hv :=
    le_antisymm (boundedEnergy_le_of_le hn hv hw (fun x hx => (heq hx).le))
      (boundedEnergy_le_of_le hn hw hv (fun x hx => (heq hx).ge))
  have hlim := tendsto_energy_max_sub_const hn hu hv hεLim hε hεAnti hw hqE
  rw [hE] at hlim
  apply ge_of_tendsto' (hlim.add_const _)
  intro j
  obtain ⟨K, hK, hKB, he⟩ := (hq j).2
  have hqc : ContinuousOn (q j) B := huc.sup (hvc.add continuousOn_const)
  refine (energy_increment_compact hn hu (hqE j) (fun x _ => le_max_left _ _)
    huc hqc hK hKB he).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ bot_le
  have ha : ∀ᵐ x ∂topMeasure hu.locallyBoundedPsh, x ∈ B := by
    rw [ae_iff]; exact topMeasure_compl hu.locallyBoundedPsh
  apply lintegral_mono_ae
  filter_upwards [ha] with x hx
  exact ENNReal.ofReal_le_ofReal (sub_le_sub (max_le (hle x hx) (add_le_of_nonpos_right (neg_nonpos.mpr (hε j).le))) le_rfl)

end CriticalMT
