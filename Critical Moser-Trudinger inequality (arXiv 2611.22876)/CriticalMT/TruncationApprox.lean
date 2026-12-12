import CriticalMT.TruncationContinuous
import KEBall.BedfordTaylorNonsmoothWeights
import KEBall.BedfordTaylorQuadraticPerturbation
import KEBall.CegrellTruncatedLimit
import PshLines.FirstPass.ContinuousUscMajorants

/-!
# Local comparison on the measure of an upper semicontinuous envelope

The decreasing envelopes of continuous majorants converge to the envelope.
For a locally bounded PSH difference a − b lying below the obstacle,
a ≤ b + vⱼ holds on the contact set of each approximating envelope vⱼ.
Joint weighted convergence passes this inequality to the measure of v.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Topology

namespace CriticalMT

open KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines
open PshLines.FirstPass (ComplexModel uscSupConvolution continuous_uscSupConvolution
  uscSupConvolution_le le_coe_uscSupConvolution uscSupConvolution_antitone
  iInf_coe_uscSupConvolution)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)

variable {n : ℕ} {Ω : Opens (ComplexModel n)}
  {a b v f : ComplexModel n → ℝ} {p q : ℕ → ComplexModel n → ℝ}

/-- Test the excess on a compact set with a cutoff that equals one there. -/
private theorem ae_le_of_max_test
    (ha : IsLocallyBoundedPshOn Ω a) (hb : IsLocallyBoundedPshOn Ω b)
    (hv : IsLocallyBoundedPshOn Ω v)
    (h : ∀ χ : 𝓓(Ω, ℝ), (∫ x, χ x * max (a x) (b x) ∂topMeasure hv) =
      ∫ x, χ x * b x ∂topMeasure hv) :
    ∀ᵐ x ∂topMeasure hv, a x ≤ b x := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let K (j : ℕ) := Subtype.val '' compactCovering Ω j
  have hK (j : ℕ) : IsCompact (K j) := (isCompact_compactCovering Ω j).image continuous_subtype_val
  have hKΩ (j : ℕ) : K j ⊆ Ω := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have hlocal (j : ℕ) : ∀ᵐ x ∂topMeasure hv, x ∈ K j → a x ≤ b x := by
    obtain ⟨χ, hχ, hχK⟩ := exists_testFunction_one_on (hK j) (hKΩ j)
    let d := fun x => χ x * max (a x) (b x) - χ x * b x
    have hd : ∀ x, 0 ≤ d x := fun x =>
      sub_nonneg.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (hχ x).1)
    have hI := integrable_test_mul_topMeasure (locallyBoundedPsh_max ha hb) hv χ
    have hJ := integrable_test_mul_topMeasure hb hv χ
    have hzero : (∫ x, d x ∂topMeasure hv) = 0 := by
      dsimp only [d]
      rw [integral_sub hI hJ, h χ, sub_self]
    have heq := (integral_eq_zero_iff_of_nonneg hd (hI.sub hJ)).mp hzero
    filter_upwards [heq] with x hx hxK
    have he : max (a x) (b x) = b x := by
      simpa only [d, hχK hxK, Pi.one_apply, one_mul, Pi.zero_apply, sub_eq_zero] using hx
    exact (le_max_left _ _).trans_eq he
  have hdom : ∀ᵐ x ∂topMeasure hv, x ∈ Ω := ae_iff.mpr (topMeasure_compl hv)
  filter_upwards [hdom, ae_all_iff.mpr hlocal] with x hx hj
  obtain ⟨j, h⟩ := exists_mem_compactCovering (⟨x, hx⟩ : Ω)
  exact hj j ⟨⟨x, hx⟩, h, rfl⟩

private theorem ae_le_of_decreasing_topMeasures
    (ha : IsLocallyBoundedPshOn Ω a) (hb : IsLocallyBoundedPshOn Ω b)
    (hv : IsLocallyBoundedPshOn Ω v)
    (hp : ∀ j, IsLocallyBoundedPshOn Ω (p j))
    (hq : ∀ j, IsLocallyBoundedPshOn Ω (q j))
    (hpa : ∀ x ∈ Ω, Antitone (fun j => p j x))
    (hqa : ∀ x ∈ Ω, Antitone (fun j => q j x))
    (hpl : ∀ x ∈ Ω, Tendsto (fun j => p j x) atTop (𝓝 (b x)))
    (hql : ∀ x ∈ Ω, Tendsto (fun j => q j x) atTop (𝓝 (v x)))
    (hle : ∀ j, ∀ᵐ x ∂topMeasure (hq j), a x ≤ p j x) :
    ∀ᵐ x ∂topMeasure hv, a x ≤ b x := by
  apply ae_le_of_max_test ha hb hv
  intro χ
  have hp' := tendsto_weightedTopMeasure_of_decreasing hb hv hp hq hpa hqa hpl hql χ
  have hm := tendsto_weightedTopMeasure_of_decreasing (locallyBoundedPsh_max ha hb) hv
    (fun j => locallyBoundedPsh_max ha (hp j)) hq
    (fun x hx i j hij => max_le_max le_rfl (hpa x hx hij)) hqa
    (fun x hx => (tendsto_const_nhds (x := a x)).max (hpl x hx)) hql χ
  refine tendsto_nhds_unique hm (hp'.congr fun j => ?_)
  apply integral_congr_ae
  filter_upwards [hle j] with x hx
  rw [max_eq_right hx]

/-- A difference of locally bounded PSH functions below the obstacle is
below its envelope almost everywhere for the envelope's own measure. -/
def LocalContact (f : ComplexModel n → ℝ) {v : ComplexModel n → ℝ}
    (hv : IsLocallyBoundedPshOn (complexUnitBall n) v) : Prop :=
  ∀ W : Opens (ComplexModel n), W ≤ complexUnitBall n →
    ∀ a b : ComplexModel n → ℝ, IsLocallyBoundedPshOn W a → IsLocallyBoundedPshOn W b →
      (∀ x ∈ W, a x - b x ≤ f x) →
      ∀ᵐ x ∂topMeasure hv, x ∈ W → a x ≤ b x + v x

private theorem localContact_of_approx
    (hv : IsLocallyBoundedPshOn (complexUnitBall n) v)
    (hq : ∀ j, IsLocallyBoundedPshOn (complexUnitBall n) (q j))
    (hqa : ∀ x ∈ complexUnitBall n, Antitone (fun j => q j x))
    (hql : ∀ x ∈ complexUnitBall n, Tendsto (fun j => q j x) atTop (𝓝 (v x)))
    (hle : ∀ j, ∀ᵐ x ∂topMeasure (hq j), f x ≤ q j x) :
    LocalContact f hv := by
  intro W hW a b ha hb hab
  apply (ae_restrict_iff' W.isOpen.measurableSet).mp
  rw [topMeasure_restrict hv hW]
  let hvW := IsLocallyBoundedPshOn.mono hv hW
  let hqW (j) := IsLocallyBoundedPshOn.mono (hq j) hW
  apply ae_le_of_decreasing_topMeasures ha (locallyBoundedPsh_add hb hvW) hvW
    (fun j => locallyBoundedPsh_add hb (hqW j)) hqW
    (fun x hx i j hij => add_le_add le_rfl (hqa x (hW hx) hij))
    (fun x hx => hqa x (hW hx))
    (fun x hx => (hql x (hW hx)).const_add (b x)) (fun x hx => hql x (hW hx))
  intro j
  have hdom : ∀ᵐ x ∂topMeasure (hqW j), x ∈ W := ae_iff.mpr (topMeasure_compl (hqW j))
  have hj : ∀ᵐ x ∂topMeasure (hqW j), f x ≤ q j x := by
    rw [← topMeasure_restrict (hq j) hW]
    exact ae_restrict_of_ae (hle j)
  filter_upwards [hdom, hj] with x hx hx'
  linarith only [hab x hx, hx']

set_option maxHeartbeats 700000 in
/-- The greatest bounded PSH minorant of an upper semicontinuous obstacle
satisfies local comparison against every PSH difference. -/
theorem exists_local_contact_envelope (hn : 0 < n)
    (hf : UpperSemicontinuousOn (fun x => (f x : EReal)) (complexUnitBall n))
    {m : ℝ} (hmin : ∀ x ∈ complexUnitBall n, m ≤ f x)
    (hmax : ∀ x ∈ complexUnitBall n, f x ≤ 0) :
    ∃ v : ComplexModel n → ℝ, ∃ hv : IsLocallyBoundedPshOn (complexUnitBall n) v,
      (∃ M : ℝ, ∀ x ∈ complexUnitBall n, |v x| ≤ M) ∧
      (∀ x ∈ complexUnitBall n, v x ≤ f x) ∧
      (∀ w : ComplexModel n → ℝ, IsLocallyBoundedPshOn (complexUnitBall n) w →
        (∀ x ∈ complexUnitBall n, w x ≤ f x) → ∀ x ∈ complexUnitBall n, w x ≤ v x) ∧
      LocalContact f hv := by
  let B := complexUnitBall n
  let F := fun x => (f x : EReal)
  let g := uscSupConvolution (B : Set (ComplexModel n)) F 0
  have hne : (B : Set (ComplexModel n)).Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  have htop (x) (_ : x ∈ B) : F x ≠ ⊤ := EReal.coe_ne_top _
  have hzero (x) (hx : x ∈ B) : F x ≤ ((0 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (hmax x hx)
  have hgc (j) : Continuous (g j) := continuous_uscSupConvolution hne htop hzero j
  have hg0 (j x) (_ : x ∈ B) : g j x ≤ 0 := uscSupConvolution_le hne htop hzero j x
  have hfg (j x) (hx : x ∈ B) : f x ≤ g j x :=
    EReal.coe_le_coe_iff.mp (le_coe_uscSupConvolution hne htop hzero j hx)
  have hga (x) : Antitone (fun j => g j x) := uscSupConvolution_antitone hne htop hzero x
  choose q hq hqg hgreat using fun j => exists_envelope (hgc j) (hg0 j)
  have hqa (x) (hx : x ∈ B) : Antitone (fun j => q j x) := by
    intro i j hij
    exact hgreat i _ (hq j) (fun y hy => (hqg j y hy).trans (hga y hij)) x hx
  have hmq (j x) (hx : x ∈ B) : m ≤ q j x :=
    hgreat j _ (locallyBoundedPsh_const m) (fun y hy => (hmin y hy).trans (hfg j y hy)) x hx
  let v := fun x => ⨅ j, q j x
  have hlim (x) (hx : x ∈ B) : Tendsto (fun j => q j x) atTop (𝓝 (v x)) :=
    tendsto_atTop_ciInf (hqa x hx) ⟨m, by rintro _ ⟨j, rfl⟩; exact hmq j x hx⟩
  have hanti (x) (hx : x ∈ B) : Antitone (fun j => (q j x : EReal)) :=
    fun _ _ hij => EReal.coe_le_coe_iff.mpr (hqa x hx hij)
  have heq (x) (hx : x ∈ B) : (⨅ j, (q j x : EReal)) = (v x : EReal) :=
    tendsto_nhds_unique (tendsto_atTop_iInf (hanti x hx)) (EReal.tendsto_coe.mpr (hlim x hx))
  have hvf (x) (hx : x ∈ B) : v x ≤ f x := by
    apply EReal.coe_le_coe_iff.mp
    rw [← heq x hx]
    exact (iInf_mono (fun j => EReal.coe_le_coe_iff.mpr (hqg j x hx))).trans_eq
      (iInf_coe_uscSupConvolution hne hf htop hzero hx)
  have hvb (x) (hx : x ∈ B) : |v x| ≤ -m := by
    rw [abs_of_nonpos ((hvf x hx).trans (hmax x hx))]
    exact neg_le_neg (ge_of_tendsto' (hlim x hx) (fun j => hmq j x hx))
  have hv : IsLocallyBoundedPshOn B v := by
    have hpsh := DiscPshOn.plurisubharmonicOn_iInf_of_antitone B.isOpen
      (fun j => (hq j).1.discPshOn) hanti
    refine ⟨fun x hx => (hpsh x hx).congr ?_, fun x hx => ⟨B, hx, le_rfl, -m, hvb⟩⟩
    filter_upwards [B.isOpen.mem_nhds hx] with y hy
    exact heq y hy
  refine ⟨v, hv, ⟨-m, hvb⟩, hvf, ?_, localContact_of_approx hv hq hqa hlim ?_⟩
  · intro w hw hwf x hx
    exact ge_of_tendsto' (hlim x hx) fun j =>
      hgreat j w hw (fun y hy => (hwf y hy).trans (hfg j y hy)) x hx
  · intro j
    have hoff := (continuous_envelope_contact hn (hgc j) (hg0 j)
      (hq j) (hqg j) (hgreat j)).2
    have hdom : ∀ᵐ x ∂topMeasure (hq j), x ∈ B := ae_iff.mpr (topMeasure_compl (hq j))
    have hae : ∀ᵐ x ∂topMeasure (hq j), ¬(x ∈ B ∧ q j x < g j x) := by
      rw [ae_iff]
      simpa only [not_not] using hoff
    filter_upwards [hdom, hae] with x hx hx'
    exact (hfg j x hx).trans (le_of_not_gt fun h => hx' ⟨hx, h⟩)

end CriticalMT
