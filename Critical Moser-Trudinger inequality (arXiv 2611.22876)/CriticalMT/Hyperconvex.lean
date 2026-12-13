import CriticalMT.MassMeasure

/-!
# The finite-mass class on a bounded hyperconvex domain

The weak limit lives in the open set. Its full mass equals the limit
of the approximating masses. This gives the strict sublevel estimate
with the actual mass of the limiting measure.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal BoundedContinuousFunction
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger PshLines
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT
variable {n : ℕ} {Ω : Opens (ComplexModel n)} {R M : ℝ}
  {v : ComplexModel n → EReal} {w f : ComplexModel n → ℝ}

namespace FiniteMass

/-- The exhaustion is written on the ambient space, extended by zero. -/
def Hyperconvex (Ω : Opens (ComplexModel n)) : Prop :=
  ∃ ψ : ComplexModel n → ℝ, Test Ω ψ ∧
    (∀ x ∈ Ω, ψ x < 0) ∧ ∀ x ∉ Ω, ψ x = 0

theorem Hyperconvex.cutoff (h : Hyperconvex Ω)
    {K : Set (ComplexModel n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ g : ComplexModel n → ℝ, Test Ω g ∧ (∀ x, -1 ≤ g x ∧ g x ≤ 0) ∧
      (∀ x ∈ K, g x = -1) ∧ ∀ x ∉ Ω, g x = 0 := by
  obtain ⟨ψ,hψ,hneg,hzero⟩ := h
  obtain ⟨ε,hε,hεK⟩ := hK.exists_forall_le' hψ.cont.neg.continuousOn
    (a := 0) (fun x hx => neg_pos.mpr (hneg x (hKΩ hx)))
  refine ⟨_,(hψ.mul (inv_pos.mpr hε)).max (Test.const Ω (-1)),fun x => ⟨le_max_right _ _,?_⟩,?_,?_⟩
  · apply max_le _ (by norm_num)
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    by_cases hx : x ∈ Ω
    · exact (hneg x hx).le
    exact (hzero x hx).le
  · intro x hx
    apply max_eq_right
    rw [inv_mul_le_iff₀ hε]
    linarith [show ε ≤ -ψ x from hεK x hx]
  · intro x hx
    simp [hzero x hx]

/-- Push the weak limit on the compact closure back to the ambient space. -/
def ambient (μ : FiniteMeasure (carrier Ω)) : Measure (ComplexModel n) :=
  (μ : Measure (carrier Ω)).map Subtype.val

theorem no_boundary_loss (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (h : Hyperconvex Ω) (p : MassApproximation Ω v M)
    {μ : FiniteMeasure (carrier Ω)} (hm : Represents Ω v μ) :
    ambient μ (Ω : Set (ComplexModel n)) = mass Ω v := by
  have he : ambient μ univ = mass Ω v := by
    rw [ambient,Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      preimage_univ,total_mass hn hΩ p hm]
  apply le_antisymm ((measure_mono (subset_univ _)).trans_eq he)
  rw [mass_eq hn hΩ p]
  apply iSup_le
  intro j
  let ν := topMeasure (p.mem j).locallyBoundedPsh
  let : IsFiniteMeasure ν := ⟨(p.mem j).finiteMass⟩
  have hone : ν (Ω : Set (ComplexModel n)) = ν univ :=
    (Measure.restrict_apply_univ _).symm.trans (congrArg (fun ρ : Measure (ComplexModel n) => ρ univ)
      (Measure.restrict_eq_self_of_ae_mem (carried (p.mem j))))
  change ν univ ≤ _
  rw [← hone,Ω.isOpen.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hKΩ => iSup_le fun hK => ?_
  obtain ⟨g,hg,hb,hgK,hgΩ⟩ := h.cutoff hK hKΩ
  have hwt : ν K ≤ wt g (p.mem j) := by
    have hlo : (∫ x, K.indicator (fun _ => (1:ℝ)) x ∂ν) ≤ ∫ x, -g x ∂ν := by
      apply integral_mono ((integrable_const _).indicator hK.measurableSet)
        (integ hΩ hg.cont (p.mem j)).neg
      intro x
      by_cases hx : x ∈ K
      · simp [hx,hgK x hx]
      simp [hx,(hb x).2]
    rw [integral_indicator hK.measurableSet,setIntegral_const,smul_eq_mul,mul_one,integral_neg] at hlo
    exact (ENNReal.ofReal_toReal (measure_ne_top ν K)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hlo)
  have hsup : wt g (p.mem j) ≤ total Ω v g :=
    le_iSup_of_le (p.term j) (le_iSup_of_le (p.mem j) (le_iSup_of_le (p.le_term j) le_rfl))
  let : CompactSpace (carrier Ω) := isCompact_iff_compactSpace.mp (compact hΩ)
  let ρ : Measure (carrier Ω) := μ
  let S := (Subtype.val : carrier Ω → _) ⁻¹' (Ω : Set (ComplexModel n))
  have hS : MeasurableSet S := Ω.isOpen.measurableSet.preimage measurable_subtype_coe
  have hbd : (∫ x : carrier Ω, -(g x) ∂ρ) ≤
      ∫ x, S.indicator (fun _ => (1:ℝ)) x ∂ρ := by
    apply integral_mono ((hg.cont.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).neg ((integrable_const _).indicator hS)
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      change -g x ≤ (1:ℝ)
      linarith [(hb x).1]
    rw [indicator_of_notMem hx]
    change -g x ≤ 0
    rw [hgΩ x hx,neg_zero]
  rw [integral_neg,integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one] at hbd
  have hsmall : ν K ≤ total Ω v g := hwt.trans hsup
  have hfinite : total Ω v g ≠ ⊤ := by
    rw [total_eq hn hΩ hg.cont hg.psh (fun x _ => (hb x).2) p]
    apply ne_top_of_le_ne_top (show ENNReal.ofReal (M / (2 * Real.pi)^n) ≠ ⊤ from ENNReal.ofReal_ne_top)
    refine iSup_le fun i => le_trans ?_ (p.mass i)
    rw [← wt_const (p.mem i)]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (integral_mono
      (integ hΩ continuous_const (p.mem i)) (integ hΩ hg.cont (p.mem i)) (fun x => (hb x).1)))
  have hreal : (ν K).toReal ≤ ρ.real S :=
    (ENNReal.toReal_mono hfinite hsmall).trans ((hm _ hg (fun x _ => (hb x).2)).ge.trans hbd)
  rw [ambient,Measure.map_apply measurable_subtype_coe Ω.isOpen.measurableSet]
  exact (ENNReal.toReal_le_toReal (measure_ne_top ν K) (measure_ne_top ρ S)).mp hreal

/-- The approximation definition of the finite-mass class on a bounded
hyperconvex open set. -/
structure IsF (Ω : Opens (ComplexModel n)) (v : ComplexModel n → EReal) : Prop where
  bounded : ∃ R : ℝ, (Ω : Set (ComplexModel n)) ⊆ ball 0 R
  hyperconvex : Hyperconvex Ω
  psh : PlurisubharmonicOn v Ω
  approximation : ∃ M : ℝ, Nonempty (MassApproximation Ω v M)

namespace IsF

theorem existence (hn : 0 < n) (h : IsF Ω v) : ∃ μ, Represents Ω v μ := by
  obtain ⟨_,hΩ⟩ := h.bounded
  obtain ⟨_,⟨p⟩⟩ := h.approximation
  exact exists_represents hn hΩ p

def MA (hn : 0 < n) (h : IsF Ω v) : Measure (ComplexModel n) :=
  ambient (existence hn h).choose

instance finite (hn : 0 < n) (h : IsF Ω v) : IsFiniteMeasure (MA hn h) := by
  unfold MA ambient
  infer_instance

theorem MA_mass (hn : 0 < n) (h : IsF Ω v) : MA hn h univ = mass Ω v := by
  obtain ⟨_,hΩ⟩ := h.bounded
  obtain ⟨_,⟨p⟩⟩ := h.approximation
  rw [MA,ambient,Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ,total_mass hn hΩ p (existence hn h).choose_spec]

theorem MA_domain (hn : 0 < n) (h : IsF Ω v) : MA hn h (Ω : Set (ComplexModel n)) = mass Ω v := by
  obtain ⟨_,hΩ⟩ := h.bounded
  obtain ⟨_,⟨p⟩⟩ := h.approximation
  exact no_boundary_loss hn hΩ h.hyperconvex p (existence hn h).choose_spec

theorem MA_compl (hn : 0 < n) (h : IsF Ω v) :
    MA hn h (Ω : Set (ComplexModel n))ᶜ = 0 := by
  rw [measure_compl Ω.isOpen.measurableSet (measure_ne_top _ _),MA_mass,MA_domain,tsub_self]

/-- Weak convergence against every continuous ambient test, even one that
does not vanish on the boundary. -/
theorem tendsto_MA (hn : 0 < n) (h : IsF Ω v)
    (p : MassApproximation Ω v M) (hf : Continuous f) :
    Tendsto (fun j => ∫ x, f x ∂topMeasure (p.mem j).locallyBoundedPsh) atTop
      (𝓝 (∫ x, f x ∂MA hn h)) := by
  obtain ⟨_,hΩ⟩ := h.bounded
  let : CompactSpace (carrier Ω) := isCompact_iff_compactSpace.mp (compact hΩ)
  let φ : C(carrier Ω,ℝ) := ⟨fun x => f x,hf.comp continuous_subtype_val⟩
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_measures hn hΩ p (existence hn h).choose_spec)
    (BoundedContinuousFunction.mkOfCompact φ)
  rw [MA,ambient,(MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).integral_map]
  exact ht.congr (fun j => integral_onClosure (p.mem j) f)

/-- Consistency on the intersection with the finite-energy class. -/
theorem MA_eq_domainMA (hn : 0 < n) (h : IsF Ω v) (hv : IsE1 Ω v) :
    MA hn h = domainMA hv := by
  obtain ⟨_,hΩ⟩ := h.bounded
  obtain ⟨_,⟨p⟩⟩ := h.approximation
  obtain ⟨r⟩ := hv.2
  have he : domainEnergy Ω v < ⊤ := (domainEnergy_eq_iSup hn hΩ r).trans_lt r.energyBound
  have hb (j : ℕ) : boundedEnergy (p.mem j) ≤ domainEnergy Ω v :=
    le_iSup_of_le (p.term j) (le_iSup_of_le (p.mem j) (le_iSup_of_le (p.le_term j) le_rfl))
  let q : E1Approximation Ω v :=
    ⟨p.term,p.mem,p.antitone,p.pointwise,(iSup_le hb).trans_lt he⟩
  apply ambientMeasure_eq_of_smooth_test (MA_compl hn h)
    (domainMA_compl hv) (fun _ _ _ => measure_lt_top _ _)
    (fun _ => domainMA_finite_on_compact hn hΩ hv)
  intro φ
  exact tendsto_nhds_unique (tendsto_MA hn h p φ.continuous)
    (tendsto_domainMA hn hΩ hv q φ.continuous φ.hasCompactSupport φ.tsupport_subset)

theorem mass_pos (hn : 0 < n) (h : IsF Ω v) (hne : ∃ x ∈ Ω, v x ≠ 0) :
    0 < (MA hn h (Ω : Set (ComplexModel n))).toReal := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  obtain ⟨_,hΩ⟩ := h.bounded
  obtain ⟨_,⟨p⟩⟩ := h.approximation
  obtain ⟨x,hx,hne⟩ := hne
  have hex : ∃ j, p.term j x ≠ 0 := by
    by_contra! he
    have ht := p.pointwise x hx
    simp_rw [he,EReal.coe_zero] at ht
    exact hne (tendsto_nhds_unique ht tendsto_const_nhds)
  obtain ⟨j,hj⟩ := hex
  rw [MA_domain,mass_eq hn hΩ p]
  intro hz
  have hzero : topMeasure (p.mem j).locallyBoundedPsh univ = 0 :=
    nonpos_iff_eq_zero.mp ((le_iSup (fun i => topMeasure (p.mem i).locallyBoundedPsh univ) j).trans_eq hz)
  have hE := energy_pos_of_nonzero hn hΩ (p.mem j) ⟨x,hx,hj⟩
  rw [boundedEnergy,Measure.measure_univ_eq_zero.mp hzero,lintegral_zero_measure] at hE
  exact lt_irrefl _ hE

/-- Total mass in the convention ddᶜ = i∂∂̄. -/
def paperMass (hn : 0 < n) (h : IsF Ω v) :=
  (2 * Real.pi)^n * (MA hn h (Ω : Set (ComplexModel n))).toReal

theorem sublevel (hn : 0 < n) (h : IsF Ω v)
    {a : ComplexModel n} (hR : 0 < R) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R)
    (hne : ∃ x ∈ Ω, v x ≠ 0) {s : ℝ} (hs : 0 < s) :
    volume {x ∈ Ω | v x < ((-s : ℝ) : EReal)} ≤ volume (ball (0 : ComplexModel n) R) *
      ENNReal.ofReal (Real.exp (harmonicConstant n -
        2 * Real.pi * n * s / paperMass hn h ^ (1 / (n:ℝ)))) := by
  obtain ⟨_,⟨p⟩⟩ := h.approximation
  have hm : 0 < paperMass hn h := mul_pos (by positivity) (mass_pos hn h hne)
  refine sublevel_any_center a hn hR hΩ hm ⟨p.term,p.mem,p.antitone,p.pointwise,?_⟩ hs
  intro j
  rw [paperMass,mul_div_cancel_left₀ _ (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _),
    MA_domain,mass_eq hn (origin_bound a hΩ) p]
  exact le_iSup (fun i => topMeasure (p.mem i).locallyBoundedPsh univ) j

end IsF
end FiniteMass
end CriticalMT
