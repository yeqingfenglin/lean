import CriticalMT.Threshold
import KEBall.BedfordTaylorTestMeasure
import LogDomainAll

/-! # Sharpness from a defining function near the boundary

A local defining function need only be plurisubharmonic on the interior
side of a boundary neighbourhood. A cutoff extends it to a smooth function
which is negative in the domain. We then flatten this extension to a
negative constant wherever the cutoff could have affected its Levi form.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff Distributions ENNReal Topology
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines (PlurisubharmonicOn plurisubharmonicAt_const)
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsSmoothPshOn isSmoothPshOn_of_psh)
open CriticalMT

namespace PaperAudit

variable {n : ℕ} {Ω V W : Opens (ComplexModel n)} {R : ℝ} {ρ : ComplexModel n → ℝ}

/-- The strict Hessian condition on the interior side of the collar
implies the weaker local hypothesis used in the construction. -/
theorem collar_psh_of_posDef (hs : ContDiffOn ℝ ∞ ρ V)
    (hH : ∀ z ∈ Ω, z ∈ V → (PshLines.FirstPass.MongeAmpere.complexHessian ρ z).PosDef) :
    PlurisubharmonicOn (fun z => (ρ z : EReal)) (Ω ⊓ V : Opens (ComplexModel n)) := by
  have hρ : IsSmoothPshOn (Ω ⊓ V) ρ :=
    isSmoothPshOn_of_coordinateHessian (hs.mono (fun _ h => h.2))
      (fun z hz => (hH z hz.1 hz.2).posSemidef)
  exact hρ.2.1

private theorem smoothMax_neg_two {t : ℝ} (ht : t < 0) : smoothMax t (-2) < 0 := by
  rcases le_total (-2 + 1 : ℝ) t with h | h
  · rwa [smoothMax_eq_left h]
  have hm : smoothMax t (-2) ≤ smoothMax (-2 + 1) (-2) := monotone_smoothMax_left _ h
  rw [smoothMax_eq_left le_rfl] at hm
  linarith

/-- A smooth negative extension agreeing with the defining function
on an open neighbourhood of the boundary. -/
private theorem extend_defining_function
    (hc : IsCompact (closure (Ω : Set (ComplexModel n))))
    (hV : frontier (Ω : Set (ComplexModel n)) ⊆ V)
    (hs : ContDiffOn ℝ ∞ ρ V) (hn : ∀ z ∈ Ω, z ∈ V → ρ z < 0) :
    ∃ (g : ComplexModel n → ℝ) (U : Set (ComplexModel n)), ContDiff ℝ ∞ g ∧
      (∀ x ∈ Ω, g x < 0) ∧ IsOpen U ∧ frontier (Ω : Set (ComplexModel n)) ⊆ U ∧
      U ⊆ V ∧ EqOn g ρ U := by
  have hf := hc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨U,hU,hfU,hUV,hcU⟩ := exists_open_between_and_isCompact_closure hf V.isOpen hV
  obtain ⟨χ,hχ,hχU⟩ := exists_testFunction_one_on (U := V) hcU hUV
  let g (z : ComplexModel n) := χ z * ρ z + χ z - 1
  have hzero (x : ComplexModel n) (hx : x ∉ V) : g =ᶠ[𝓝 x] (fun _ => -1) := by
    have ht : x ∉ tsupport χ := fun h => hx (χ.tsupport_subset h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with z hz
    simp [g, hz]
  refine ⟨g,U,contDiff_iff_contDiffAt.mpr ?_,?_,hU,hfU,subset_closure.trans hUV,?_⟩
  · intro x
    by_cases hx : x ∈ V
    · exact ((χ.contDiff.contDiffAt.mul (hs.contDiffAt (V.isOpen.mem_nhds hx))).add
        χ.contDiff.contDiffAt).sub contDiffAt_const
    exact contDiffAt_const.congr_of_eventuallyEq (hzero x hx)
  · intro x hx
    by_cases hv : x ∈ V
    · have h := hn x hx hv
      unfold g
      rcases (hχ x).1.eq_or_lt with he | hp
      · rw [← he]
        norm_num
      linarith only [mul_neg_of_pos_of_neg hp h, (hχ x).2]
    rw [(hzero x hv).eq_of_nhds]
    norm_num
  · intro x hx
    have he : χ x = 1 := hχU (subset_closure hx)
    simp [g,he]

/-- Construct a competitor for any prescribed open neighbourhood of the
closed domain. Neither smoothness nor a sign condition is needed for the
given defining function away from the collar. -/
theorem testDomain_of_collar
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hne : (Ω : Set (ComplexModel n)).Nonempty)
    (hW : closure (Ω : Set (ComplexModel n)) ⊆ W)
    (hV : frontier (Ω : Set (ComplexModel n)) ⊆ V)
    (hs : ContDiffOn ℝ ∞ ρ V) (hn : ∀ z ∈ Ω, z ∈ V → ρ z < 0)
    (hz : EqOn ρ 0 (frontier (Ω : Set (ComplexModel n))))
    (hp : PlurisubharmonicOn (fun z => (ρ z : EReal)) (Ω ⊓ V : Opens (ComplexModel n))) :
    ∃ ψ : ComplexModel n → ℝ, TestDomain Ω ψ W := by
  have hc : IsCompact (closure (Ω : Set (ComplexModel n))) :=
    (isCompact_closedBall (0 : ComplexModel n) R).of_isClosed_subset isClosed_closure
      (closure_minimal (hΩ.trans ball_subset_closedBall) isClosed_closedBall)
  obtain ⟨g,U,hg,hgn,hU,hfU,hUV,hgU⟩ := extend_defining_function hc hV hs hn
  let K := closure (Ω : Set (ComplexModel n)) ∩ Uᶜ
  have hK : IsCompact K := hc.inter_right hU.isClosed_compl
  have hKΩ : K ⊆ Ω := by
    intro x hx
    by_contra h
    exact hx.2 (hfU ⟨hx.1,fun hx' => h (interior_subset hx')⟩)
  have hd : ContinuousOn (fun x => 4 / (-g x)) K :=
    continuousOn_const.div hg.continuous.neg.continuousOn
      (fun x hx => (neg_pos.mpr (hgn x (hKΩ hx))).ne')
  obtain ⟨D,hD⟩ := (hK.image_of_continuousOn hd).bddAbove
  let c := max 1 D
  have hcp : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ψ (z : ComplexModel n) := smoothMax (c * g z) (-2)
  have hsm : ContDiff ℝ ∞ ψ :=
    contDiff_smoothMax.comp ((contDiff_const.mul hg).prodMk contDiff_const)
  have hpsh : PlurisubharmonicOn (fun z => (ψ z : EReal)) Ω := by
    intro x hx
    by_cases hu : x ∈ U
    · have hρ : IsSmoothPshOn (Ω ⊓ V) ρ :=
        isSmoothPshOn_of_psh (hs.mono (fun _ h => h.2)) hp
      have hb : IsSmoothPshOn (Ω ⊓ V) (fun _ => -2) :=
        isSmoothPshOn_of_psh contDiffOn_const
          (fun z _ => plurisubharmonicAt_const _ (EReal.coe_ne_top _) z)
      have hmax := isSmoothPshOn_smoothMax (smoothPsh_const_mul hρ hcp) hb
      apply (hmax.2.1 x ⟨hx,hUV hu⟩).congr
      filter_upwards [hU.mem_nhds hu] with z hz
      simp only [ψ,hgU hz]
    have hxK : x ∈ K := ⟨subset_closure hx,hu⟩
    have hle : 4 / -g x ≤ c := (hD ⟨x,hxK,rfl⟩).trans (le_max_right _ _)
    have hlt : c * g x < -3 := by
      linarith only [(div_le_iff₀ (neg_pos.mpr (hgn x hx))).mp hle]
    have he : ∀ᶠ z in 𝓝 x, c * g z < -3 :=
      (isOpen_lt (continuous_const.mul hg.continuous) continuous_const).mem_nhds hlt
    apply (plurisubharmonicAt_const ((-2 : ℝ) : EReal) (EReal.coe_ne_top _) x).congr
    filter_upwards [he] with z hz
    simp only [ψ,smoothMax_eq_right (show c * g z + 1 ≤ -2 by linarith)]
  obtain ⟨a,ha⟩ := hne
  refine ⟨ψ,hW,hsm.contDiffOn,hpsh,?_,a,ha,
    (smoothMax_neg_two (mul_neg_of_pos_of_neg hcp (hgn a ha))).ne⟩
  intro x hx
  have he : g x = 0 := (hgU (hfU hx)).trans (hz hx)
  change smoothMax (c * g x) (-2) = 0
  rw [he,mul_zero,smoothMax_eq_left (by norm_num)]

/-- The full power and coefficient range on a domain with a smooth
plurisubharmonic defining function near its boundary. -/
theorem uniform_iff_of_collar (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hne : (Ω : Set (ComplexModel n)).Nonempty)
    (hW : closure (Ω : Set (ComplexModel n)) ⊆ W)
    (hV : frontier (Ω : Set (ComplexModel n)) ⊆ V)
    (hs : ContDiffOn ℝ ∞ ρ V) (hneg : ∀ z ∈ Ω, z ∈ V → ρ z < 0)
    (hz : EqOn ρ 0 (frontier (Ω : Set (ComplexModel n))))
    (hp : PlurisubharmonicOn (fun z => (ρ z : EReal)) (Ω ⊓ V : Opens (ComplexModel n)))
    {p A : ℝ} (hp' : 0 < p) (ha : 0 < A) :
    UniformBound hΩ W p A ↔
    p < ((n:ℝ)+1)/n ∨ p = ((n:ℝ)+1)/n ∧ A ≤ paperAlpha n := by
  obtain ⟨ψ,hψ⟩ := testDomain_of_collar hΩ hne hW hV hs hneg hz hp
  exact uniform_iff hn hR hΩ hψ hp' ha

/-- Failure of every smaller nonnegative logarithmic coefficient on this domain. -/
theorem domain_log_sharp_of_collar (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hne : (Ω : Set (ComplexModel n)).Nonempty)
    (hW : closure (Ω : Set (ComplexModel n)) ⊆ W)
    (hV : frontier (Ω : Set (ComplexModel n)) ⊆ V)
    (hs : ContDiffOn ℝ ∞ ρ V) (hneg : ∀ z ∈ Ω, z ∈ V → ρ z < 0)
    (hz : EqOn ρ 0 (frontier (Ω : Set (ComplexModel n))))
    (hp : PlurisubharmonicOn (fun z => (ρ z : EReal)) (Ω ⊓ V : Opens (ComplexModel n)))
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < energyCoefficient n) (M : ℝ) :
    ∃ (v : ComplexModel n → ℝ) (hv : TestDomain Ω v W),
      let Z := (∫⁻ z in (Ω : Set (ComplexModel n)), EReal.exp (-(v z : EReal))).toReal
      0 < Z ∧ c * (boundedEnergy (hv.mem hΩ)).toReal + M < Real.log Z := by
  obtain ⟨ψ,hψ⟩ := testDomain_of_collar hΩ hne hW hV hs hneg hz hp
  exact domain_log_sharp hn hΩ hψ hc hc' M

/-- The same bound works even when each test has its own open
neighbourhood of smooth extension. -/
theorem uniform_iff_all_neighbourhoods (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hne : (Ω : Set (ComplexModel n)).Nonempty)
    (hV : frontier (Ω : Set (ComplexModel n)) ⊆ V)
    (hs : ContDiffOn ℝ ∞ ρ V) (hneg : ∀ z ∈ Ω, z ∈ V → ρ z < 0)
    (hz : EqOn ρ 0 (frontier (Ω : Set (ComplexModel n))))
    (hp : PlurisubharmonicOn (fun z => (ρ z : EReal)) (Ω ⊓ V : Opens (ComplexModel n)))
    {p A : ℝ} (hp' : 0 < p) (ha : 0 < A) :
    (∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (W : Opens (ComplexModel n)) (u : ComplexModel n → ℝ)
        (hu : TestDomain Ω u W),
        (∫⁻ z in (Ω : Set (ComplexModel n)),
          ENNReal.ofReal (Real.exp (A * |u z / paperNorm n (boundedEnergy (hu.mem hΩ))| ^ p))) ≤ B) ↔
      p < ((n:ℝ)+1)/n ∨ p = ((n:ℝ)+1)/n ∧ A ≤ paperAlpha n := by
  constructor
  · rintro ⟨B,hB,h⟩
    exact (uniform_iff_of_collar (W := ⊤) hn hR hΩ hne (fun _ _ => trivial)
      hV hs hneg hz hp hp' ha).mp ⟨B,hB,h ⊤⟩
  intro hr
  have hcomp : ∃ K : ℝ, ∀ x : ℝ, A*|x|^p ≤ K + paperAlpha n * |x| ^ (((n:ℝ)+1)/n) := by
    rcases hr with hl | ⟨he,hA⟩
    · exact ⟨_,power_exponent_le hp' hl ha (show 0 < paperAlpha n by unfold paperAlpha; positivity)⟩
    exact ⟨0,fun x => by rw [zero_add,he]; exact mul_le_mul_of_nonneg_right hA (by positivity)⟩
  obtain ⟨K,hK⟩ := hcomp
  let C := volume (ball (0 : ComplexModel n) R) *
    ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n))
  have hC : C < ⊤ := ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top
  refine ⟨ENNReal.ofReal (Real.exp K) * C,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC,?_⟩
  intro W u hu
  refine le_trans ?_ (mul_le_mul_right (critical_domain hn hR hΩ (hu.mem hΩ) hu.nonzero) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hK _))

/-- Sharpness in the normalization of Corollary 7.3, for any smaller
real coefficient and any proposed additive constant. -/
theorem log_domain_smooth_sharp_of_collar (hn : 0 < n) {a : ComplexModel n}
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R)
    (hne : (Ω : Set (ComplexModel n)).Nonempty)
    (hW : closure (Ω : Set (ComplexModel n)) ⊆ W)
    (hV : frontier (Ω : Set (ComplexModel n)) ⊆ V)
    (hs : ContDiffOn ℝ ∞ ρ V) (hneg : ∀ z ∈ Ω, z ∈ V → ρ z < 0)
    (hz : EqOn ρ 0 (frontier (Ω : Set (ComplexModel n))))
    (hp : PlurisubharmonicOn (fun z => (ρ z : EReal)) (Ω ⊓ V : Opens (ComplexModel n)))
    {A : ℝ} (hA : A < logCoefficient n) (C : ℝ) :
    ∃ (u : ComplexModel n → ℝ) (hu : TestDomain Ω u W),
      A * ((2 * Real.pi)^n / ((n : ℝ) + 1) *
        (boundedEnergy (hu.mem (origin_bound a hΩ))).toReal) + C <
        Real.log ((∫ z in (Ω : Set (ComplexModel n)), Real.exp (-u z)) /
          (volume (Ω : Set (ComplexModel n))).toReal) := by
  obtain ⟨ψ,hψ⟩ := testDomain_of_collar (origin_bound a hΩ) hne hW hV hs hneg hz hp
  exact log_domain_smooth_sharp hn hΩ hψ hA C

end PaperAudit

#print axioms PaperAudit.testDomain_of_collar
#print axioms PaperAudit.uniform_iff_of_collar
#print axioms PaperAudit.domain_log_sharp_of_collar
#print axioms PaperAudit.collar_psh_of_posDef
#print axioms PaperAudit.uniform_iff_all_neighbourhoods
#print axioms PaperAudit.log_domain_smooth_sharp_of_collar
