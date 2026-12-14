import KahlerRigidity.CheegerColding.Volume
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Radial measure contraction on the original space

We require a transport plan at a single time from a ball towards a point.
No choice of a common geodesic for different times is required. The second
marginal satisfies the usual density estimate in real dimension twice the
complex dimension. The condition only mentions the original space.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter MeasureTheory Metric
open scoped Topology ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- The ball case of the measure contraction property MCP(0,2n). The
parameter is the fraction of the distance travelled towards the pole. -/
def MeasureContraction (μ : Measure X) (n : ℕ) : Prop :=
  ∀ (x z : X) (R s : ℝ), 0 < R → 0 < s → s < 1 →
    ∃ π : Measure (X × X), π.map Prod.fst = μ.restrict (ball x R) ∧
      ENNReal.ofReal ((1-s)^(2*n)) • π.map Prod.snd ≤ μ ∧
      ∀ᵐ p ∂π, dist p.1 p.2 = s * dist p.1 z ∧ dist p.2 z = (1-s) * dist p.1 z

namespace MeasureContraction
variable [OpensMeasurableSpace X]

/-- A comparison along every possible contracted segment yields an
integral estimate without a measurable choice of segments. -/
theorem integral_le (h : MeasureContraction μ n)
    (x z : X) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (hs' : s < 1)
    {F G : X → ℝ} (hF : IntegrableOn F (ball x R) μ)
    (hG : Integrable G μ) (hpos : ∀ w, 0 ≤ G w)
    (hle : ∀ y ∈ ball x R, ∀ w, dist y w = s * dist y z →
      dist w z = (1-s) * dist y z → F y ≤ G w) :
    (1-s)^(2*n) * (∫ y in ball x R, F y ∂μ) ≤ ∫ w, G w ∂μ := by
  obtain ⟨π,h₁,h₂,hgeo⟩ := h x z R s hR hs hs'
  have hq := pow_pos (sub_pos.mpr hs') (2*n)
  have ha : Integrable F (π.map Prod.fst) := h₁.symm ▸ (show Integrable F _ from hF)
  have hb : Integrable G (π.map Prod.snd) :=
    (integrable_smul_measure (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top).mp (hG.mono_measure h₂)
  have hmem : ∀ᵐ p ∂π, p.1 ∈ ball x R :=
    ae_of_ae_map (p := fun y => y ∈ ball x R) measurable_fst.aemeasurable
      (by rw [h₁]; exact ae_restrict_mem measurableSet_ball)
  have hcomp : (∫ y, F y ∂π.map Prod.fst) ≤ ∫ w, G w ∂π.map Prod.snd := by
    rw [integral_map measurable_fst.aemeasurable ha.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hb.aestronglyMeasurable]
    refine integral_mono_ae (ha.comp_measurable measurable_fst)
      (hb.comp_measurable measurable_snd) ?_
    filter_upwards [hmem,hgeo] with p hp hg
    exact hle _ hp _ hg.1 hg.2
  rw [h₁] at hcomp
  have bound := integral_mono_measure h₂ (ae_of_all μ hpos) hG
  rw [integral_smul_measure, ENNReal.toReal_ofReal hq.le, smul_eq_mul] at bound
  exact (mul_le_mul_of_nonneg_left hcomp hq.le).trans bound

theorem bishopGromov (h : MeasureContraction μ n)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (x : X) : BishopGromov μ n x := by
  intro r hr R hR hrR
  change 0 < r at hr
  change 0 < R at hR
  rcases hrR.eq_or_lt with he | hlt
  · exact he ▸ le_rfl
  let s := 1 - r/R
  have hs : 0 < s := sub_pos.mpr ((div_lt_one hR).mpr hlt)
  have hs' : s < 1 := sub_lt_self 1 (div_pos hr hR)
  have he : 1-s = r/R := sub_sub_cancel ..
  have hi (t : ℝ) (ht : 0 < t) : IntegrableOn (fun _ => (1 : ℝ)) (ball x t) μ :=
    integrableOn_const (hf x t ht)
  have hm := h.integral_le x x hR hs hs' (hi R hR)
    ((hi r hr).integrable_indicator measurableSet_ball)
    (Set.indicator_nonneg fun _ _ => zero_le_one) (by
      intro y hy w _ hw
      have hw' : w ∈ ball x r := by
        rw [mem_ball, hw, he, div_mul_eq_mul_div, div_lt_iff₀ hR]
        exact mul_lt_mul_of_pos_left (mem_ball.mp hy) hr
      rw [Set.indicator_of_mem hw'])
  rw [integral_indicator measurableSet_ball, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, he, div_pow, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity), mul_comm] at hm
  exact (div_le_div_iff₀ (pow_pos hR _) (pow_pos hr _)).mpr hm

theorem approximate_midpoints (h : MeasureContraction μ n)
    (hp : ∀ x r, 0 < r → 0 < μ (ball x r)) (x z : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : X, dist x w ≤ dist x z / 2 + ε ∧ dist w z ≤ dist x z / 2 + ε := by
  obtain ⟨π,h₁,_,hgeo⟩ := h x z (ε/2) (1/2) (half_pos hε) (by norm_num) (by norm_num)
  have hmem : ∀ᵐ p ∂π, p.1 ∈ ball x (ε/2) :=
    ae_of_ae_map (p := fun y => y ∈ ball x (ε/2)) measurable_fst.aemeasurable
      (by rw [h₁]; exact ae_restrict_mem measurableSet_ball)
  have hne : π ≠ 0 := by
    intro he
    have hh := congrArg (fun ν : Measure X => ν Set.univ) h₁
    simp [he] at hh
    exact (hp x _ (half_pos hε)).ne hh
  let _ := NeZero.mk hne
  obtain ⟨⟨y,w⟩,hy,hw,hz⟩ := (hmem.and hgeo).exists
  change dist y x < ε/2 at hy
  change dist y w = 1/2 * dist y z at hw
  change dist w z = (1-1/2) * dist y z at hz
  have ha := dist_triangle y x z
  rw [dist_comm y x] at ha hy
  exact ⟨w,by linarith [dist_triangle x y w],by linarith⟩

end MeasureContraction
end KahlerRigidity.CheegerColding
