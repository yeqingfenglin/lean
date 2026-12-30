import Applications.ConePoleControl

/-!
# Smooth truncation of a regularized logarithm

Moving the regularizing parameter to ε/4 leaves enough room to
truncate without losing the logarithmic upper bound at the center.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)

namespace ConePole

variable {q x : X} {R A B L ε : ℝ} {u v S : X → ℝ}


def cap (z : ℝ) : ℝ := z * Real.smoothTransition ((-z)/(-Real.log (1/2)))

theorem cap_smooth : ContDiff ℝ ∞ cap :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.neg.div_const _))

private theorem threshold_neg : Real.log (1/2) < 0 := Real.log_neg (by norm_num) (by norm_num)

theorem cap_eq_self {z : ℝ} (hz : z ≤ Real.log (1/2)) : cap z = z := by
  unfold cap
  rw [Real.smoothTransition.one_of_one_le
    ((one_le_div (neg_pos.mpr threshold_neg)).mpr (neg_le_neg hz)),mul_one]

theorem cap_zero {z : ℝ} (hz : 0 ≤ z) : cap z = 0 := by
  unfold cap
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hz) (neg_pos.mpr threshold_neg).le),mul_zero]

theorem cap_nonpos (z : ℝ) : cap z ≤ 0 := by
  rcases le_total 0 z with hz|hz
  · exact (cap_zero hz).le
  exact mul_nonpos_of_nonpos_of_nonneg hz (Real.smoothTransition.nonneg _)

theorem cap_derivatives : ∃ M : ℝ, 0 < M ∧ ∀ z ∈ Icc (Real.log (1/2)) 0,
    -M ≤ deriv cap z ∧ -M ≤ deriv (deriv cap) z := by
  have h₁ := cap_smooth.deriv' (n:=∞)
  have h₂ := h₁.deriv' (n:=∞)
  obtain ⟨a,ha⟩ := (isCompact_Icc (a:=Real.log (1/2)) (b:=0)).bddBelow_image
    h₁.continuous.continuousOn
  obtain ⟨b,hb⟩ := (isCompact_Icc (a:=Real.log (1/2)) (b:=0)).bddBelow_image
    h₂.continuous.continuousOn
  refine ⟨|a| + |b| + 1,by positivity,?_⟩
  intro z hz
  exact ⟨le_trans (by linarith only [neg_le_abs a,abs_nonneg b]) (ha (mem_image_of_mem _ hz)),
    le_trans (by linarith only [neg_le_abs b,abs_nonneg a]) (hb (mem_image_of_mem _ hz))⟩

def raw (ε : ℝ) (S : X → ℝ) (x : X) : ℝ := Real.log (ε/4 + S x)

variable {K}

theorem raw_smooth (h : Control K q R A S) (hε : 0 < ε) :
    ContMDiff Iᵣ IR ∞ (raw ε S) := by
  intro y
  have hp := add_pos_of_pos_of_nonneg (by positivity : 0 < ε/4) (h.nonneg y)
  have hs : ContMDiffAt Iᵣ IR ∞ (fun z => ε/4 + S z) y :=
    contMDiffAt_const.add (h.smooth y)
  have hl : ContMDiffAt IR IR ∞ Real.log (ε/4 + S y) :=
    (Real.contDiffAt_log.mpr hp.ne').contMDiffAt
  exact hl.comp y hs

theorem cap_raw_le (h : Control K q R A S) (hε : 0 < ε)
    (hx : dist q x ≤ R/10) {C : ℝ} (hC : 4*A ≤ C) :
    cap (raw ε S x) ≤ Real.log (ε + C*(dist q x/R)^2) := by
  have hp := add_pos_of_pos_of_nonneg (by positivity : 0 < ε/4) (h.nonneg x)
  have hs : 4*S x ≤ C*(dist q x/R)^2 := by
    linarith only [h.value x hx,mul_le_mul_of_nonneg_right hC (sq_nonneg (dist q x/R))]
  rcases le_total (ε/4 + S x) (1/2) with hlo|hhi
  · have hl := Real.log_le_log hp hlo
    unfold raw
    rw [cap_eq_self hl]
    exact Real.log_le_log hp (by linarith only [h.nonneg x,hε,hs])
  exact (cap_nonpos _).trans (Real.log_nonneg (by linarith only [hhi,hs]))

theorem cap_vanishes (h : Control K q R A S) (hε : 0 < ε) (hx : 1 ≤ S x) :
    cap ∘ raw ε S =ᶠ[𝓝 x] fun _ => 0 := by
  have hp : 0 < raw ε S x := Real.log_pos (by linarith)
  filter_upwards [(raw_smooth h hε).continuous.continuousAt.eventually
    (lt_mem_nhds hp)] with y hy
  exact cap_zero (show 0 < raw ε S y from hy).le

end ConePole

end CheegerColding.ConePotential
