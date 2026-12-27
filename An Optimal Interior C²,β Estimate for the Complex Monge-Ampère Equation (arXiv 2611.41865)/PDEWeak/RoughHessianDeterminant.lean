import PDEWeak.RoughHessianLimit
import KEBall.BedfordTaylorDensityLimit
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Identifying the determinant of the limiting matrix

A uniformly convergent sequence has a decreasing subsequence after
addition of vanishing constants. These constants leave the Hessians
unchanged. Bedford–Taylor continuity and the uniform determinant bound
then identify the limiting density, including the normalization factor.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set MeasureTheory TopologicalSpace PshLines InteriorCMA
open scoped Topology ContDiff ComplexOrder Convolution ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak.Rough
variable {n : ℕ} {o x : ComplexModel n} {u f : ComplexModel n → ℝ} {B : ℝ}
local notation "X" => ComplexModel n

open KEBall.BedfordTaylor

theorem det_bound {A : Herm n} (ha : A.PosSemidef) (ht : A.trace.re ≤ B) :
    A.det.re ≤ B^n := by
  have htrace : A.trace.re = ∑ i, ha.isHermitian.eigenvalues i := by
    rw [ha.isHermitian.trace_eq_sum_eigenvalues,← RCLike.ofReal_sum]
    rfl
  have he (i : Fin n) : ha.isHermitian.eigenvalues i ≤ B := by
    apply le_trans _ ht
    rw [htrace]
    exact Finset.single_le_sum (fun k _ => ha.eigenvalues_nonneg k) (Finset.mem_univ i)
  have hp := Finset.prod_le_prod (s := Finset.univ) (g := fun _ => B)
    (fun i _ => ha.eigenvalues_nonneg i) (fun i _ => he i)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp
  rw [ha.isHermitian.det_eq_prod_eigenvalues,← RCLike.ofReal_prod]
  exact hp

variable {Ω : Opens (ComplexModel n)} {v : ℕ → ComplexModel n → ℝ}

private theorem decreasing (hc : ∀ j, ContDiff ℝ ∞ (v j))
    (hp : ∀ j, ∀ y ∈ Ω, (complexHessian (v j) y).PosSemidef)
    (ht : TendstoUniformlyOn v u atTop Ω) :
    ∃ (q : ℕ → X → ℝ) (k : ℕ → ℕ), IsDecreasingApproximation Ω u q ∧
      Tendsto k atTop atTop ∧ ∀ j z, complexHessian (q j) z = complexHessian (v (k j)) z := by
  let ε (j : ℕ) := (1/2:ℝ)^j
  obtain ⟨k,hk,he⟩ := extraction_forall_of_eventually (fun j =>
    Metric.tendstoUniformlyOn_iff.mp ht (ε j) (by unfold ε; positivity))
  let q (j : ℕ) := v (k j) + (fun _ => 3*ε j)
  have hq (j : ℕ) (z : X) : complexHessian (q j) z = complexHessian (v (k j)) z := by
    have h2 : ContDiff ℝ 2 (v (k j)) :=
      (hc _).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    unfold q
    rw [complexHessian_add h2.contDiffAt contDiffAt_const,complexHessian_const,add_zero]
  refine ⟨q,k,⟨?_,?_,?_⟩,hk.tendsto_atTop,hq⟩
  · intro j
    have hs : ContDiff ℝ ∞ (q j) := (hc _).add contDiff_const
    apply isSmoothPshOn_of_coordinateHessian hs.contDiffOn
    intro y hy
    rw [hq]
    exact hp _ _ hy
  · intro y hy
    apply antitone_nat_of_succ_le
    intro j
    have hb (l : ℕ) : |u y - v (k l) y| < ε l := by
      rw [← Real.dist_eq]
      exact he l y hy
    have he' : ε (j+1) = ε j / 2 := by unfold ε; rw [pow_succ]; ring
    simp only [q,Pi.add_apply]
    linarith only [(abs_lt.mp (hb j)).2,(abs_lt.mp (hb (j+1))).1,he']
  intro y hy
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [q,Pi.add_apply,Function.comp_apply,mul_zero,add_zero] using
    ((ht.tendsto_at hy).comp hk.tendsto_atTop).add (hε.const_mul 3)

theorem identify {U : X → Herm n}
    (hs : BTSolution Ω u f) (hc : ∀ j, ContDiff ℝ ∞ (v j))
    (hp : ∀ j, ∀ y ∈ Ω, (complexHessian (v j) y).PosSemidef ∧
      (complexHessian (v j) y).trace.re ≤ B)
    (ht : TendstoUniformlyOn v u atTop Ω)
    (hl : ∀ᵐ x ∂volume.restrict (Ω : Set X),
      Tendsto (fun j => complexHessian (v j) x) atTop (𝓝 (U x)) ∧
        (U x).PosSemidef ∧ (U x).trace.re ≤ B) :
    ∀ᵐ x ∂volume.restrict (Ω : Set X), (U x).det.re = f x := by
  let μ := (volume : Measure X).restrict (Ω : Set X)
  let c := (n.factorial:ℝ)/Real.pi^n
  have hcpos : 0 < c := by unfold c; positivity
  obtain ⟨q,k,hq,hk,he⟩ := decreasing hc (fun j z hz => (hp j z hz).1) ht
  have hb (j : ℕ) (y : X) (hy : y ∈ Ω) : |smoothDensity (q j) y| ≤ c*B^n := by
    rw [abs_of_nonneg (smoothDensity_nonneg ((hq.1 j).2.2 y hy)),smoothDensity,he]
    exact mul_le_mul_of_nonneg_left (det_bound (hp _ y hy).1 (hp _ y hy).2) hcpos.le
  let d (x : X) := c*(U x).det.re
  have hd : ∀ᵐ x ∂μ, Tendsto (fun j => smoothDensity (q j) x) atTop (𝓝 (d x)) := by
    filter_upwards [hl] with x hx
    have ht' : Continuous (fun A : Herm n => c*A.det.re) :=
      continuous_const.mul (Complex.continuous_re.comp continuous_id.matrix_det)
    refine ((ht'.tendsto (U x)).comp (hx.1.comp hk)).congr fun j => ?_
    rw [smoothDensity,he]
    rfl
  have heq := topMeasure_eq_withDensity_of_smoothDensity_limit hs.equation.1 hq hb hd
  rw [hs.top_eq] at heq
  have hm : AEMeasurable d μ := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun j => (continuousOn_smoothDensity (hq.1 j).1).aemeasurable Ω.isOpen.measurableSet) hd
  have hf : AEMeasurable (fun x => c*f x) μ := aemeasurable_const.mul hs.measurable
  have h := (withDensity_eq_iff_of_sigmaFinite hf.ennreal_ofReal hm.ennreal_ofReal).mp heq
  filter_upwards [h,hl,hs.nonnegative] with x hx hx' hfx
  have hdet : 0 ≤ (U x).det.re := (Complex.nonneg_iff.mp hx'.2.1.det_nonneg).1
  have h' := congrArg ENNReal.toReal hx
  change (ENNReal.ofReal (c*f x)).toReal = (ENNReal.ofReal (c*(U x).det.re)).toReal at h'
  rw [ENNReal.toReal_ofReal (mul_nonneg hcpos.le hfx),
    ENNReal.toReal_ofReal (mul_nonneg hcpos.le hdet)] at h'
  exact mul_left_cancel₀ hcpos.ne' h'.symm

end PDEWeak.Rough
