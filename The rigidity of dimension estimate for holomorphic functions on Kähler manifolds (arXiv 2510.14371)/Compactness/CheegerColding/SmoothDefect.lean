import CheegerColding.DifferenceEnergy

/-!
# Mean squared gradient error of an almost unit Lipschitz coordinate
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {o : X} {δ : ℝ} {u v f χ : X → ℝ}

def smoothDefectCost (m : ℕ) := 5 + 8 * fixedProfile.L * harmonicLip m

theorem smoothDefectCost_pos (m : ℕ) : 0 < smoothDefectCost m := by
  have := fixedProfile.pos
  have := harmonicLip_pos m
  unfold smoothDefectCost
  positivity

private theorem weighted_defect {t a b F q r s L : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
    (ht : t = 2*F + b-a) (hb : b ≤ (1+δ)^2) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hr : |r| ≤ 2*δ) (hs : |s| ≤ L) :
    q*t ≤ (3+4*L)*δ + |a-1| + 2*(q*F + r*s) := by
  have hp := mul_le_mul hr hs (abs_nonneg s) (by positivity)
  rw [← abs_mul] at hp
  have h : b-a ≤ 3*δ + |a-1| := by
    nlinarith only [hb,neg_le_abs (a-1),mul_le_mul_of_nonneg_left hd' hd.le]
  have h' := (mul_le_mul_of_nonneg_left h hq.1).trans
    (mul_le_of_le_one_left (by positivity) hq.2)
  rw [ht]
  linarith only [h',(abs_le.mp hp).1]

variable [ProperSpace X]

theorem UnitHeight.smooth_defect (hu : UnitHeight D o δ f u)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hv : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ v)
    (hv' : ∀ x ∈ ball o 5, |v x - f x| ≤ δ)
    (hl : ∀ x ∈ ball o 5, g.tangentNorm x (D.gradient v x) ≤ 1 + δ) :
    (∫ x in ball o 1, energy D (fun y => u y - v y) x ∂g.volumeMeasure) ≤
      smoothDefectCost m * δ * g.volumeMeasure.real (ball o 5) := by
  obtain ⟨χ,hχ,_,hs,hq,h₁,hg⟩ := fixedProfile.smooth_cutoff D hd o 1
  let μ := g.volumeMeasure
  let B := ball o 5
  let A := ball o 1
  let w := fun y => u y - v y
  let F := fun x => χ x * mvfderiv (𝓡 (m+1)) w x (D.gradient u x) +
      w x * mvfderiv (𝓡 (m+1)) χ x (D.gradient u x)
  let L := 2 * fixedProfile.L * harmonicLip m
  have hs' : tsupport χ ⊆ B := hs.trans (closedBall_subset_ball (by norm_num))
  have hB : B ⊆ ball o 10 := ball_subset_ball (by norm_num)
  have hA : A ⊆ B := ball_subset_ball (by norm_num)
  have hF : Integrable F μ ∧ ∫ x, F x ∂μ = 0 :=
    green_difference D hu.smooth hu.compact hv hχ
      (fun x hx => hu.harmonic _ (hB (hs' hx))) o
  have hmean : MeanBound μ B F 0 := by
    refine ⟨hF.1.integrableOn,?_⟩
    have hz (x) (hx : x ∉ B) : F x = 0 := by
      have h' : x ∉ tsupport χ := fun h => hx (hs' h)
      unfold F
      rw [image_eq_zero_of_notMem_tsupport h',← D.inner_gradient χ,
        D.gradient_eq_zero_of_notMem_tsupport h']
      simp
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,hF.2,zero_mul]
  have hw : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ w := hu.smooth.sub hv
  have he : IntegrableOn (energy D w) B μ := integrable_ball_of_continuous (smooth_energy D hw).continuous o 5
  have hn := ((MeanBound.const (μ := μ) (S := B) measure_ball_lt_top.ne ((3+4*L)*δ)).add
    (hu.defect_mean hδ)).add (hmean.mul (by norm_num : (0:ℝ) ≤ 2))
  have hi : IntegrableOn (A.indicator (energy D w)) B μ := he.indicator measurableSet_ball
  have hh := hn.mono measurableSet_ball hi (by
    intro x hx
    have hle : A.indicator (energy D w) x ≤ χ x * energy D w x := by
      by_cases h : x ∈ A
      · rw [indicator_of_mem h,h₁ _ (ball_subset_closedBall h),one_mul]
      · rw [indicator_of_notMem h]
        exact mul_nonneg (hq x).1 (energy_nonneg _ _ _)
    apply hle.trans
    refine weighted_defect (hq x) (gradient_difference_energy D hu.smooth hv x) ?_ hδ hδ' ?_ ?_
    · rw [← gradNorm_sq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hl _ hx) _
    · unfold w
      linarith only [abs_sub_le (u x) (f x) (v x),hu.close x (hB hx),hv' x hx,abs_sub_comm (v x) (f x)]
    · exact (D.abs_mvfderiv_le_gradient_norm χ x (D.gradient u x)).trans
        (mul_le_mul (hg x) (hu.lip _ (hB hx)) (Real.sqrt_nonneg _)
          (mul_nonneg (by norm_num) fixedProfile.pos.le)))
  have hb := hh.le
  rw [setIntegral_indicator measurableSet_ball,inter_eq_self_of_subset_right hA] at hb
  exact hb.trans_eq (by unfold smoothDefectCost L; ring)

end CheegerColding