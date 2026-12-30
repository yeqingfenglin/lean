import KahlerRigidity.WeightedSolution
import KahlerRigidity.UniformWeightPairing

/-!
# A complex datum in the weighted approximation theorem

The bound depends only on the antiholomorphic derivative. This
cancellation allows poles at any points where the datum is holomorphic.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open PoincareMT PoincareMT.LeviCivitaData.Dirichlet
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

variable (K : ParallelComplexStructure D) [PreconnectedSpace X]

theorem pairing_estimate_complex {φ a b c d : X → ℝ} {M : ℝ}
    (hφ : ContMDiff Iᵣ R ∞ φ) (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (hc : ContMDiff Iᵣ R ∞ c) (hd : ContMDiff Iᵣ R ∞ d)
    (ca : HasCompactSupport a) (cb : HasCompactSupport b)
    (cc : HasCompactSupport c) (cd : HasCompactSupport d)
    (hr : ∀ x v, 0 ≤ D.ricci x v v) (hM : 0 ≤ M)
    (he : ∀ x v, (g.inner x (dbar K c d x) v)^2 * Real.exp (-φ x) ≤
      M * K.planeTrace φ x v) :
    (∫ x, ⟪(c x : ℂ) + Complex.I * d x,weightedLaplacian K φ a b x⟫_ℝ *
      Real.exp (-φ x) ∂g.volumeMeasure)^2 ≤
      g.volumeMeasure.real (tsupport (dbar K c d)) * M *
        ∫ x, ‖weightedLaplacian K φ a b x‖^2 * Real.exp (-φ x) ∂g.volumeMeasure := by
  rw [integral_inner_weightedLaplacian K hφ ha hb hc hd ca cb]
  let U := dbar K c d
  let V := dbar K a b
  let f := fun x => g.inner x (U x) (V x) * Real.exp (-φ x)
  have hU := dbar_smooth K hc hd
  have hV := dbar_smooth K ha hb
  have ht := dbar_support K ca cb
  have hu := dbar_support K cc cd
  have hzero (x : X) (hx : x ∉ tsupport U) : f x = 0 := by
    unfold f
    rw [image_eq_zero_of_notMem_tsupport hx, map_zero,zero_apply,zero_mul]
  have hs : ContMDiff Iᵣ R ∞ (fun x => g.inner x (U x) (V x)) := fun x =>
    (inner_reg g (Eventually.of_forall hU) (Eventually.of_forall hV) (x := x)).self_of_nhds
  have hf : Continuous f := hs.continuous.mul hφ.continuous.neg.rexp
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    hu.isCompact (fun x hx => Classical.byContradiction (fun hz => hx (hzero x hz)))
  have h₂ : Integrable (fun x => (f x)^2) g.volumeMeasure :=
    (hf.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hfc.isCompact fun x hx =>
        subset_tsupport f (fun hz => hx (by simp [hz])))
  apply (integral_square_le (hu.isCompact.measure_lt_top.ne)
    (hf.integrable_of_hasCompactSupport hfc) h₂ hzero).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  apply le_trans _ (mul_le_mul_of_nonneg_left (basic_estimate K hφ ha hb ca cb hr) hM)
  rw [← integral_const_mul]
  refine integral_mono h₂ ((integrable_levi_weight K hφ hV ht).const_mul M) ?_
  intro x
  change f x ^ 2 ≤ M * (K.planeTrace φ x (V x) * Real.exp (-φ x))
  unfold f
  rw [mul_pow, pow_two (Real.exp _),← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he x (V x)) (Real.exp_pos _).le

theorem weak_weighted_complex {φ c d : X → ℝ} {M : ℝ}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hc : ContMDiff Iᵣ R ∞ c) (hd : ContMDiff Iᵣ R ∞ d)
    (cc : HasCompactSupport c) (cd : HasCompactSupport d)
    (hr : ∀ x v, 0 ≤ D.ricci x v v) (hM : 0 ≤ M)
    (he : ∀ x v, (g.inner x (dbar K c d x) v)^2 * Real.exp (-φ x) ≤
      M * K.planeTrace φ x v) :
    ∃ H, WeakSolution K φ H ∧
      WeightedBound g.volumeMeasure (H - fun x => (c x : ℂ) + Complex.I * d x) φ
        (g.volumeMeasure.real (tsupport (dbar K c d)) * M) := by
  have ht : HasCompactSupport (fun x => (c x : ℂ) + Complex.I * d x) :=
    HasCompactSupport.of_support_subset_isCompact (cc.isCompact.union cd.isCompact) fun x hx => by
      by_contra hn
      obtain ⟨h₁,h₂⟩ := not_or.mp hn
      exact hx (by simp [image_eq_zero_of_notMem_tsupport h₁,image_eq_zero_of_notMem_tsupport h₂])
  apply weak_weighted_of_pairing K hφ
    ((Complex.continuous_ofReal.comp hc.continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hd.continuous)))
    ht (mul_nonneg measureReal_nonneg hM)
  intro a b
  exact pairing_estimate_complex K hφ a.smooth b.smooth hc hd
    a.hasCompactSupport b.hasCompactSupport cc cd hr hM he

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
