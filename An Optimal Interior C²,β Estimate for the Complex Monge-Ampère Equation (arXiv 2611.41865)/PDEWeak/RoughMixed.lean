import PDEWeak.RoughMixedDistribution
import PDEWeak.RoughMixedFromDistribution

/-!
# The mixed trace bound for rough Bedford–Taylor data

Apply the distributional mixed trace bound to Green averages of
nonnegative tests. A truncation argument removes the boundedness
condition on the root, and the result passes to any a.e. representative.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
open Filter MeasureTheory Metric Set InteriorCMA
open scoped Topology ComplexOrder ContDiff
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak
variable {n : ℕ} {o : ComplexModel n} {u f g : ComplexModel n → ℝ}
local notation "X" => ComplexModel n

theorem RoughMixed.average_distribution [NeZero n]
    (hd : ContDiffOn ℝ 1 u (ball o 2)) (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ g x) (hi : IntegrableOn g (ball o 2) volume)
    (h : ∀ M : Herm n, M.PosDef → M.det = 1 → ∀ φ : X → ℝ,
      ContDiff ℝ ∞ φ → tsupport φ ⊆ ball o 2 → (∀ z, 0 ≤ φ z) →
      (n:ℝ) * (∫ z, g z * φ z) ≤ ∫ z, u z * (M * complexHessian φ z).trace.re) :
    MixedEstimate o u g ∧
      ∀ t : ℝ, 0 < t → ∀ z : X, closedBall z t ⊆ ball o 2 →
        IntegrableOn (fun s => s * ballMean g s z) (Ioo 0 t) volume := by
  let p (j : ℕ) (x : X) := min (g x) (j:ℝ)
  have hp (j : ℕ) : Measurable (p j) := hg.min measurable_const
  have hp0 (j : ℕ) (x : X) : 0 ≤ p j x := le_min (h0 x) (Nat.cast_nonneg j)
  have hp1 (j : ℕ) (x : X) : p j x ≤ g x := min_le_left _ _
  have hm (j : ℕ) : MixedEstimate o u (p j) := by
    apply RoughMixed.of_distribution hd (hp j) (B := j) (fun x => ⟨hp0 j x,min_le_right _ _⟩)
    intro M hM hdet φ hφ hs hnn
    apply le_trans _ (h M hM hdet φ hφ hs hnn)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    have test (v : X → ℝ) : (∫ z in ball o 2, v z * φ z) = ∫ z, v z * φ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (mt (@hs z) hz),mul_zero])
    have hi' : IntegrableOn (fun z => g z * φ z) (ball o 2) volume :=
      hi.mul_continuousOn_of_subset hφ.continuous.continuousOn
        measurableSet_ball (isCompact_closedBall _ _) ball_subset_closedBall
    have hle (z : X) : p j z * φ z ≤ g z * φ z :=
      mul_le_mul_of_nonneg_right (hp1 j z) (hnn z)
    rw [← test, ← test g]
    apply integral_mono _ hi' hle
    refine hi'.mono' ((hp j).mul hφ.continuous.measurable).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (mul_nonneg (hp0 j z) (hnn z))]
    exact hle z
  have hl : ∀ᵐ x ∂volume, Tendsto (fun j => p j x) atTop (𝓝 (g x)) := by
    filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (g x))]
      with j hj
    exact (min_eq_left hj).symm
  have hr (t : ℝ) (ht : 0 < t) (z : X) (hz : closedBall z t ⊆ ball o 2) :
      IntegrableOn (fun s => s * ballMean g s z) (Ioo 0 t) volume := by
    have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    apply RoughMixed.radial_integrable_of_green_le hp (fun j x => ⟨hp0 j x,hp1 j x⟩)
      hl ht hz hi (C := fun j => (j:ℝ)) (fun _ _ => min_le_right _ _)
      (M := ((1 : Herm n) * averageHessian u t z).trace.re / n)
    intro j
    rw [le_div_iff₀' hn]
    exact hm j t ht z hz 1 Matrix.PosDef.one (Matrix.det_one)
  refine ⟨?_,hr⟩
  intro t ht z hz M hM hdet
  have ht' := RoughMixed.green_limit hp (fun j x => ⟨hp0 j x,hp1 j x⟩) hl ht hz hi (hr t ht z hz)
  exact le_of_tendsto (ht'.const_mul (n:ℝ))
    (Eventually.of_forall (fun j => hm j t ht z hz M hM hdet))

/-- Every compactly contained Green ball has a finite radial integral
for the root, including after an arbitrary a.e. change of representative. -/
theorem BTSolution.mixed_with_integrability
    (h : BTSolution (interiorBall o) u f) (hn : 2 ≤ n)
    (hd : ContDiffOn ℝ 1 u (ball o 2)) (hi : IntegrableOn (root f) (ball o 2) volume)
    (he : root f =ᵐ[volume.restrict (ball o 2)] g) :
    MixedEstimate o u g ∧
      ∀ t : ℝ, 0 < t → ∀ z : X, closedBall z t ⊆ ball o 2 →
        IntegrableOn (fun s => s * ballMean g s z) (Ioo 0 t) volume := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨p,hp,hp0,heq,_⟩ := h.root_representative hn hi
  obtain ⟨hmix,hr⟩ := RoughMixed.average_distribution hd hp hp0 (hi.congr heq) (by
    intro M hM hdet φ hφ hs hnn
    have hv := h.mixed_distribution_of_root_integrable hn hd.continuousOn hi hM hdet hφ hs hnn
    have hE : (∫ z, p z * φ z) = ∫ z, root f z * φ z := by
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' measurableSet_ball).mp heq] with z hz
      by_cases hz' : z ∈ tsupport φ
      · rw [hz (hs hz')]
      rw [image_eq_zero_of_notMem_tsupport hz', mul_zero, mul_zero]
    rwa [hE])
  refine ⟨?_, ?_⟩
  · intro t ht z hz M hM hdet
    rw [(green_germ_ae (he.symm.trans heq) ht hz).eq_of_nhds]
    exact hmix t ht z hz M hM hdet
  intro t ht z hz
  apply (hr t ht z hz).congr
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro s hs
  have hi' : closedBall z s ⊆ ball o 2 := (closedBall_subset_closedBall hs.2.le).trans hz
  dsimp only
  rw [ballMean_eq_setAverage _ _ hs.1,ballMean_eq_setAverage _ _ hs.1,
    setAverage_eq,setAverage_eq]
  rw [integral_congr_ae (show p =ᵐ[volume.restrict (closedBall z s)] g from
    ae_mono (Measure.restrict_mono hi' le_rfl) (heq.symm.trans he))]

theorem BTSolution.mixed_of_root_integrable
    (h : BTSolution (interiorBall o) u f) (hn : 2 ≤ n)
    (hd : ContDiffOn ℝ 1 u (ball o 2)) (hi : IntegrableOn (root f) (ball o 2) volume)
    (he : root f =ᵐ[volume.restrict (ball o 2)] g) : MixedEstimate o u g :=
  (h.mixed_with_integrability hn hd hi he).1

/-- The density is merely integrable and the root representative can be
changed on any null set. No pointwise continuity of either is imposed. -/
theorem BTSolution.mixed_ae
    (h : BTSolution (interiorBall o) u f) (hn : 2 ≤ n)
    (hd : ContDiffOn ℝ 1 u (ball o 2)) (hf : IntegrableOn f (ball o 2) volume)
    (he : root f =ᵐ[volume.restrict (ball o 2)] g) : MixedEstimate o u g := by
  exact h.mixed_of_root_integrable hn hd (h.root_integrable hn hf) he

theorem BTSolution.mixed_data {m L : ℝ}
    (h : BTSolution (interiorBall o) u f) (hn : 2 ≤ n)
    (hd : ContDiffOn ℝ 1 u (ball o 2)) (data : Density.Data o (root f) m L) :
    MixedEstimate o u (Density.representative o (root f) L) := by
  let _ : NeZero n := ⟨by omega⟩
  exact h.mixed_of_root_integrable hn hd data.int data.ae_eq.symm

end PDEWeak
