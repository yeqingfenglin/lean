import KahlerRigidity.DivisionPoincare
import PoincareLib.Geometry.Riemannian.ScalarOperators.Composition

/-!
# Smooth truncation for the weak maximum principle

The transition vanishes precisely on the nonpositive half-line. Its
derivative is nonnegative and bounded, so testing with this transition
controls the gradient energy of the truncated function.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 940000

open PoincareMT PoincareMT.LeviCivitaData.Dirichlet UniformSpace
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace NNReal

namespace KahlerRigidity.Liu.ParallelComplexStructure.Division

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)


open Real

lemma transition_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, deriv smoothTransition t ≤ C := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (smoothTransition.contDiff (n := 1)).continuous_deriv_one.continuousOn
  refine ⟨|B|,abs_nonneg _,fun t => ?_⟩
  by_cases h : t ∈ Icc (0:ℝ) 1
  · exact (le_abs_self _).trans ((hB _ h).trans (le_abs_self _))
  have hz : deriv smoothTransition t = 0 := by
    rcases not_and_or.mp h with h|h
    · have e : smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
        (gt_mem_nhds (lt_of_not_ge h)).mono fun _ hs => smoothTransition.zero_of_nonpos hs.le
      rw [e.deriv_eq,deriv_const]
    · have e : smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
        (lt_mem_nhds (lt_of_not_ge h)).mono fun _ hs => smoothTransition.one_of_one_le hs.le
      rw [e.deriv_eq,deriv_const]
  rw [hz]
  exact abs_nonneg _

def clip (M : ℝ) (t : ℝ) : ℝ := smoothTransition (t - M)

lemma clip_smooth (M : ℝ) : ContDiff ℝ ∞ (clip M) :=
  smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma clip_deriv (M t : ℝ) : deriv (clip M) t = deriv smoothTransition (t - M) := by
  have h := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (t-M)).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const M)
  change deriv (smoothTransition ∘ fun x => x-M) t = _
  simpa only [mul_one] using h.deriv

def clipped (q : EnergyTest D univ) (a : EnergyTest D Ω) {M : ℝ}
    (hM : ∀ x, q x ≤ M) : EnergyTest D Ω := by
  let f := fun x => clip M (q x + a x)
  have hs : Function.support f ⊆ Function.support (a : X → ℝ) := by
    intro x hx
    by_contra hn
    exact hx (smoothTransition.zero_of_nonpos (sub_nonpos.mpr (by
      rw [show a x = 0 from not_not.mp hn,add_zero]
      exact hM x)))
  exact ⟨f,(clip_smooth M).contMDiff.comp (q.smooth.add a.smooth),
    HasCompactSupport.of_support_subset_isCompact a.hasCompactSupport.isCompact (hs.trans (subset_tsupport _)),(closure_mono hs).trans a.support_subset⟩

lemma clip_energy {C M : ℝ} (hC : ∀ t : ℝ, deriv smoothTransition t ≤ C)
    (q : EnergyTest D univ) (a : EnergyTest D Ω) (hM : ∀ x, q x ≤ M) :
    let t := clipped q a hM
    let b : EnergyTest D univ := q + testInclusion (subset_univ Ω) a
    let s : EnergyTest D univ := testInclusion (subset_univ Ω) t
    gradientEnergy D univ (s : H1Zero D univ) (s : H1Zero D univ) ≤
      C * gradientEnergy D univ (b : H1Zero D univ) (s : H1Zero D univ) := by
  intro t b s
  rw [gradientEnergy_coe,gradientEnergy_coe,← integral_const_mul]
  apply integral_mono (s.integrable_gradient s) ((b.integrable_gradient s).const_mul _)
  intro x
  have he : D.gradient s x = deriv smoothTransition (b x-M) • D.gradient b x := by
    change D.gradient (clip M ∘ (b : X → ℝ)) x = _
    rw [D.gradient_comp ((b.smooth x).mdifferentiableAt (by simp))
      ((clip_smooth M).differentiable (by simp) _),clip_deriv]
  have hd : 0 ≤ deriv smoothTransition (b x-M) := smoothTransition.monotone.deriv_nonneg
  have hn : 0 ≤ g.inner x (D.gradient b x) (D.gradient b x) := by
    by_cases hz : D.gradient b x = 0
    · simp [hz]
    exact (g.pos x _ hz).le
  simp only [he,map_smul,smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hC _) (mul_nonneg hd hn)

end KahlerRigidity.Liu.ParallelComplexStructure.Division
