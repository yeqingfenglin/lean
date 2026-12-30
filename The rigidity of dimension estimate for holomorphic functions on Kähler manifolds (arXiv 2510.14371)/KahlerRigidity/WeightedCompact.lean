import KahlerRigidity.EnvelopeUniform
import KahlerRigidity.UniformWeightPairing

/-!
# A uniform estimate away from the poles

It suffices to control the weight on the compact support of the
antiholomorphic derivative, even when its lower bound on the whole
support of the datum tends to minus infinity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open PoincareMT
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

variable (K : ParallelComplexStructure D)

theorem metric_cauchy (g : RiemannianMetric m X) (x : X)
    (u v : TangentSpace Iᵣ x) :
    g.inner x u v ^ 2 ≤ g.inner x u u * g.inner x v v := by
  let _ : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  change (inner ℝ u v)^2 ≤ inner ℝ u u * inner ℝ v v
  simpa only [sq_abs, mul_pow, real_inner_self_eq_norm_sq] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2

theorem uniform_complex_bound {W F c d : X → ℝ}
    (hW : ContMDiff Iᵣ R ∞ W) (hp : ∀ x v, v ≠ 0 → 0 < K.planeTrace W x v)
    (hF : Continuous F)
    (hc : ContMDiff Iᵣ R ∞ c) (hd : ContMDiff Iᵣ R ∞ d)
    (cc : HasCompactSupport c) (cd : HasCompactSupport d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ φ : X → ℝ,
      (∀ x v, K.planeTrace W x v ≤ K.planeTrace φ x v) →
      (∀ x ∈ tsupport (dbar K c d), F x ≤ φ x) →
      ∀ x v, (g.inner x (dbar K c d x) v)^2 * Real.exp (-φ x) ≤
        M * K.planeTrace φ x v := by
  let U := dbar K c d
  have hU := dbar_smooth K hc hd
  have hu := (dbar_support K cc cd).isCompact
  obtain ⟨ε,hε,hb⟩ := K.compact_trace_lower hu (fun x _ => hW x) (fun x _ => hp x)
  have hs : ContMDiff Iᵣ R ∞ (fun x => g.inner x (U x) (U x)) := fun x =>
    (inner_reg g (Eventually.of_forall hU) (Eventually.of_forall hU) (x := x)).self_of_nhds
  obtain ⟨B,hB⟩ := hu.exists_bound_of_continuousOn
    (hs.continuous.mul hF.neg.rexp).continuousOn
  refine ⟨|B| / ε,by positivity,fun φ hφ hl x v => ?_⟩
  have hv : 0 ≤ g.inner x v v := by
    by_cases he : v = 0
    · simp [he]
    exact (g.pos x v he).le
  by_cases hx : x ∈ tsupport U
  · have h₁ : g.inner x (U x) (U x) * Real.exp (-F x) ≤ |B| :=
      (le_abs_self _).trans ((hB x hx).trans (le_abs_self B))
    have h₂ := Real.exp_le_exp.mpr (neg_le_neg (hl x hx))
    have h₃ := (hb x hx v).trans (hφ x v)
    change (g.inner x (U x) v)^2 * _ ≤ _
    calc
      _ ≤ (g.inner x (U x) (U x) * g.inner x v v) * Real.exp (-F x) :=
        mul_le_mul (metric_cauchy g x _ _) h₂ (Real.exp_pos _).le
          ((sq_nonneg _).trans (metric_cauchy g x _ _))
      _ ≤ |B| * g.inner x v v := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right h₁ hv
      _ = |B| / ε * (ε * g.inner x v v) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
  · have h₁ : 0 ≤ K.planeTrace W x v := by
      by_cases he : v = 0
      · simp [he,planeTrace,D.hessian_eq_inner_connection_gradient (hW x)]
      exact (hp _ _ he).le
    change (g.inner x (U x) v)^2 * _ ≤ _
    rw [image_eq_zero_of_notMem_tsupport hx,map_zero,zero_apply,zero_pow (by decide),zero_mul]
    exact mul_nonneg (by positivity) (h₁.trans (hφ _ _))

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
