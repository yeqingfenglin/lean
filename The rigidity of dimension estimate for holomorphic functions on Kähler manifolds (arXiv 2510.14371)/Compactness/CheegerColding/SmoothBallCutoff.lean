import PoincareLib.Geometry.Riemannian.Heat.Kernel.Cutoff.Profile
import PoincareLib.Geometry.Riemannian.Distance.LipschitzApproximation
import PoincareLib.Geometry.Riemannian.ScalarOperators.Composition

/-!
# Cutoffs with a fixed transition width

One scalar profile gives a radial cutoff for weak tests and a smooth
cutoff with a uniform first derivative bound for energy arguments.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric

/-- A fixed profile for the entire family of manifolds. -/
structure CutoffProfile where
  φ : ℝ → ℝ
  L : ℝ
  pos : 0 < L
  smooth : ContDiff ℝ ∞ φ
  range : ∀ r, φ r ∈ Icc 0 1
  one : ∀ r, r ≤ 1 → φ r = 1
  zero : ∀ r, 2 ≤ r → φ r = 0
  slope : ∀ r, -L ≤ deriv φ r ∧ deriv φ r ≤ 0
  second : ∀ r, -L ≤ deriv (deriv φ) r

theorem nonempty_cutoffProfile : Nonempty CutoffProfile := by
  obtain ⟨φ,_,B,C,_,hB,_,hs,hm,hr,h₁,h₀,_,hb,hc⟩ :=
    Poincare.Analysis.exists_radial_cutoff_profile
  exact ⟨⟨φ, max B C, hB.trans_le (le_max_left _ _), hs, hr, h₁,h₀,
    fun r => ⟨(neg_le_neg (le_max_right _ _)).trans (hc r),hm.deriv_nonpos⟩,
    fun r => (neg_le_neg (le_max_left _ _)).trans (hb r)⟩⟩

def fixedProfile : CutoffProfile := Classical.choice nonempty_cutoffProfile

namespace CutoffProfile

variable (P : CutoffProfile)

def shift (R t : ℝ) : ℝ := P.φ (t-R)

theorem shift_smooth (R : ℝ) : ContDiff ℝ ∞ (P.shift R) :=
  P.smooth.comp (contDiff_id.sub contDiff_const)

theorem deriv_shift (R t : ℝ) : deriv (P.shift R) t = deriv P.φ (t-R) := by
  simpa only [mul_one] using!
    ((P.smooth.differentiable (by simp) (t-R)).hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const R)).deriv

theorem deriv_shift_abs (R t : ℝ) : |deriv (P.shift R) t| ≤ P.L := by
  rw [P.deriv_shift]
  exact abs_le.mpr ⟨(P.slope _).1, (P.slope _).2.trans P.pos.le⟩

theorem deriv_shift_eq_zero (R t : ℝ) (h : t < R+1 ∨ R+2 < t) :
    deriv (P.shift R) t = 0 := by
  rcases h with h|h
  · have e : P.shift R =ᶠ[𝓝 t] fun _ => (1:ℝ) := by
      filter_upwards [eventually_lt_nhds h] with s hs using P.one _ (by linarith)
    rw [e.deriv_eq]; simp
  · have e : P.shift R =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [eventually_gt_nhds h] with s hs using P.zero _ (by linarith)
    rw [e.deriv_eq]; simp

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [ProperSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

/-- A smooth compact cutoff equal to one on the closed R-ball with a
dimension-independent bound on the gradient. -/
theorem smooth_cutoff (D : LeviCivitaData g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (o : X) (R : ℝ) :
    ∃ χ : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ closedBall o (R+3) ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∀ x ∈ closedBall o R, χ x = 1) ∧
      ∀ x, g.tangentNorm x (D.gradient χ x) ≤ 2*P.L := by
  obtain ⟨u,hu,he,hg⟩ := g.exists_smooth_distance_approx o
  let χ := P.shift R ∘ u
  have he' (x : X) : |u x - dist x o| ≤ 1 := by rw [dist_comm,hd]; exact he x
  have hsup : tsupport χ ⊆ closedBall o (R+3) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall]
    by_contra! h
    exact hx (P.zero (u x-R) (by linarith only [h,(abs_le.mp (he' x)).1]))
  refine ⟨χ,(P.shift_smooth R).contMDiff.comp hu,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsup,
    hsup,fun _ => P.range _,?_,?_⟩
  · intro x hx
    exact P.one (u x-R) (by linarith only [mem_closedBall.mp hx,(abs_le.mp (he' x)).2])
  · intro x
    have hgu := (D.gradient_norm_le_iff u x (by norm_num : (0:ℝ) ≤ 2)).mpr (hg x)
    have heq := D.gradient_comp ((hu x).mdifferentiableAt (by simp))
      ((P.shift_smooth R).differentiable (by simp) (u x))
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change ‖D.gradient (P.shift R ∘ u) x‖ ≤ 2 * P.L
    rw [heq,norm_smul,Real.norm_eq_abs,mul_comm 2]
    exact mul_le_mul (P.deriv_shift_abs _ _) hgu (norm_nonneg _) P.pos.le

end CutoffProfile

end CheegerColding
