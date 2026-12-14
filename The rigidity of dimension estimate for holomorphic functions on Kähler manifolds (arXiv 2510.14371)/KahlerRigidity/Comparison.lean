import KahlerRigidity.ScalarLimit
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Rescaled comparison maps and normalized function estimates -/

noncomputable section
namespace KahlerRigidity

open MvPolynomial Filter
open scoped Topology

variable {X σ : Type*} [MetricSpace X] {A : Subalgebra ℂ (X → ℂ)}
  {p : X} {d n : ℕ}

/-- The standard scale-invariant interior Lipschitz estimate.
Only the estimate on concentric balls about one point is needed. -/
def InteriorGradient (p : X) (A : Subalgebra ℂ (X → ℂ)) :=
  ∃ C : ℝ, 0 < C ∧ ∀ f ∈ A, ∀ r M : ℝ, 0 < r → 0 < M →
    (∀ y, dist p y ≤ 2*r → ‖f y‖ ≤ M) →
    ∀ x y, dist p x ≤ r → dist p y ≤ r →
    dist (f x) (f y) ≤ C * M * (dist x y / r)

/-- A modulus on the rescaled R-ball, independent of its original radius. -/
theorem InteriorGradient.normalized (hc : InteriorGradient p A) (h : ThreeCircle p A)
    (d : ℕ) {R : ℝ} (hR : 1 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → ∀ f ∈ growthSpace A p d,
      (∀ y, dist p y ≤ r → ‖f y‖ ≤ 1) →
      ∀ x y, dist p x ≤ r*R → dist p y ≤ r*R → dist x y < r*δ →
        dist (f x) (f y) < ε := by
  obtain ⟨C,hC,g⟩ := hc
  let M := (2*R)^d
  have hr₀ : 0 < R := zero_lt_one.trans_le hR
  have hM : 0 < M := by unfold M; positivity
  refine ⟨ε/(C*M),by positivity,fun r hr f hf hn x y hx hy hxy => ?_⟩
  have hb (z : X) (hz : dist p z ≤ 2*(r*R)) : ‖f z‖ ≤ M := by
    rw [show 2*(r*R) = r*(2*R) by ring] at hz
    simpa only [one_mul] using h.rescale hf hr zero_lt_one hn
      (show 1 ≤ 2 * R by linarith) hz
  refine (g f hf.1 (r*R) M (by positivity) hM hb x y hx hy).trans_lt ?_
  rw [mul_comm, ← lt_div_iff₀ (by positivity : 0 < C*M), div_lt_iff₀ (by positivity : 0 < r*R)]
  refine hxy.trans_le ?_
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hr.le hR) (by positivity)

/-- Basic metric data from a collapsing sequence. The model is rescaled so
the comparison maps have asymptotic Lipschitz constant at most one for
the coordinate sup norm. The inverse maps on rescaled unit balls have
uniformly bounded images. No continuity of either map is built in. -/
structure Comparison (p : X) (n : ℕ) where
  m : ℕ
  fewer : m < n
  realVars : Finset (Option (Fin m))
  distinguished : none ∈ realVars
  radius : ℕ → ℝ
  pos : ∀ i, 0 < radius i
  sample : ℕ → (Option (Fin m) → ℂ) → X
  center : ∀ i, sample i 0 = p
  distortion : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∀ z ∈ mixedDomain realVars, ‖z‖ ≤ R → ∀ w ∈ mixedDomain realVars, ‖w‖ ≤ R →
      dist (sample i z) (sample i w) ≤ radius i * (dist z w + ε)
  project : ℕ → X → (Option (Fin m) → ℂ)
  bounded : ∃ B : ℝ, ∀ i x, dist p x ≤ radius i →
    project i x ∈ mixedDomain realVars ∧ ‖project i x‖ ≤ B
  near : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, dist p x ≤ radius i →
    dist (sample i (project i x)) x < radius i * ε

theorem mixedDomain_closed [Fintype σ] (s : Finset σ) : IsClosed (mixedDomain s) := by
  simp only [mixedDomain, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (Complex.continuous_im.comp (continuous_apply i)) continuous_const

theorem zero_mem_mixed (s : Finset σ) : (0 : σ → ℂ) ∈ mixedDomain s :=
  fun _ _ => Complex.zero_im

namespace Comparison
variable (L : Comparison p n)

theorem bounds (z : Option (Fin L.m) → ℂ) (hz : z ∈ mixedDomain L.realVars) :
    ∀ᶠ i in atTop, dist p (L.sample i z) ≤ L.radius i * (2 + ‖z‖) := by
  filter_upwards [L.distortion (1+‖z‖) (by positivity) 2 (by norm_num)] with i hi
  have hh := hi 0 (zero_mem_mixed _) (by simp; positivity) z hz (by simp)
  rw [L.center,dist_zero_left,add_comm] at hh
  exact hh

/-- The pullbacks are asymptotically equicontinuous on the model even if
the comparison maps are discontinuous. -/
theorem pullback_control (hc : InteriorGradient p A) (h : ThreeCircle p A)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {f : ℕ → X → ℂ}
    (hg : ∀ i, f i ∈ growthSpace A p d)
    (hn : ∀ i y, dist p y ≤ L.radius (φ i) → ‖f i y‖ ≤ 1)
    (z : Option (Fin L.m) → ℂ) (hz : z ∈ mixedDomain L.realVars) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ w ∈ mixedDomain L.realVars, dist z w < δ →
      dist (f i (L.sample (φ i) z)) (f i (L.sample (φ i) w)) < ε := by
  let R := 3 + ‖z‖
  have hR : 1 ≤ R := by unfold R; linarith [norm_nonneg z]
  have hR₀ := zero_lt_one.trans_le hR
  obtain ⟨δ,hδ,hb⟩ := hc.normalized h d hR ε hε
  let η := min 1 (δ/2)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  refine ⟨η,hη,?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (L.distortion R hR₀ η hη)] with i hi
  intro w hw hwz
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hwz
  have hη₁ : η ≤ 1 := min_le_left ..
  have hη₂ : η ≤ δ/2 := min_le_right ..
  have hzw : ‖w‖ ≤ 1 + ‖z‖ := by
    have ht := dist_triangle w z 0
    rw [dist_zero_right,dist_zero_right,dist_comm w] at ht
    linarith
  have hzR : ‖z‖ ≤ R := by unfold R; linarith
  have hwR : ‖w‖ ≤ R := by unfold R; linarith
  have hx := hi 0 (zero_mem_mixed _) (by simpa using hR₀.le) z hz hzR
  have hy := hi 0 (zero_mem_mixed _) (by simpa using hR₀.le) w hw hwR
  rw [L.center,dist_zero_left] at hx hy
  refine hb _ (L.pos _) (f i) (hg i) (hn i) _ _ (hx.trans ?_) (hy.trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left (by unfold R; linarith) (L.pos _).le
  · exact mul_le_mul_of_nonneg_left (by unfold R; linarith) (L.pos _).le
  · exact (hi z hz hzR w hw hwR).trans_lt (mul_lt_mul_of_pos_left (by linarith) (L.pos _))

/-- Convergence at moving points follows from the projection error and
the same gradient estimate. -/
theorem moving_points (hc : InteriorGradient p A) (h : ThreeCircle p A) (d : ℕ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {y : ℕ → X}
    (hy : ∀ i, dist p (y i) ≤ L.radius (φ i)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ z ∈ mixedDomain L.realVars,
      ∀ (f : ℕ → X → ℂ) P, (∀ i, f i ∈ growthSpace A p d) →
        (∀ i w, dist p w ≤ L.radius (φ i) → ‖f i w‖ ≤ 1) →
        Approximates L.realVars (L.sample ∘ φ) f P →
        Tendsto (fun i => f (ψ i) (y (ψ i))) atTop (𝓝 (eval z P)) := by
  obtain ⟨B,hB⟩ := L.bounded
  let w := fun i => L.project (φ i) (y i)
  have hw (i : ℕ) := hB (φ i) (y i) (hy i)
  have hK := (isCompact_closedBall (0 : Option (Fin L.m) → ℂ) B).inter_right
    (mixedDomain_closed L.realVars)
  obtain ⟨z,hz,ψ,hψ,ht⟩ := hK.tendsto_subseq (x := w) (fun i =>
    ⟨by rw [Metric.mem_closedBall,dist_zero_right]; exact (hw i).2,(hw i).1⟩)
  refine ⟨ψ,hψ,z,hz.2,fun f P hg hn ha => ?_⟩
  have ht' : Tendsto (w ∘ ψ) atTop (𝓝[mixedDomain L.realVars] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun i => (hw (ψ i)).1⟩
  have hcomp := TendstoLocallyUniformlyOn.tendsto_comp (ha.subseq hψ)
    (P.continuous_eval.continuousAt.continuousWithinAt) hz.2 ht'
  apply hcomp.congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := hc.normalized h d (by norm_num : (1:ℝ) ≤ 2) ε hε
  filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually
    (L.near (min 1 δ) (lt_min zero_lt_one hδ))] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  have h₁ := hi (y (ψ i)) (hy (ψ i))
  have hr := L.pos (φ (ψ i))
  have h₂ := h₁.trans_le (mul_le_of_le_one_right hr.le (min_le_left ..))
  have h₃ := h₁.trans_le (mul_le_mul_of_nonneg_left (min_le_right ..) hr.le)
  refine hb _ hr _ (hg (ψ i)) (hn (ψ i)) _ _ ?_ (by linarith [hy (ψ i)]) h₃
  have hh := dist_triangle p (y (ψ i)) (L.sample (φ (ψ i)) (w (ψ i)))
  rw [dist_comm (y (ψ i))] at hh
  exact hh.trans (by simpa only [mul_two] using! add_le_add (hy (ψ i)) h₂.le)

end Comparison
end KahlerRigidity
