import KahlerRigidity.CheegerColding.Diagonal
import KahlerRigidity.Ascoli
import KahlerRigidity.LimitDegree
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Scalar compactness on moving-center blow-downs

The growth space is based at one fixed point. The unit-ball normalization
and all gradient estimates are based at the moving centers. In particular,
no bound on the centers in units of the blow-down scale is required.
The comparison maps need not be continuous.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter
open scoped Topology

variable {X : Type*} [MetricSpace X] {A : Subalgebra ℂ (X → ℂ)} {p : X} {d : ℕ}

/-- Polynomial growth of the same integral order persists under recentering. -/
theorem growthSpace_center_eq (A : Subalgebra ℂ (X → ℂ)) (p q : X) (d : ℕ) :
    growthSpace A p d = growthSpace A q d := by
  have h (x z : X) : growthSpace A x d ≤ growthSpace A z d := by
    intro f hf
    obtain ⟨ha,M,hM,hb⟩ := mem_growthSpace.mp hf
    refine mem_growthSpace.mpr ⟨ha,M * (1 + dist x z)^d,by positivity,fun y => ?_⟩
    rw [mul_assoc,← mul_pow]
    refine (hb y).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ _) hM)
    linarith only [dist_triangle x z y,mul_nonneg
      (dist_nonneg (x := x) (y := z)) (dist_nonneg (x := z) (y := y))]
  exact le_antisymm (h p q) (h q p)

/-- The scale-invariant interior gradient bound with one constant for all
centers. A family of unrelated constants indexed by the point would not
give the uniform estimates needed for moving centers. -/
def UniformGradient (A : Subalgebra ℂ (X → ℂ)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : X, ∀ f ∈ A, ∀ r M : ℝ, 0 < r → 0 < M →
    (∀ y, dist p y ≤ 2*r → ‖f y‖ ≤ M) →
    ∀ x y, dist p x ≤ r → dist p y ≤ r →
      dist (f x) (f y) ≤ C * M * (dist x y / r)

/-- A single modulus on rescaled balls, valid independently of center
and scale, for functions from the fixed growth space. -/
theorem UniformGradient.normalized (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A)
    (p : X) (d : ℕ) {R : ℝ} (hR : 1 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : X, ∀ r : ℝ, 0 < r → ∀ f ∈ growthSpace A p d,
      (∀ y, dist q y ≤ r → ‖f y‖ ≤ 1) →
      ∀ x y, dist q x ≤ r*R → dist q y ≤ r*R → dist x y < r*δ →
        dist (f x) (f y) < ε := by
  obtain ⟨C,hC,g⟩ := hc
  let M := (2*R)^d
  have hr₀ : 0 < R := zero_lt_one.trans_le hR
  have hM : 0 < M := by unfold M; positivity
  refine ⟨ε/(C*M),by positivity,fun q r hr f hf hn x y hx hy hxy => ?_⟩
  rw [growthSpace_center_eq A p q] at hf
  have hb (z : X) (hz : dist q z ≤ 2*(r*R)) : ‖f z‖ ≤ M := by
    rw [show 2*(r*R) = r*(2*R) by ring] at hz
    simpa only [one_mul] using (h q).rescale hf hr zero_lt_one hn
      (show 1 ≤ 2 * R by linarith) hz
  refine (g q f hf.1 (r*R) M (by positivity) hM hb x y hx hy).trans_lt ?_
  rw [mul_comm, ← lt_div_iff₀ (by positivity : 0 < C*M), div_lt_iff₀ (by positivity : 0 < r*R)]
  refine hxy.trans_le ?_
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hr.le hR) (by positivity)

namespace BlowDown

variable {E : Type*} [NormedAddCommGroup E] (D : BlowDown X (0 : E))
  {φ : ℕ → ℕ} {f : ℕ → X → ℂ}

/-- On each bounded ball the samples eventually have a uniform additive
distortion bound in units of the geometric scale. -/
theorem upper_distortion {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z w : E, ‖z‖ ≤ R → ‖w‖ ≤ R →
      dist (D.sample i z) (D.sample i w) ≤ D.scale i * (dist z w + ε) := by
  filter_upwards [D.approx R hR ε hε] with i hi
  intro z w hz hw
  rw [mul_comm,← div_le_iff₀ (D.pos i)]
  have hu := (abs_le.mp (hi.distortion z w (by simpa) (by simpa))).2
  linarith only [hu]

theorem bounds (z : E) : ∀ᶠ i in atTop,
    dist (D.center i) (D.sample i z) ≤ D.scale i * (2 + ‖z‖) := by
  filter_upwards [D.upper_distortion (show 0 < 1 + ‖z‖ by positivity)
    (show (0 : ℝ) < 2 by norm_num)] with i hi
  have hz := hi 0 z (by simp; positivity) (by simp)
  rw [dist_zero_left,add_comm] at hz
  exact hz

theorem pullback_control (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A)
    (hφ : StrictMono φ) (hg : ∀ i, f i ∈ growthSpace A p d)
    (hn : ∀ i w, dist (D.center (φ i)) w ≤ D.scale (φ i) → ‖f i w‖ ≤ 1)
    (z : E) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ w : E, dist z w < δ →
      dist (f i (D.sample (φ i) z)) (f i (D.sample (φ i) w)) < ε := by
  let R := 3 + ‖z‖
  have hR : 1 ≤ R := by unfold R; linarith [norm_nonneg z]
  obtain ⟨δ,hδ,hb⟩ := hc.normalized h p d hR ε hε
  let η := min 1 (δ/2)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  refine ⟨η,hη,?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually
    (D.upper_distortion (zero_lt_one.trans_le hR) hη)] with i hi
  intro w hwz
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hwz
  have hη₁ : η ≤ 1 := min_le_left ..
  have hη₂ : η ≤ δ/2 := min_le_right ..
  have hzw : ‖w‖ ≤ 1 + ‖z‖ := by
    have ht := dist_triangle w z 0
    rw [dist_zero_right,dist_zero_right,dist_comm w] at ht
    linarith
  have hzR : ‖z‖ ≤ R := by unfold R; linarith
  have hwR : ‖w‖ ≤ R := by unfold R; linarith
  have h0 : ‖(0 : E)‖ ≤ R := by simpa using (zero_lt_one.trans_le hR).le
  have hx := hi 0 z h0 hzR
  have hy := hi 0 w h0 hwR
  rw [dist_zero_left] at hx hy
  refine hb _ _ (D.pos _) (f i) (hg i) (hn i) _ _ (hx.trans ?_) (hy.trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left (by unfold R; linarith) (D.pos _).le
  · exact mul_le_mul_of_nonneg_left (by unfold R; linarith) (D.pos _).le
  · exact (hi z w hzR hwR).trans_lt (mul_lt_mul_of_pos_left (by linarith) (D.pos _))

theorem pointwise_bounds (h : ∀ x, ThreeCircle x A) (hφ : StrictMono φ)
    (hg : ∀ i, f i ∈ growthSpace A p d)
    (hn : ∀ i w, dist (D.center (φ i)) w ≤ D.scale (φ i) → ‖f i w‖ ≤ 1)
    (z : E) :
    ∀ᶠ i in atTop, ‖f i (D.sample (φ i) z)‖ ≤ (2+‖z‖)^d := by
  filter_upwards [hφ.tendsto_atTop.eventually (D.bounds z)] with i hi
  have hR : 1 ≤ 2 + ‖z‖ := by linarith [norm_nonneg z]
  have hf := hg i
  rw [growthSpace_center_eq A p (D.center (φ i))] at hf
  simpa only [one_mul] using (h _).rescale hf (D.pos _) zero_lt_one (hn i) hR hi

/-- Continuity follows from asymptotic equicontinuity even for discontinuous
samples. The growth estimate holds without an a priori polynomial model. -/
theorem limit_estimates (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A)
    (hφ : StrictMono φ) (hg : ∀ i, f i ∈ growthSpace A p d)
    (hn : ∀ i w, dist (D.center (φ i)) w ≤ D.scale (φ i) → ‖f i w‖ ≤ 1)
    {F : E → ℂ} (ha : TendstoLocallyUniformly (fun i z => f i (D.sample (φ i) z)) F atTop) :
    Continuous F ∧ ∀ x, ‖F x‖ ≤ (2+‖x‖)^d := by
  have ht (z : E) : Tendsto (fun i => f i (D.sample (φ i) z)) atTop (𝓝 (F z)) :=
    (tendstoLocallyUniformlyOn_univ.mpr ha).tendsto_at (Set.mem_univ z)
  refine ⟨Metric.continuous_iff.mpr ?_,fun z =>
    le_of_tendsto (ht z).norm (D.pointwise_bounds h hφ hg hn z)⟩
  intro z ε hε
  obtain ⟨δ,hδ,hb⟩ := D.pullback_control hc h hφ hg hn z (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun w hw => ?_⟩
  rw [dist_comm] at hw ⊢
  exact (le_of_tendsto ((ht z).dist (ht w)) (hb.mono fun i hi => (hi w hw).le)).trans_lt
    (half_lt_self hε)

variable [ProperSpace E]

/-- Scalar compactness on any subsequence of a moving-center blow-down. -/
theorem compactness (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A)
    (hφ : StrictMono φ) (hg : ∀ i, f i ∈ growthSpace A p d)
    (hn : ∀ i w, dist (D.center (φ i)) w ≤ D.scale (φ i) → ‖f i w‖ ≤ 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F : E → ℂ,
      TendstoLocallyUniformly (fun i z => f (ψ i) (D.sample (φ (ψ i)) z)) F atTop ∧
      Continuous F ∧ ∀ x, ‖F x‖ ≤ (2+‖x‖)^d := by
  obtain ⟨ψ,hψ,F,hF⟩ := compactness_of_asymptotic_control
    (Set.univ_nonempty : (Set.univ : Set E).Nonempty) (fun i z => f i (D.sample (φ i) z))
    (fun z _ => ⟨_,D.pointwise_bounds h hφ hg hn z⟩) (by
      intro z _ ε hε
      obtain ⟨δ,hδ,hb⟩ := D.pullback_control hc h hφ hg hn z ε hε
      exact ⟨δ,hδ,hb.mono fun i hi w _ => hi w⟩)
  have ha := tendstoLocallyUniformlyOn_univ.mp hF
  exact ⟨ψ,hψ,F,ha,D.limit_estimates hc h (hφ.comp hψ) (f := f ∘ ψ)
    (fun i => hg (ψ i)) (fun i => hn (ψ i)) ha⟩

/-- A single subsequence and model point work for every normalized family
having a continuous limit. Their choice uses the points and maps alone. -/
theorem moving_points (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A)
    (p : X) (d : ℕ) (hφ : StrictMono φ) {y : ℕ → X}
    (hy : ∀ i, dist (D.center (φ i)) (y i) ≤ D.scale (φ i)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ z : E, ∀ (f : ℕ → X → ℂ) (F : E → ℂ),
      (∀ i, f i ∈ growthSpace A p d) →
      (∀ i w, dist (D.center (φ i)) w ≤ D.scale (φ i) → ‖f i w‖ ≤ 1) →
      TendstoLocallyUniformly (fun i z => f i (D.sample (φ i) z)) F atTop →
      Continuous F → Tendsto (fun i => f (ψ i) (y (ψ i))) atTop (𝓝 (F z)) := by
  obtain ⟨g,hg,he⟩ := D.projections
  let w := fun i => g (φ i) (y i)
  obtain ⟨z,_,ψ,hψ,ht⟩ := (isCompact_closedBall (0 : E) 2).tendsto_subseq (x := w)
    (fun i => Metric.mem_closedBall.mpr (hg _ _ (hy i)))
  refine ⟨ψ,hψ,z,fun f F hf hn ha hF => ?_⟩
  have hsub : TendstoLocallyUniformly
      (fun i z => f (ψ i) (D.sample (φ (ψ i)) z)) F atTop := by
    intro v hv z
    obtain ⟨W,hW,hw⟩ := ha v hv z
    exact ⟨W,hW,hψ.tendsto_atTop.eventually hw⟩
  apply (hsub.tendsto_comp hF.continuousAt ht).congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := hc.normalized h p d (by norm_num : (1:ℝ) ≤ 2) ε hε
  filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually
    (he (min 1 δ) (lt_min zero_lt_one hδ))] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  have h₁ := hi (y (ψ i)) (hy (ψ i))
  have hr := D.pos (φ (ψ i))
  have h₂ := h₁.trans_le (mul_le_of_le_one_right hr.le (min_le_left ..))
  have h₃ := h₁.trans_le (mul_le_mul_of_nonneg_left (min_le_right ..) hr.le)
  refine hb _ _ hr _ (hf (ψ i)) (hn (ψ i)) _ _ ?_ (by linarith [hy (ψ i)]) h₃
  have hh := dist_triangle (D.center (φ (ψ i))) (y (ψ i)) (D.sample (φ (ψ i)) (w (ψ i)))
  rw [dist_comm (y (ψ i))] at hh
  exact hh.trans (by simpa only [mul_two] using! add_le_add (hy (ψ i)) h₂.le)

end BlowDown
end KahlerRigidity.CheegerColding
