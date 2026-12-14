import CheegerColding.BusemannLine
import CheegerColding.LimitEmbedding

/-! # Long almost minimizing segments produce a line in the limit -/

noncomputable section
set_option autoImplicit false
open Filter Metric Set
open scoped Topology
namespace CheegerColding

/-- Restrict two minimizing legs to the requested interval, in opposite
directions. The distortion is at most the triangle excess at the origin. -/
theorem two_legs {X : Type*} [MetricSpace X] (hs : HasSegments X) (p a b : X) :
    ∃ u : ℝ → X, u 0 = p ∧
      ∀ s ∈ Icc (-dist p a) (dist p b), ∀ t ∈ Icc (-dist p a) (dist p b),
        |dist (u s) (u t) - dist s t| ≤ excess a b p := by
  obtain ⟨f,hf₀,hf₁,hf⟩ := hs.unit_speed p a
  obtain ⟨g,hg₀,hg₁,hg⟩ := hs.unit_speed p b
  let u (s : ℝ) := if s ≤ 0 then f (-s) else g s
  have hleft (s) (hs : s ∈ Icc (-dist p a) (dist p b)) (hs' : s ≤ 0) :
      -s ∈ Icc 0 (dist p a) := ⟨neg_nonneg.mpr hs',by linarith only [hs.1]⟩
  have hright (s) (hs : s ∈ Icc (-dist p a) (dist p b)) (hs' : ¬s ≤ 0) :
      s ∈ Icc 0 (dist p b) := ⟨(not_le.mp hs').le,hs.2⟩
  have hcross (s t : ℝ) (hs : s ∈ Icc 0 (dist p a)) (ht : t ∈ Icc 0 (dist p b)) :
      |dist (f s) (g t) - (s+t)| ≤ excess a b p := by
    have h₁ := hf s hs 0 ⟨le_rfl,dist_nonneg⟩
    have h₂ := hg 0 ⟨le_rfl,dist_nonneg⟩ t ht
    have h₃ := hf _ ⟨dist_nonneg,le_rfl⟩ s hs
    have h₄ := hg t ht _ ⟨dist_nonneg,le_rfl⟩
    rw [hf₀,Real.dist_eq,sub_zero,abs_of_nonneg hs.1] at h₁
    rw [hg₀,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht.1] at h₂
    rw [hf₁,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.2)] at h₃
    rw [hg₁,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)] at h₄
    have h₅ := excess_nonneg a b p
    unfold excess at h₅ ⊢
    rw [abs_le]
    constructor <;> linarith only [dist_triangle (f s) p (g t),
      dist_triangle4 a (f s) (g t) b, dist_comm a p, dist_comm b p,h₁,h₂,h₃,h₄,h₅]
  refine ⟨u,by simp [u,hf₀],?_⟩
  intro s hs t ht
  unfold u
  split_ifs with h₁ h₂ h₃
  · rw [hf _ (hleft _ hs h₁) _ (hleft _ ht h₂),Real.dist_eq,Real.dist_eq,
      show -s - -t = -(s-t) by ring,abs_neg,sub_self,abs_zero]
    exact excess_nonneg _ _ _
  · rw [Real.dist_eq,abs_of_nonpos (by linarith : s-t ≤ 0),show -(s-t) = -s+t by ring]
    exact hcross _ _ (hleft _ hs h₁) (hright _ ht h₂)
  · rw [dist_comm,Real.dist_eq,abs_of_nonneg (by linarith : 0 ≤ s-t),show s-t = -t+s by ring]
    exact hcross _ _ (hleft _ ht h₃) (hright _ hs h₁)
  · rw [hg _ (hright _ hs h₁) _ (hright _ ht h₃),sub_self,abs_zero]
    exact excess_nonneg _ _ _

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p a b : ∀ i, X i}
  (L : PointedLimit o X p)
include L

/-- A pointed limit of geodesic spaces with arbitrarily long almost
minimizing legs has a complete line through its marked point. -/
theorem PointedLimit.line_of_distant_poles (hs : ∀ i, HasSegments (X i))
    (ha : Tendsto (fun i => dist (a i) (p i)) atTop atTop)
    (hb : Tendsto (fun i => dist (b i) (p i)) atTop atTop)
    (he : Tendsto (fun i => excess (a i) (b i) (p i)) atTop (𝓝 0)) :
    ∃ γ : ℝ → Y, Isometry γ ∧ γ 0 = o := by
  choose u h₀ hu using fun i => two_legs (hs i) (p i) (a i) (b i)
  refine L.isometry_of_configurations 0 u h₀ ?_
  intro s t
  have hmem (r : ℝ) : ∀ᶠ i in atTop, r ∈ Icc (-dist (p i) (a i)) (dist (p i) (b i)) := by
    filter_upwards [ha.eventually (eventually_ge_atTop (-r)),
      hb.eventually (eventually_ge_atTop r)] with i hi hj
    rw [dist_comm (p i) (a i),dist_comm (p i) (b i)]
    exact ⟨by linarith only [hi],hj⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hmem s,hmem t,he.eventually (gt_mem_nhds hε)] with i hsi hti hi
  rw [Real.dist_eq]
  exact (hu i s hsi t hti).trans_lt hi

end CheegerColding
