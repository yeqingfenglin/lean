import Applications.MixedLimitGradient
import KahlerRigidity.CheegerColding.MovingCenter

/-!
# From sampled convergence to uniform convergence on source balls

Local uniform bounds on the sampled functions control the supremum on
the whole unit ball by the gradient estimate and three-circle growth.
No normalization hypothesis on the source functions is required.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

open Set Filter MeasureTheory PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle InnerProductSpace ENNReal
open CheegerColding CheegerColding.GradientEstimate KahlerRigidity.Liu

namespace KahlerRigidity.CheegerColding.MixedLimit

variable {k d : ℕ} {X : Type*} [MetricSpace X] [ProperSpace X]
    {A : Subalgebra ℂ (X → ℂ)} {p : X}


private theorem gradient_from_net (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A)
    (p : X) (d : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧
      ∀ (q : X) (r : ℝ), 0 < r → ∀ f ∈ growthSpace A p d, Continuous f →
        (∀ x, dist q x ≤ r → ∃ z, dist x z / r ≤ δ ∧ ‖f z‖ ≤ M) →
        ∀ y z, dist y q / r ≤ 3 → dist y z / r ≤ 1 →
          dist (f y) (f z) ≤ C * (dist y z / r) := by
  obtain ⟨B,hB,hg⟩ := hg
  let K := B * 8^d
  have hK : 0 < K := by unfold K; positivity
  let δ := min 1 ((1/2)/K)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hδ'' : K*δ ≤ 1/2 := (le_div_iff₀' hK).mp (min_le_right _ _)
  refine ⟨δ,K*(2*(M+1)),hδ,hδ',by positivity,fun q r hr f hf hc hn => ?_⟩
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall q r).exists_isMaxOn
    (nonempty_closedBall.mpr hr.le) hc.norm.continuousOn
  let N := ‖f x‖+1
  have hN : 0 < N := by unfold N; positivity
  have hu (y : X) (hy : dist q y ≤ r) : ‖f y‖ ≤ N :=
    (hmax (mem_closedBall.mpr ((dist_comm y q).le.trans hy))).trans (lt_add_one _).le
  rw [growthSpace_center_eq A p q] at hf
  have hbig (y : X) (hy : dist q y ≤ 2*(4*r)) : ‖f y‖ ≤ N*8^d :=
    (ht q).rescale hf hr hN hu (by norm_num) (by linarith)
  have hL (y z : X) (hy : dist y q / r ≤ 3) (hz : dist y z / r ≤ 1) :
      dist (f y) (f z) ≤ K*N*(dist y z / r) := by
    have hy' := (div_le_iff₀ hr).mp hy
    have hz' := (div_le_iff₀ hr).mp hz
    apply (hg q f hf.1 (4*r) (N*8^d) (by positivity) (by positivity) hbig y z
      (by linarith [dist_comm q y]) (by linarith [dist_triangle q y z,dist_comm q y])).trans
    rw [show B*(N*8^d) = K*N by unfold K; ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left dist_nonneg hr (by linarith))
      (by positivity)
  obtain ⟨z,hz,hz'⟩ := hn x ((dist_comm q x).le.trans (mem_closedBall.mp hx))
  have hl := hL x z ((div_le_iff₀ hr).mpr (by linarith [mem_closedBall.mp hx])) (hz.trans hδ')
  have hl' : dist (f x) (f z) ≤ N*(1/2) := by
    calc
      _ ≤ K*N*δ := hl.trans (mul_le_mul_of_nonneg_left hz (by positivity))
      _ = N*(K*δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hδ'' hN.le
  have hN' : N ≤ 2*(M+1) := by
    unfold N at *
    linarith [norm_le_norm_add_const_of_dist_le hl']
  intro y z hy hz
  exact (hL y z hy hz).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hN' hK.le) (by positivity))

variable {Y : ℕ → Type*} [∀ i, MetricSpace (Y i)] [∀ i, MeasurableSpace (Y i)]
    {q : ∀ i, Y i} {L : PointedLimit (0 : EuclideanSpace ℝ (Fin k)) Y q} (a : L.BorelInverse)

theorem pull_close {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ i in atTop, ∀ y ∈ closedBall (q i) 3, a.pull i y ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 4 ∧
      dist y (L.sample i (a.pull i y)) ≤ δ := by
  filter_upwards [a.tracks 4 (by norm_num) δ hδ,a.grows.eventually (eventually_ge_atTop 3)]
    with i hi hR
  intro y hy
  have h := hi y (closedBall_subset_closedBall hR hy)
  have h₁ := h 0 (mem_closedBall_self (by norm_num))
  rw [L.base i] at h₁
  have h₂ : a.pull i y ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 4 := mem_closedBall.mpr
    (by linarith [(abs_le.mp h₁).2,mem_closedBall.mp hy])
  refine ⟨h₂,?_⟩
  simpa only [dist_self,zero_sub,abs_neg,abs_of_nonneg dist_nonneg] using h _ h₂

theorem sampled_convergence (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A)
    (e : ∀ i, X ≃ Y i) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (he : ∀ i x y, dist (e i x) (e i y) = dist x y / r i)
    {f : ℕ → X → ℂ} {F : EuclideanSpace ℝ (Fin k) → ℂ} (hf : ∀ i, f i ∈ growthSpace A p d)
    (hc : ∀ i, Continuous (f i)) (hF : Continuous F)
    (ha : TendstoLocallyUniformly (fun i z => f i ((e i).symm (L.sample i z))) F atTop) :
    UniformApprox q a.pull (fun i => f i ∘ (e i).symm) F := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin k)) 4
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨z₀,_,hz₀⟩ := hK.exists_isMaxOn (nonempty_closedBall.mpr (by norm_num))
    hF.norm.continuousOn
  let N := ‖F z₀‖ + 1
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨δ,C,hδ,hδ',hC,hg'⟩ := gradient_from_net hg ht p d hN
  have ha' := tendstoLocallyUniformly_iff_forall_isCompact.mp ha _ hK
  have he' (i) (x y : Y i) : dist ((e i).symm x) ((e i).symm y) / r i = dist x y := by
    rw [← he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  intro η hη
  let t := min δ ((η/2)/C)
  have ht₀ : 0 < t := by unfold t; positivity
  have ht₁ : t ≤ δ := min_le_left _ _
  have ht₂ : C*t ≤ η/2 := (le_div_iff₀' hC).mp (min_le_right _ _)
  filter_upwards [pull_close a ht₀ (ht₁.trans hδ'),
    Metric.tendstoUniformlyOn_iff.mp ha' (min 1 (η/2)) (by positivity)] with i hi hu
  have hnet (x : X) (hx : dist ((e i).symm (q i)) x ≤ r i) :
      ∃ z, dist x z / r i ≤ δ ∧ ‖f i z‖ ≤ N := by
    have hx' : e i x ∈ closedBall (q i) 3 := by
      rw [mem_closedBall,dist_comm,← he',Equiv.symm_apply_apply]
      exact ((div_le_one (hr i)).mpr hx).trans (by norm_num)
    obtain ⟨ha₁,ha₂⟩ := hi _ hx'
    let z := a.pull i (e i x)
    refine ⟨(e i).symm (L.sample i z),?_,?_⟩
    · rw [← he,Equiv.apply_symm_apply]
      exact ha₂.trans ht₁
    · have hl : dist (F z) (f i ((e i).symm (L.sample i z))) ≤ 1 :=
        (hu z ha₁).le.trans (min_le_left _ _)
      rw [dist_comm] at hl
      exact (norm_le_norm_add_const_of_dist_le hl).trans (add_le_add (hz₀ ha₁) le_rfl)
  intro y hy
  obtain ⟨h₁,h₂⟩ := hi y (ball_subset_closedBall hy)
  let z := a.pull i y
  have he₁ : dist ((e i).symm y) ((e i).symm (q i)) / r i ≤ 3 :=
    (he' _ _ _).le.trans (mem_ball.mp hy).le
  have he₂ : dist ((e i).symm y) ((e i).symm (L.sample i z)) / r i ≤ t :=
    (he' _ _ _).le.trans h₂
  have h₃ := hg' _ _ (hr i) _ (hf i) (hc i) hnet _ _ he₁ (he₂.trans (ht₁.trans hδ'))
  have h₄ : dist (F z) (f i ((e i).symm (L.sample i z))) ≤ η/2 :=
    (hu z h₁).le.trans (min_le_right _ _)
  rw [dist_comm] at h₄
  exact (dist_triangle _ _ _).trans ((add_le_add
    (h₃.trans ((mul_le_mul_of_nonneg_left he₂ hC.le).trans ht₂)) h₄).trans_eq (add_halves _))

end KahlerRigidity.CheegerColding.MixedLimit
