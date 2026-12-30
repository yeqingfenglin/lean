import Applications.MixedLimitFrame
import CheegerColding.FrameLinear
import CheegerColding.DifferenceEnergy

/-!
# Derivatives of harmonic functions near good samples

Subtract the first-order approximation in harmonic coordinates before
applying the interior gradient estimate. The factor of the radius from
differentiability cancels the inverse radius in the estimate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

open Set Filter MeasureTheory PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle InnerProductSpace ENNReal
open CheegerColding CheegerColding.GradientEstimate KahlerRigidity.Liu

namespace KahlerRigidity.CheegerColding.MixedLimit

section Single

variable {m n k : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {x p : X} {u v f h : X → ℝ} {δ : ℝ}

local notation "Iᵣ" => 𝓡 (m+1)


local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "e" => EuclideanSpace.basisFun (Fin k) ℝ

variable [ConnectedSpace X] [ProperSpace X]

theorem derivative_error (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ y z, dist y z = (g.edist y z).toReal)
    (hr : ∀ y w, 0 ≤ D.ricci y w w) {pull : X → E} {u : Fin k → X → ℝ}
    {C : Fin k → Fin k → ℝ} (hu : Frame K p pull δ u C)
    (hs : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ f) (hh : ∀ y, D.laplacian f y = 0)
    (c : Fin k → ℝ) (b : ℝ) {r t : ℝ} (hr' : 0 < r) (ht : 0 ≤ t)
    (hi : ball x r ⊆ ball p 10)
    (hb : ∀ y ∈ ball x r, |b + (f y - ∑ j, c j * u j y)| ≤ t*r)
    (w : TangentSpace Iᵣ x) (hw : g.tangentNorm x w ≤ harmonicLip m) :
    |mvfderiv Iᵣ f x w - ∑ j, g.inner x w (D.gradient (u j) x) * c j| ≤
      Real.sqrt (16*(4*m+24)) * harmonicLip m * t := by
  let F (y : X) := ∑ j, c j * u j y
  let H (y : X) := b + (f y - F y)
  obtain ⟨hF,_,hg,_,hL⟩ := coordinate_sum D hu.smooth hu.compact c Finset.univ
  have hH : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ H := contMDiff_const.add (hs.sub hF)
  have hl (y : X) (hy : y ∈ ball x r) : D.laplacian H y = 0 := by
    unfold H
    rw [D.laplacian_const_add_at ((hs.sub hF) y),D.laplacian_sub hs hF,hh,hL]
    simp [fun j => hu.harmonic j _ (hi hy)]
  have he := harmonic_gradient_estimate D hm hc hd (le_refl (0:ℝ))
    (by intro y v; simpa using hr y v) hr' hH.contMDiffOn hl hb
    (mem_closedBall_self (by positivity : 0 ≤ r / 2))
  have hen : g.tangentNorm x (D.gradient H x) ≤ Real.sqrt (16*(4*m+24)) * t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [gradNorm_sq,mul_pow,Real.sq_sqrt (by positivity)]
    apply he.trans_eq
    field_simp
    ring
  have hid : mvfderiv Iᵣ H x w = mvfderiv Iᵣ f x w -
      ∑ j, g.inner x w (D.gradient (u j) x) * c j := by
    rw [← D.inner_gradient,← D.inner_gradient]
    unfold H
    rw [D.gradient_const_add_at (((hs.sub hF) x).mdifferentiableAt (by simp)),
      gradient_subtract D hs hF,hg,map_sub,sub_apply,map_sum,sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul,smul_apply,smul_eq_mul,g.symm,mul_comm]
  rw [← hid]
  exact (D.abs_mvfderiv_le_gradient_norm H x w).trans
    ((mul_le_mul hen hw (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))

end Single

section Affine

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "e" => EuclideanSpace.basisFun (Fin k) ℝ

private theorem affine_remainder {F : E → ℝ} {B : E →L[ℝ] ℝ} {x : E}
    (hF : HasFDerivAt F B x) {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ z ∈ ball x (2*r),
      |(B x - F x) + (F z - B z)| ≤ t*r/2 := by
  obtain ⟨ρ,hρ,h⟩ := Metric.eventually_nhds_iff_ball.mp
    (hF.isLittleO.bound (by positivity : 0 < t/4))
  let r := min (ρ/2) 1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,min_le_right _ _,fun z hz => ?_⟩
  have hz' := ball_subset_ball (show 2*r ≤ ρ by linarith [min_le_left (ρ/2) (1 : ℝ)]) hz
  have he : ‖F z - F x - B (z-x)‖ ≤ (t/4) * ‖z-x‖ := h z hz'
  rw [Real.norm_eq_abs,map_sub] at he
  rw [show B x - F x + (F z - B z) = F z - F x - (B z - B x) by ring]
  rw [← dist_eq_norm] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (mem_ball.mp hz).le (by positivity)).trans_eq (by ring))

private theorem affine_error (B : E →L[ℝ] ℝ) (z : E) {u : Fin k → ℝ} {δ : ℝ}
    (h : ∀ j, |u j - ⟪z,e j⟫_ℝ| ≤ δ) :
    |B z - ∑ j, B (e j) * u j| ≤ (∑ j, |B (e j)|) * δ := by
  have he : B z = ∑ j, B (e j) * ⟪z,e j⟫_ℝ := by
    calc
      B z = B (∑ j, ⟪e j,z⟫_ℝ • e j) := by rw [(e).sum_repr']
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [map_smul,smul_eq_mul,real_inner_comm,mul_comm]
  rw [he,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun j _ => by
    rw [← mul_sub,abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

end Affine

def UniformApprox {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {Y : Type*}
    {B : Type*} [MetricSpace B] (p : ∀ i, X i) (pull : ∀ i, X i → Y)
    (f : ∀ i, X i → B) (F : Y → B) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ z ∈ ball (p i) 3, dist (f i z) (F (pull i z)) ≤ η

variable {m n k : ℕ} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "H" => EuclideanSpace ℂ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin k) ℝ
variable {L : PointedLimit (0 : EuclideanSpace ℝ (Fin k)) X p} (A : L.BorelInverse)
    (M : ∀ i, RicciModel m 0 (X i))
    (J : ∀ i, letI := (M i).charts
              letI := (M i).smooth
              ParallelComplexStructure (M i).D)

omit [∀ i, BorelSpace (X i)] in
theorem derivative_tendsto (hm : 0 < m)
    {ε : ℕ → ℝ} {u : ∀ i, Fin k → X i → ℝ} {C : ℕ → Fin k → Fin k → ℝ}
    (he : Tendsto ε atTop (𝓝 0))
    (hu : ∀ᶠ i in atTop, letI := (M i).charts
                         letI := (M i).smooth
                         Frame (J i) (p i) (A.pull i) (ε i) (u i) (C i))
    {x : E} (hx : x ∈ ball (0 : E) (1/2)) {y : ∀ i, X i}
    (hy : ∀ᶠ i in atTop, y i ∈ ball (p i) 1 ∧ dist (y i) (L.sample i x) ≤ ε i)
    {f : ∀ i, X i → ℝ} {F : E → ℝ} {B : E →L[ℝ] ℝ} (hF : HasFDerivAt F B x)
    (hf : UniformApprox p A.pull f F)
    (hs : ∀ i, letI := (M i).charts
               letI := (M i).smooth
               ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (f i) ∧ ∀ z, (M i).D.laplacian (f i) z = 0)
    (w : ∀ i, letI := (M i).charts
              TangentSpace (𝓡 (m+1)) (y i))
    (hw : ∀ᶠ i in atTop, letI := (M i).charts
                         letI := (M i).smooth
                         (M i).g.tangentNorm (y i) (w i) ≤ harmonicLip m) :
    Tendsto (fun i => letI := (M i).charts
                      letI := (M i).smooth
                      mvfderiv (𝓡 (m+1)) (f i) (y i) (w i) -
                        ∑ j, (M i).g.inner (y i) (w i) ((M i).D.gradient (u i j) (y i)) * B (e j))
      atTop (𝓝 0) := by
  let _ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) (X i) := fun i => (M i).charts
  let _ : ∀ i, IsManifold (𝓡 (m+1)) ∞ (X i) := fun i => (M i).smooth
  rw [Metric.tendsto_nhds]
  intro a ha
  let c := Real.sqrt (16*(4*(m:ℝ)+24)) * harmonicLip m
  have hc : 0 < c := mul_pos (by positivity) (harmonicLip_pos m)
  let t := a/2/c
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨r,hr,hr',hrem⟩ := affine_remainder hF ht
  let b := ∑ j, |B (e j)|
  have hb : Tendsto (fun i => b * ε i) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul b
  filter_upwards [hu,hy,hw,he.eventually (gt_mem_nhds (by positivity : 0 < r/2)),
    hb.eventually (gt_mem_nhds (by positivity : 0 < t*r/4)),hf (t*r/4) (by positivity),
    A.tracks 1 zero_lt_one (r/2) (by positivity), A.grows.eventually (eventually_ge_atTop 3)]
    with i hui hyi hwi hei hbi hfi htrack hlarge
  let _ := (M i).connected
  let _ := (M i).proper
  have hsub : ball (y i) r ⊆ ball (p i) 3 :=
    ball_subset_ball' (by linarith [mem_ball.mp hyi.1,dist_comm (p i) (y i)])
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt _ (show c*t < a by unfold t; rw [mul_div_cancel₀ _ hc.ne']; linarith)
  refine derivative_error (J i) hm (M i).complete (M i).intrinsic
    (by intro z v; simpa using (M i).ricci z v) hui (hs i).1 (hs i).2
    (fun j => B (e j)) (B x - F x) hr ht.le
    (hsub.trans (ball_subset_ball (by norm_num))) ?_ (w i) hwi
  intro z hz
  have h₁ : z ∈ closedBall (p i) (A.radius i) :=
    closedBall_subset_closedBall hlarge (ball_subset_closedBall (hsub hz))
  have h₂ := htrack z h₁ x (ball_subset_closedBall (ball_subset_ball
    (show (1:ℝ)/2 ≤ 1 by norm_num) hx))
  have hzx : A.pull i z ∈ ball x (2*r) := by
    have hei : ε i < r/2 := hei
    rw [mem_ball]
    linarith [(abs_le.mp h₂).2,mem_ball.mp hz,dist_triangle z (y i) (L.sample i x),hyi.2]
  have h₃ := hrem _ hzx
  have h₄ := hfi z (hsub hz)
  rw [Real.dist_eq] at h₄
  have h₅ := affine_error B (A.pull i z) (u := fun j => u i j z)
    (fun j => hui.close j _ (ball_subset_ball (by norm_num : (3:ℝ) ≤ 10) (hsub hz)))
  have hbi : b * ε i < t*r/4 := hbi
  have h₆ := h₅.trans hbi.le
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₃,abs_le.mp h₄,abs_le.mp h₆]

end KahlerRigidity.CheegerColding.MixedLimit
