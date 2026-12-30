import KahlerRigidity.GrowthReconstruction
import KahlerRigidity.GrowthSeparation

/-!
# Proper maps from functions of bounded growth

At a distant point the separating function is small on the fixed
sampling set by the gradient estimate. Reconstruction therefore forces
some coordinate to be at least a fixed multiple of the distance.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Metric Filter Real
open scoped Topology Manifold

namespace KahlerRigidity.Liu.GrowthApproximation
open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X] [ProperSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ}


omit [ProperSpace X] in
theorem GrowthSeparation.small_samples (h : GrowthSeparation A p d)
    (hg : UniformGradient A) :
    ∃ C R₀ : ℝ, 0 < C ∧ ∀ x : X, R₀ ≤ dist p x →
      ∃ f ∈ growthSpace A p d, dist p x ≤ C * ‖f x‖ ∧
        ∀ z, dist p z ≤ 1 → ‖f z‖ ≤ 1 := by
  obtain ⟨B,a,R,hB,ha,hsep⟩ := h
  obtain ⟨L,hL,hg⟩ := hg
  let C := 2*L*B
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C/a,max 2 R,by positivity,fun x hx => ?_⟩
  have hx₂ : 2 ≤ dist p x := le_of_max_le_left hx
  have hx₀ : 0 < dist p x := by linarith only [hx₂]
  obtain ⟨f,hf,hfp,hfx,hb⟩ := hsep x (le_of_max_le_right hx)
  let c := dist p x / C
  have hc : 0 < c := div_pos hx₀ hC
  refine ⟨(c : ℂ) • f, (growthSpace A p d).smul_mem _ hf,?_,fun z hz => ?_⟩
  · rw [Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    calc
      _ = C/a * (c*a) := by unfold c; field_simp
      _ ≤ _ := by gcongr
  · have hgrad := hg p f (mem_growthSpace.mp hf).1 (dist p x/2) B (by positivity) hB
      (fun y hy => hb y (by linarith only [hy])) p z
      (by rw [dist_self]; positivity) (by linarith only [hx₂,hz])
    rw [hfp,dist_zero_left] at hgrad
    rw [Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    calc
      _ ≤ c * (L * B * (dist p z / (dist p x / 2))) := by gcongr
      _ = dist p z := by unfold c C; field_simp
      _ ≤ _ := hz

omit [ProperSpace X] in
theorem GrowthSeparation.distance_le (h : GrowthSeparation A p d)
    (hg : UniformGradient A) {k : ℕ} {z : Fin k → X} {F : X → Fin k → ℂ}
    (hz : ∀ j, dist p (z j) ≤ 1)
    (hr : ∀ f ∈ growthSpace A p d, ∀ x, f x = ∑ j, f (z j) * F x j) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ x, dist p x ≤ max R (C * ‖F x‖) := by
  obtain ⟨C,R,hC,h₁⟩ := h.small_samples hg
  refine ⟨C*k,R,by positivity,fun x => ?_⟩
  rcases le_total (dist p x) R with hx|hx
  · exact le_max_of_le_left hx
  obtain ⟨f,hf,hfx,hz'⟩ := h₁ x hx
  refine le_max_of_le_right (hfx.trans ?_)
  rw [hr f hf x,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin k, ‖F x‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hz' _ (hz j))).trans
        (norm_le_pi_norm (F x) j)
    _ = _ := by simp

theorem proper_of_distance_le {k : ℕ} {F : X → Fin k → ℂ} (hc : Continuous F)
    {C R : ℝ} (hC : 0 ≤ C) (hF : ∀ x, dist p x ≤ max R (C * ‖F x‖)) :
    IsProperMap F := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hc,fun s hs => ?_⟩
  obtain ⟨M,hM⟩ := hs.isBounded.exists_norm_le
  apply (isCompact_closedBall p (max R (C * M))).of_isClosed_subset (hs.isClosed.preimage hc)
  intro x hx
  rw [mem_closedBall,dist_comm]
  exact (hF x).trans (max_le_max le_rfl (mul_le_mul_of_nonneg_left (hM _ hx) hC))

theorem GrowthSeparation.proper (h : GrowthSeparation A p d)
    (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A)
    (hc : ∀ f ∈ A, Continuous f) :
    ∃ (k : ℕ) (F : X → Fin k → ℂ), (∀ j, (fun x => F x j) ∈ growthSpace A p d) ∧
      IsProperMap F ∧ ∃ C R : ℝ, 0 ≤ C ∧ ∀ x, dist p x ≤ max R (C * ‖F x‖) := by
  obtain ⟨k,z,F,hz,hF,hr⟩ := reconstruction hg ht hc p d
  obtain ⟨C,R,hC,hb⟩ := h.distance_le hg hz hr
  have hcont : Continuous F := continuous_pi fun j => hc _ (mem_growthSpace.mp (hF j)).1
  exact ⟨k,F,hF,proper_of_distance_le hcont hC hb,C,R,hC,hb⟩

variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

theorem proper_holomorphic (h : ScaleSeparation (holomorphicAlgebra n) p d)
    (hg : UniformGradient (holomorphicAlgebra n (X := X)))
    (ht : ∀ x : X, ThreeCircle x (holomorphicAlgebra n)) :
    ∃ (k : ℕ) (F : X → Fin k → ℂ), (∀ j, (fun x => F x j) ∈ O n p d) ∧
      IsProperMap F ∧ ∃ C R : ℝ, 0 ≤ C ∧ ∀ x, dist p x ≤ max R (C * ‖F x‖) := by
  obtain ⟨P,hP⟩ := holomorphic_approximation hg ht p d
  exact (h.project hP).proper hg ht (fun _ hf => MDifferentiable.continuous hf)

end KahlerRigidity.Liu.GrowthApproximation
