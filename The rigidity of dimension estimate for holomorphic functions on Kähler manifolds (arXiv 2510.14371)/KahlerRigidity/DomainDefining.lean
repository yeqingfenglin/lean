import KahlerRigidity.RichbergBranch

/-!
# A strictly pseudoconvex domain between two prescribed balls

Use a compact extension of the positive part of a defining function.
On the closure of its positive set the extension agrees locally with
the original defining function.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter Metric PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.Richberg

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {f u : X → ℝ} {r : ℝ} {p : X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace Iᵣ

variable [ProperSpace X]

theorem ball_defining_function (hr : 0 < r) (hu : ContMDiff Iᵣ R ∞ u)
    (hv : ∀ x ∈ ball p r, |u x - dist p x ^ 2 / 2| ≤ (1/1000)*r^2)
    (hl : ∀ x ∈ ball p r, ∀ v, g.inner x v v ≤ K.planeTrace u x v) :
    ∃ η : X → ℝ, ContMDiff Iᵣ R ∞ η ∧
      (∀ x ∈ closedBall p (3*r/5), 1/20 ≤ η x) ∧
      ∀ x, 0 < η x → x ∈ ball p r ∧ η x ≤ 1 ∧
        ∀ v, K.planeTrace η x v ≤ -(r^2)⁻¹ * g.inner x v v := by
  have hr' : 0 < r^2 := sq_pos_of_pos hr
  let w := fun x => 1/4 - (r^2)⁻¹ * u x
  obtain ⟨χ,hχ,_,sχ,hχ',eχ,_⟩ := Poincare.Manifold.exists_compact_smooth_cutoff
    (I := Iᵣ) (isCompact_closedBall p (4*r/5)) isOpen_ball
    (closedBall_subset_ball (by linarith : 4*r/5 < r))
  have hw : ContMDiff Iᵣ R ∞ w := contMDiff_const.sub (contMDiff_const.mul hu)
  refine ⟨χ * w,hχ.mul hw,fun x hx => ?_,fun x hx => ?_⟩
  · have hxr : x ∈ ball p r := closedBall_subset_ball (by linarith : 3*r/5 < r) hx
    have hx' := closedBall_subset_closedBall (by linarith : 3*r/5 ≤ 4*r/5) hx
    rw [Pi.mul_apply,(eχ.filter_mono (nhds_le_nhdsSet hx')).self_of_nhds,one_mul]
    have hdx : dist p x ≤ 3*r/5 := by rw [dist_comm]; exact hx
    have hle : u x ≤ (1/5)*r^2 := by
      nlinarith only [(abs_le.mp (hv x hxr)).2, hr',
        pow_le_pow_left₀ dist_nonneg hdx 2]
    unfold w
    have hscale := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr'.le)
    rw [← mul_assoc,mul_comm _ (1/5),mul_assoc,inv_mul_cancel₀ hr'.ne'] at hscale
    linarith only [hscale]
  · rw [Pi.mul_apply] at hx
    have hxp : x ∈ ball p r := sχ (subset_tsupport χ (left_ne_zero_of_mul hx.ne'))
    have hp : 0 < w x := pos_of_mul_pos_right hx (hχ' x).1
    unfold w at hp
    rw [sub_pos,inv_mul_lt_iff₀ hr'] at hp
    have hx' : x ∈ closedBall p (4*r/5) := by
      rw [mem_closedBall,dist_comm]
      by_contra! h
      nlinarith only [(abs_le.mp (hv x hxp)).1,hp,hr',
        pow_le_pow_left₀ (by positivity) h.le 2]
    have hw' : χ * w =ᶠ[𝓝 x] w := by
      filter_upwards [eχ.filter_mono (nhds_le_nhdsSet hx')] with y hy
      simp [hy]
    refine ⟨hxp,?_,fun v => ?_⟩
    · rw [hw'.self_of_nhds]
      have hlow : (-1/1000)*r^2 ≤ u x := by
        linarith only [(abs_le.mp (hv x hxp)).1,sq_nonneg (dist p x)]
      have he := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hr'.le)
      rw [← mul_assoc,mul_comm _ (-1/1000),mul_assoc,inv_mul_cancel₀ hr'.ne'] at he
      unfold w
      linarith only [he]
    · have hconst : SmoothGerm m (fun _ : X => (1/4 : ℝ)) x :=
        Eventually.of_forall fun _ => contMDiffAt_const
      have h₁ : SmoothGerm m (fun z => (r^2)⁻¹ * u z) x :=
        Eventually.of_forall (contMDiff_const.mul hu)
      rw [K.planeTrace_local hw']
      unfold w
      rw [K.planeTrace_sub hconst h₁,planeTrace_constant,planeTrace_scale, zero_sub,neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (hl x hxp v) (by positivity))

end KahlerRigidity.Liu.ParallelComplexStructure
