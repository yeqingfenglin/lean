import CheegerColding.DenseTangents
import CheegerColding.LocalFlat
import CheegerColding.FlatPatterns

/-!
# Detecting a finite flat at moved centers of a blow-up
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {x : Y} {k j : ℕ}
  {T : Type} [MetricSpace T] {v : T} {R a ε : ℝ}

theorem approximate_flat_after_scale {r : Ioi (0:ℝ)} (ha : 0 < a) (hε : 0 < ε)
    (f : EuclideanSpace ℝ (Fin k) → Rescaling Y r)
    (hd : dist (⟨x⟩ : Rescaling Y r) (f 0) ≤ ε*a/3)
    (hf : ∀ u ∈ closedBall 0 R, ∀ w ∈ closedBall 0 R,
      |dist (f u) (f w) - dist u w * a| ≤ ε*a/3) :
    FlatApprox k (⟨x⟩ : Rescaling Y ⟨a*r.val,mul_pos ha r.property⟩) R ε := by
  classical
  let g (u) := if u = 0 then (⟨x⟩ : Rescaling Y r) else f u
  have h (u) : dist (g u) (f u) ≤ ε*a/3 := by
    by_cases hu : u = 0
    · simpa [g,hu] using hd
    · rw [show g u = f u from if_neg hu,dist_self]
      positivity
  refine ⟨fun u => ⟨(g u).val⟩,by simp [g],?_⟩
  intro u hu w hw
  have he : dist (g u).val (g w).val / (a*r.val) = dist (g u) (g w) / a := by
    rw [Rescaling.dist_eq]
    ring
  rw [Rescaling.dist_eq,he,show dist (g u) (g w) / a - dist u w =
    (dist (g u) (g w) - dist u w * a) / a from by rw [sub_div,mul_div_cancel_right₀ _ ha.ne'],
    abs_div,abs_of_pos ha,div_le_iff₀ ha]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hf u hu w hw),h u,h w,
    dist_triangle4 (g u) (f u) (f w) (g w),dist_triangle4 (f u) (g u) (g w) (f w),
    dist_comm (f w) (g w),dist_comm (f u) (g u)]

theorem DenseInTangents.no_local_flat (h : DenseInTangents (flatBad k j Y) x)
    (A : TangentAt x v) : ¬HasLocalFlat k T := by
  intro hl
  let R := (j:ℝ)+1
  have hR : 0 < R := by unfold R; positivity
  let ε := 1/R
  have hε : 0 < ε := one_div_pos.mpr hR
  obtain ⟨a,ha,f,hf⟩ := hl R hR
  let B := R*a + dist (f 0) v
  have hb : 0 < B := add_pos_of_pos_of_nonneg (mul_pos hR ha) dist_nonneg
  have hfB (u) (hu : u ∈ closedBall 0 R) : f u ∈ closedBall v B := by
    apply mem_closedBall.mpr
    apply (dist_triangle _ (f 0) _).trans
    rw [hf _ hu _ (mem_closedBall_self hR.le)]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (mem_closedBall.mp hu) ha.le) _
  have ht : Tendsto (fun i => a * (A.scale i).val) atTop (𝓝 0) :=
    by simpa using A.vanishes.const_mul a
  have hp : 0 < ε*a/3 := by positivity
  obtain ⟨i,⟨y,hy,hd⟩,hs,hi⟩ := ((h T v A (f 0) _ hp).and
    ((ht.eventually (gt_mem_nhds hε)).and (A.limit.distortion B hb _ hp))).exists
  refine hy ⟨a*(A.scale i).val,mul_pos ha (A.scale i).property⟩ hs.le
    (approximate_flat_after_scale ha hε (A.limit.sample i ∘ f) hd ?_)
  intro u hu w hw
  simpa only [hf u hu w hw,Function.comp_apply] using hi _ (hfB _ hu) _ (hfB _ hw)

end CheegerColding