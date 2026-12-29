import CheegerColding.ConeTaylor
import CheegerColding.ConeVariation

/-!
# Velocity comparison along a minimizing radius

At a regular time the distance to the mark calibrates the velocity
exactly. Pairing its discrepancy from the gradient of the quadratic
potential with any other regular distance does not increase its norm.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal NNReal

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {o z y : X} {F : X → ℝ} {R ε : ℝ} {γ : ℝ → X}

omit [ConnectedSpace X] in
theorem SmoothSegment.radial_ac (h : SmoothSegment g o z γ)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (y : X) :
    AbsolutelyContinuousOnInterval (fun t => (g.edist y (γ t)).toReal) s 1 := by
  have hl : LipschitzOnWith (Real.toNNReal (dist o z)) (fun t => (g.edist y (γ t)).toReal)
      (uIcc s 1) := by
    rw [uIcc_of_le hs']
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [Real.dist_eq,← hd,← hd,Real.coe_toNNReal _ dist_nonneg]
    have hle := abs_dist_sub_le (γ a) (γ b) y
    have hsub : Icc s 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left hs.le
    rw [dist_comm (γ a) y,dist_comm (γ b) y,h.metric a (hsub ha) b (hsub hb),mul_comm] at hle
    exact hle
  exact hl.absolutelyContinuousOnInterval

theorem SmoothSegment.cone_velocity (h : SmoothSegment g o z γ) {D : LeviCivitaData g}
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hF : TorsionTest D o R ε F)
    (t : ℝ) (ht : t ∈ Ioo 0 1)
    (ho : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) (fun x => (g.edist o x).toReal) (γ t))
    (hy : RegularRay g y (γ t)) :
    let r := fun s => (g.edist y (γ s)).toReal
    (t*deriv r t + radialPair D y F (γ t))^2 ≤ torsionDefect D o R ε F (γ t) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let v := mfderiv 𝓘(ℝ,ℝ) (𝓡 (m+1)) γ t 1
  let w := D.gradient F (γ t)
  let d := dist o z
  let u := fun x => (g.edist o x).toReal
  let a := fun x => (g.edist y x).toReal
  let p := D.gradient u (γ t)
  have hunit (x : X) := D.gradient_norm_le_of_distance_lipschitz (show (0:ℝ) ≤ 1 by norm_num)
    (fun b c => by simpa only [one_mul] using g.abs_toReal_edist_sub_le x b c) (x := γ t)
  have ht' := Ioo_subset_Icc_self ht
  have hcal : HasDerivAt (u ∘ γ) d t := by
    have hl : HasDerivAt (fun s : ℝ => s*d) d t := by
      simpa using (hasDerivAt_id' t).mul_const d
    apply hl.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hst
    change (g.edist o (γ s)).toReal = s * dist o z
    rw [← hd,(h.legs s (Ioo_subset_Icc_self hst)).1]
  have hh : inner ℝ p v = d := by
    change g.inner (γ t) p v = d
    unfold p
    rw [D.inner_gradient]
    exact (h.chain_deriv ht' ho).unique hcal
  have hv := norm_equality_velocity v p (h.speed t ht') (hunit o ho) hh
  have hpair : inner ℝ v w = d * radialPair D o F (γ t) := by
    rw [hv,real_inner_smul_left]
    change d * g.inner (γ t) (D.gradient u (γ t)) w = _
    rw [D.inner_gradient]
    rfl
  have hl := (D.gradient_norm_le_iff a (γ t) zero_le_one).mp (hunit y hy.2) (t • v + w)
  rw [map_add,map_smul,smul_eq_mul,one_mul] at hl
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at hsq
  change (t*deriv (a ∘ γ) t + radialPair D y F (γ t))^2 ≤ _
  rw [(h.chain_deriv ht' hy.2).deriv]
  refine hsq.trans ?_
  change ‖t • v + w‖ ^ 2 ≤ _
  have hsp : ‖v‖ = d := h.speed t ht'
  have he : ‖w‖ ^ 2 = energy D F (γ t) := gradNorm_sq D F (γ t)
  have hp := mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity)
    (show 0 ≤ F (γ t) - (R^2-dist o (γ t)^2)/2 + ε by linarith only [hF.lower (γ t)])
  rw [norm_add_sq_real,real_inner_smul_left,hpair,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hsp,he,
    torsionDefect,(h.legs t ht').1]
  rw [(h.legs t ht').1] at hp
  unfold d
  linarith only [hp]

end CheegerColding