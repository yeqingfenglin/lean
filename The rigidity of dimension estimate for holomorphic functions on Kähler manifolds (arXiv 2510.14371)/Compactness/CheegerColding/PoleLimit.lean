import CheegerColding.PoleLine
import CheegerColding.FlatProjection

/-!
# The differential of a distance function on every tangent at an interior point

Along one ultrafilter the limiting difference quotient is the Busemann
coordinate of the calibrated line. The limit holds on all moving points
representing a given point of the tangent.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y T : Type*} [MetricSpace Y] [MetricSpace T] [ProperSpace T]
  {z a : Y} {v u : T} {U : Ultrafilter ℕ}

omit [ProperSpace T] in
theorem SplitsLines.calibration_unique (h : SplitsLines T) {γ : ℝ → T}
    (hγ : Isometry γ) {b : ℝ} (hb : ∀ t : ℝ, |b-t| ≤ dist u (γ t)) :
    b = busemann γ u := by
  by_contra hn
  let t := (dist u (γ 0)^2 + 1) / (2 * (busemann γ u - b))
  have he : t * (2 * (busemann γ u - b)) = dist u (γ 0)^2 + 1 :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Ne.symm hn)))
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hb t) 2
  rw [sq_abs,h.line_formula hγ u t] at hh
  linarith only [he,hh,sq_nonneg b]

theorem TangentAt.pole_limit (A : TangentAt z v) (hU : (U : Filter ℕ) ≤ atTop)
    (hs : HasSegments Y) (ht : SplitsLines T) (ha : InteriorTo a z) :
    ∃ γ : ℝ → T, Isometry γ ∧ γ 0 = v ∧
      ∀ {u : T} (x : ∀ i, Rescaling Y (A.scale i)), A.limit.Represents U x u →
        Tendsto (fun i => A.poleHeight a i (x i)) U (𝓝 (busemann γ u)) := by
  obtain ⟨γ,hγ,h₀,h⟩ := A.calibrated_line hU hs ha
  refine ⟨γ,hγ,h₀,?_⟩
  intro u x hx
  let f (i : ℕ) := A.poleHeight a i (x i)
  have hb : ∀ᶠ i in U, f i ∈ closedBall 0 (dist u v + 1) := by
    filter_upwards [(hx.dist_limit (A.limit.represents_base U) hU).eventually
      (gt_mem_nhds (lt_add_one _))] with i hi
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    have hh := A.poleHeight_lip a i (x i) ⟨z⟩
    have he : A.poleHeight a i ⟨z⟩ = 0 := by simp [poleHeight]
    rw [he,sub_zero] at hh
    exact hh.trans hi.le
  obtain ⟨b,_,hb'⟩ := (isCompact_closedBall 0 (dist u v+1)).ultrafilter_le_nhds' (U.map f) hb
  have hf : Tendsto f U (𝓝 b) := hb'
  have he : b = busemann γ u := by
    apply ht.calibration_unique hγ
    intro t
    obtain ⟨y,hy,hy'⟩ := h t
    have hy'' : Tendsto (fun i => A.poleHeight a i (y i)) U (𝓝 t) :=
      tendsto_const_nhds.congr' (hy'.mono fun _ he => he.symm)
    exact le_of_tendsto_of_tendsto (hf.sub hy'').abs (hx.dist_limit hy hU)
      (Eventually.of_forall fun i => A.poleHeight_lip a i (x i) (y i))
  exact he ▸ hf

end CheegerColding
