import CheegerColding.PoleLimit
import CheegerColding.MaximalFlat
import CheegerColding.PolarizedError

/-!
# The limiting Gram matrix of an accurate distance frame

A three-pole slope inequality survives on the whole tangent. Evaluating
it on the difference of the three projected directions bounds its norm.
The coordinate limits are retained for moving points, for use in charts.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y T : Type*} [MetricSpace Y] [MetricSpace T] [ProperSpace T]
  {z a : Y} {v u : T} {U : Ultrafilter ℕ}
  {j : ℕ} {F : DistanceFrame j Y} {ε : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → T}

omit [ProperSpace T] in
theorem DistanceFrame.Accurate.rescaled (hF : F.Accurate ε z)
    (A : TangentAt z v) (u : T) (a b : Fin j) :
    ∀ᶠ i in atTop,
      let x := A.limit.sample i u
      |A.poleHeight (F.axis a) i x + A.poleHeight (F.axis b) i x -
        F.coeff a b * A.poleHeight (F.pair a b) i x| ≤ ε * dist x (A.limit.sample i v) := by
  obtain ⟨r,hr,h⟩ := hF.2.2
  have ht := (A.limit.dist_tendsto u v).mul A.vanishes
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with i hi
  let x := A.limit.sample i u
  have hp : 0 < (A.scale i).val := (A.scale i).property
  rw [A.limit.base,Rescaling.dist_eq,div_mul_cancel₀ _ hp.ne'] at hi
  have hh := h a b x.val (by rw [dist_comm]; exact hi)
  have he : A.poleHeight (F.axis a) i x + A.poleHeight (F.axis b) i x -
        F.coeff a b * A.poleHeight (F.pair a b) i x =
      (F.relation a b z - F.relation a b x.val) / (A.scale i).val := by
    unfold TangentAt.poleHeight relation poleRelation
    ring
  dsimp only
  rw [he,abs_div,abs_of_pos hp,A.limit.base,Rescaling.dist_eq,← mul_div_assoc]
  rw [dist_comm z] at hh
  exact div_le_div_of_nonneg_right hh hp.le

theorem TangentAt.flat_limit (A : TangentAt z v) (hU : (U : Filter ℕ) ≤ atTop)
    (hs : HasSegments Y) (ht : SplitsLines T) (hf : Isometry f) (h₀ : f 0 = v)
    (hline : ∀ γ : ℝ → T, Isometry γ → γ 0 = f 0 → γ 1 ∈ range f)
    (ha : InteriorTo a z) :
    ∃ d : E, ‖d‖ = 1 ∧ ∀ (u : E) (x : ∀ i, Rescaling Y (A.scale i)),
      A.limit.Represents U x (f u) → Tendsto (fun i => A.poleHeight a i (x i)) U
        (𝓝 (inner ℝ d u)) := by
  obtain ⟨γ,hγ,hv,h⟩ := A.pole_limit hU hs ht ha
  have hh := hv.trans h₀.symm
  obtain ⟨d,hd,he⟩ := ht.direction_on_flat hf hγ hh (hline γ hγ hh)
  refine ⟨d,hd,fun u x hx => ?_⟩
  rw [← he]
  exact h x hx

theorem DistanceFrame.Accurate.directions (hF : F.Accurate ε z)
    (A : TangentAt z v) (hU : (U : Filter ℕ) ≤ atTop)
    (hs : HasSegments Y) (ht : SplitsLines T) (hf : Isometry f) (h₀ : f 0 = v)
    (hline : ∀ γ : ℝ → T, Isometry γ → γ 0 = f 0 → γ 1 ∈ range f) (hε : 0 ≤ ε) :
    ∃ d : Fin j → E, (∀ a, ‖d a‖ = 1) ∧
      (∀ a b, |inner ℝ (d a) (d b) - (if a = b then 1 else 0)| ≤ 2*ε) ∧
      ∀ a (u : E) (x : ∀ i, Rescaling Y (A.scale i)), A.limit.Represents U x (f u) →
        Tendsto (fun i => A.poleHeight (F.axis a) i (x i)) U (𝓝 (inner ℝ (d a) u)) := by
  choose d hd hlim using fun a => A.flat_limit hU hs ht hf h₀ hline (hF.1 a)
  refine ⟨d,hd,?_,hlim⟩
  intro a b
  obtain ⟨w,hw,hw'⟩ := A.flat_limit hU hs ht hf h₀ hline (hF.2.1 a b)
  let c := F.coeff a b
  let u := d a + d b - c • w
  have hx := A.limit.represents_sample U (f u)
  have he := (((hlim a u _ hx).add (hlim b u _ hx)).sub ((hw' u _ hx).const_mul c)).abs
  have he' := ((A.limit.dist_tendsto (f u) v).mono_left hU).const_mul ε
  have h := le_of_tendsto_of_tendsto he he' ((hF.rescaled A (f u) a b).filter_mono hU)
  have hh : |inner ℝ u u| ≤ ε * ‖u‖ := by
    rw [← h₀,hf.dist_eq,dist_zero_right] at h
    have hlin (y) : inner ℝ u y = inner ℝ (d a) y + inner ℝ (d b) y - c * inner ℝ w y := by
      unfold u
      rw [inner_sub_left,inner_add_left,real_inner_smul_left]
    rw [hlin u]
    exact h
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at hh
  have hu : ‖u‖ ≤ 2*(1:ℝ)*(ε/2) := by nlinarith [norm_nonneg u]
  have he₁ := polarized_error zero_le_one (hd a).le (hd b).le hw.le
    (F.nonneg a b) (F.bound a b) (F.square a b) hu
  rw [hd,hd,hw] at he₁
  norm_num at he₁
  linarith only [he₁]

end CheegerColding
