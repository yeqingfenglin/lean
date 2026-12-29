import CheegerColding.Representatives
import CheegerColding.CalibratedPole
import CheegerColding.TangentLine

/-!
# Lines calibrated by rescaled distance differences on a prescribed tangent
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y T : Type*} [MetricSpace Y] [MetricSpace T] [ProperSpace T]
  {z a : Y} {v u : T} {U : Ultrafilter ℕ}

def TangentAt.poleHeight (A : TangentAt z v) (a : Y) (i : ℕ) (x : Rescaling Y (A.scale i)) :=
  (dist z a - dist x.val a) / (A.scale i).val

omit [ProperSpace T] in
theorem TangentAt.poleHeight_lip (A : TangentAt z v) (a : Y) (i : ℕ)
    (x y : Rescaling Y (A.scale i)) :
    |A.poleHeight a i x - A.poleHeight a i y| ≤ dist x y := by
  rw [poleHeight,poleHeight,← sub_div,abs_div,abs_of_pos (show 0 < (A.scale i).val from (A.scale i).property),
    Rescaling.dist_eq]
  apply div_le_div_of_nonneg_right _ (A.scale i).property.le
  rw [abs_le]
  constructor <;> linarith only [dist_triangle x.val y.val a,dist_triangle y.val x.val a,
    dist_comm x.val y.val]

theorem TangentAt.calibrated_line (A : TangentAt z v) (hU : (U : Filter ℕ) ≤ atTop)
    (hs : HasSegments Y) (ha : InteriorTo a z) :
    ∃ γ : ℝ → T, Isometry γ ∧ γ 0 = v ∧ ∀ t : ℝ,
      ∃ x : ∀ i, Rescaling Y (A.scale i), A.limit.Represents U x (γ t) ∧
        ∀ᶠ i in U, A.poleHeight a i (x i) = t := by
  obtain ⟨R,σ,hR,h₀,hσ,h⟩ := ha.calibrated_segment hs
  let r (i : ℕ) := (A.scale i).val
  let x (s : ℝ) (i : ℕ) : Rescaling Y (A.scale i) := ⟨σ (s * r i)⟩
  have hx₀ (i : ℕ) : x 0 i = ⟨z⟩ := by simp [x,h₀]
  have hr (s : ℝ) : ∀ᶠ i in U, s * r i ∈ Ioo (-R) R := by
    have ht : Tendsto (fun i => s * r i) atTop (𝓝 0) := by simpa [r] using A.vanishes.const_mul s
    exact (ht.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hR) hR)).filter_mono hU
  have hd (s t : ℝ) : ∀ᶠ i in U, dist (x s i) (x t i) = dist s t := by
    filter_upwards [hr s,hr t] with i hi hi'
    change dist (σ (s*r i)) (σ (t*r i)) / r i = _
    have hp : 0 < r i := (A.scale i).property
    rw [h _ hi _ hi',Real.dist_eq,Real.dist_eq,← sub_mul,abs_mul,abs_of_pos hp,
      mul_div_cancel_right₀ _ hp.ne']
  have hrep (s : ℝ) : ∃ y : T, A.limit.Represents U (x s) y := by
    apply A.limit.represents_bounded hU (x s) (by positivity : 0 < dist s 0 + 1)
    filter_upwards [hd s 0] with i hi
    rw [hx₀] at hi
    exact hi.le.trans (le_add_of_nonneg_right zero_le_one)
  choose γ hγ using hrep
  have hi : Isometry γ := Isometry.of_dist_eq fun s t =>
    tendsto_nhds_unique ((hγ s).dist_limit (hγ t) hU) (tendsto_const_nhds.congr' ((hd s t).mono fun _ h => h.symm))
  have hv : γ 0 = v := by
    apply dist_eq_zero.mp
    have ht := (hγ 0).dist_limit (A.limit.represents_base U) hU
    exact tendsto_nhds_unique ht (by simp [hx₀])
  refine ⟨γ,hi,hv,fun t => ⟨x t,hγ t,?_⟩⟩
  filter_upwards [hr t] with i hi
  change (dist z a - dist (σ (t*r i)) a) / r i = t
  rw [hσ _ hi,mul_div_cancel_right₀ _ (A.scale i).property.ne']

end CheegerColding
