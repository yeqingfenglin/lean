import KahlerRigidity.ProperWeightProfile

/-!
# A locally finite family of barriers on an exhaustion

The radius of a band is fixed in the range of the exhaustion. Only
the coefficient of the second potential depends on its local size.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter
open scoped Topology

namespace KahlerRigidity.Richberg.AffineBand

variable {X : Type*} [TopologicalSpace X] {U W : X → ℝ}

def branch (U W : X → ℝ) (a : ℕ → ℝ) (j : ℕ) (x : X) : ℝ :=
  line j (U x) + (3 / (2 * scale j) + a j * W x)

theorem perturb (hu : ∀ t : ℝ, IsCompact {x | U x ≤ t}) (hw : Continuous W) (j : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, U x ≤ (j:ℝ) + 4 →
      scale j * (3 / (2 * scale j) + a * W x) ∈ Icc (5/4:ℝ) 2 := by
  obtain ⟨M,hM⟩ := (hu (j+4)).exists_bound_of_continuousOn hw.continuousOn
  have hs := scale_pos (Nat.cast_nonneg (α:=ℝ) j)
  refine ⟨1 / (4 * (|M|+1) * scale j),by positivity,fun x hx => ?_⟩
  have hh := hM x hx
  rw [Real.norm_eq_abs] at hh
  have hb := abs_le.mp (hh.trans (le_abs_self M))
  constructor <;> field_simp <;> linarith [abs_nonneg M]

theorem finite_bands (hu : Continuous U) :
    LocallyFinite (fun j : ℕ => {x | |U x - (j:ℝ)| ≤ 3}) := by
  intro x
  obtain ⟨N,hN⟩ := exists_nat_gt (U x+4)
  have hn : {y | U y < U x + 1} ∈ 𝓝 x :=
    hu.continuousAt.eventually (gt_mem_nhds (lt_add_one (U x)))
  refine ⟨_,hn,(finite_Iio N).subset ?_⟩
  rintro j ⟨y,hy,hy'⟩
  change |U y - (j:ℝ)| ≤ 3 at hy
  change U y < U x + 1 at hy'
  exact_mod_cast (show (j:ℝ) < N by linarith [(abs_le.mp hy).1])

theorem patches (hu : Continuous U) (hn : ∀ x, 0 ≤ U x)
    (hc : ∀ t : ℝ, IsCompact {x | U x ≤ t}) (hw : Continuous W) :
    ∃ (a : ℕ → ℝ) (A : Patches (fun x => profile (U x)) ℕ),
      (∀ j, 0 < a j) ∧ A.branch = branch U W a := by
  choose a ha hb using perturb hc hw
  have hl (j : ℕ) (x : X) (hx : |U x - (j:ℝ)| < 4) :=
    hb j x (by linarith [(abs_lt.mp hx).2])
  let A : Patches (fun x => profile (U x)) ℕ := {
    support := fun j => {x | |U x - (j:ℝ)| ≤ 3}
    domain := fun j => {x | |U x - (j:ℝ)| < 4}
    scale := fun j => 8 * scale j
    branch := branch U W a
    locallyFinite := finite_bands hu
    closed := fun _ => isClosed_le (hu.sub continuous_const).abs continuous_const
    inside := fun _ _ hx => lt_of_le_of_lt hx (by norm_num : (3:ℝ) < 4)
    isOpen := fun _ => isOpen_lt (hu.sub continuous_const).abs continuous_const
    positive := fun j => mul_pos (by norm_num) (scale_pos (Nat.cast_nonneg _))
    bounded := fun j y hy => upper (Nat.cast_nonneg j) (hn y) (hl j y hy).2
    inactive := fun j y hy hy' => outside (Nat.cast_nonneg j) (hn y) hy
      (le_of_not_ge hy') (hl j y hy).2
    covers := by
      intro x
      let j := ⌊U x⌋₊
      have h₁ : (j:ℝ) ≤ U x := Nat.floor_le (hn x)
      have h₂ : U x < (j:ℝ) + 1 := Nat.lt_floor_add_one _
      have he : |U x - (j:ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
      exact ⟨j,he,inside (Nat.cast_nonneg j) h₁ h₂.le
        (hl j x (he.trans_lt (by norm_num))).1⟩ }
  exact ⟨a,A,ha,rfl⟩

end KahlerRigidity.Richberg.AffineBand
