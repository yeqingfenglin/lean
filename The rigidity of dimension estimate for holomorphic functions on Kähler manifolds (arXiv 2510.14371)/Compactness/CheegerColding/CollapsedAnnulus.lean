import CheegerColding.LargeDensity
import CheegerColding.ProductCone
import CheegerColding.BlowDownBasic

/-!
# An annulus away from the horizontal slice

The horizontal slice has dimension k. A larger dimensional product has
an annulus of high dimension at a definite residual distance from this
slice. This keeps the projected radial lengths comparable.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

variable {k m : ℕ} {Y : Type} [MetricSpace Y] {d : ℝ≥0}

private theorem slice_dimension (p : Model k Y) :
    dimH {x : Model k Y | x.snd = p.snd} ≤ k := by
  let f (a : Flat k) : Model k Y := WithLp.toLp 2 (a,p.snd)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq]
    simp [f]
  have hi : {x : Model k Y | x.snd = p.snd} ⊆ f '' univ := by
    intro x hx
    refine ⟨x.fst,mem_univ _,?_⟩
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (Eq.symm hx)
  refine (dimH_mono hi).trans_eq ?_
  rw [hf.dimH_image,Real.dimH_univ_eq_finrank,finrank_euclideanSpace_fin]

theorem large_residual_annulus (p : Model k Y) (hk : k ≤ m)
    (hd : (m:ℝ) < d) (h : (d:ℝ≥0∞) < dimH (univ : Set (Model k Y))) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧ (d:ℝ≥0∞) <
      dimH {x : Model k Y | a ≤ dist p.snd x.snd ∧ dist p x ≤ R} := by
  let A := {x : Model k Y | x.snd ≠ p.snd}
  have hA : (d:ℝ≥0∞) < dimH A := by
    by_contra! hsmall
    have hh : univ ⊆ {x : Model k Y | x.snd = p.snd} ∪ A := fun x _ => eq_or_ne x.snd p.snd
    apply h.not_ge
    refine (dimH_mono hh).trans ?_
    rw [dimH_union]
    have hkd : (k:ℝ) ≤ d := (Nat.cast_le.mpr hk).trans hd.le
    exact max_le ((slice_dimension p).trans (by exact_mod_cast hkd)) hsmall
  let U (i : ℕ) := {x : Model k Y |
    1/((i:ℝ)+1) ≤ dist p.snd x.snd ∧ dist p x ≤ (i:ℝ)+1}
  have hc : A ⊆ ⋃ i, U i := by
    intro x hx
    have hd' : 0 < dist p.snd x.snd := dist_pos.mpr (Ne.symm hx)
    obtain ⟨i,hi,hj⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hd')).and ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
        (eventually_ge_atTop (dist p x)))).exists
    exact mem_iUnion.mpr ⟨i,hi.le,hj.trans (lt_add_one _).le⟩
  obtain ⟨i,hi⟩ := large_piece_of_cover hA hc
  exact ⟨1/((i:ℝ)+1),(i:ℝ)+1,by positivity,by positivity,
    hi.trans_le (dimH_mono inter_subset_right)⟩

end CheegerColding.BlowDown
