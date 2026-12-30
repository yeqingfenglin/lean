import CheegerColding.CollapsedLimits
import CheegerColding.CollapsedLine
import CheegerColding.CollapsedAnnulus
import CheegerColding.ProductBlowup
import CheegerColding.RichBlowup

/-!
# Increasing the Euclidean factor without losing the dimension bound

The quantitative extension condition at stage i uses length (i+1)².
Take its test scale to be the blow-up scale divided by i+1. After
rescaling the distance to the segment is at most 1/(i+1), while the
available length on the far side is at least i+1.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

variable {m k : ℕ} {X : Type*} [MetricSpace X] {p : X} {Y T : Type}
    [MetricSpace Y] [MetricSpace T] {o : Model k Y}

/-- Add the new line to the Euclidean factor. -/
private def joinLine (k : ℕ) (e : T ≃ᵢ WithLp 2 (ℝ × Y)) : Model k T ≃ᵢ Model (k+1) Y where
  toFun z := WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons (e z.snd).fst (fun j => z.fst j)),
    (e z.snd).snd)
  invFun z := WithLp.toLp 2 (WithLp.toLp 2 (fun j => z.fst j.succ),
    e.symm (WithLp.toLp 2 (z.fst 0,z.snd)))
  left_inv z := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · ext j
      simp
    · simp
      exact e.symm_apply_apply _
  right_inv z := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · ext j
      cases j using Fin.cases <;> simp
    · simp
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro a b
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq,prod_dist_sq a b,
      ← e.dist_eq a.snd b.snd, prod_dist_sq (e a.snd), EuclideanSpace.dist_sq_eq,
      EuclideanSpace.dist_sq_eq a.fst, Fin.sum_univ_succ]
    simp
    ring

variable [ProperSpace Y]

theorem MovingLimit.increase_of_extensions (h : MovingLimit p o)
    (M : RicciModel m 0 X) (hm : 0 < m)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) {d : ℝ≥0} (hd : (m:ℝ) < d)
    (hext : ∀ L : ℝ, 0 < L → ∃ (A : Set (Model k Y)) (t : ℝ),
      0 < t ∧ (d:ℝ≥0∞) < dimH A ∧
      A ⊆ {x | a ≤ dist o.snd x.snd ∧ dist o x ≤ R} ∧
      ∀ x ∈ A, ∀ r ∈ Ioo (0:ℝ) t, ∃ y z : Model k Y,
        dist x y ≤ r ∧ dist o y + dist y z = dist o z ∧ L*r ≤ dist y z) :
    ∃ (W : Type) (_ : MetricSpace W) (_ : ProperSpace W) (w : Model (k+1) W),
      MovingLimit p w ∧ (m:ℝ≥0∞) < dimH (univ : Set (Model (k+1) W)) := by
  let _ : ProperSpace (Model k Y) := proper_product
  let b (i : ℕ) := (i:ℝ)+1
  have hb (i : ℕ) : 1 ≤ b i := by simp [b]
  have hb' (i : ℕ) : 0 < b i := zero_lt_one.trans_le (hb i)
  choose A t ht hA hsub hE using fun i : ℕ => hext ((b i)^2) (sq_pos_of_pos (hb' i))
  let δ (i : ℕ) := min (t i) (min (1/b i) (min (a/2) (a/b i)))
  have hδ (i : ℕ) : 0 < δ i := lt_min (ht i) (lt_min (one_div_pos.mpr (hb' i))
    (lt_min (half_pos ha) (div_pos ha (hb' i))))
  obtain ⟨q,r,hq,hr,H⟩ := rich_blowup A hd hA δ hδ
  have hsmall (i : ℕ) : (r i).val ≤ 1/b i ∧ (r i).val ≤ a/2 ∧ (r i).val ≤ a/b i := by
    simpa only [δ,le_min_iff] using ((hr i).le.trans (min_le_right _ _))
  have hr' (i : ℕ) : (r i).val ≤ 1 :=
    (hsmall i).1.trans (div_le_self zero_le_one (hb i))
  have hzero : Tendsto (fun i => (r i).val) atTop (𝓝 0) :=
    squeeze_zero (fun i => (r i).property.le) (fun i => (hsmall i).1)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,Z,dZ,hZ,z,hφ,⟨L⟩,⟨P⟩⟩ := h.product_blowup M q r hr' hzero
  let _ : MetricSpace Z := dZ
  let _ : ProperSpace Z := hZ
  let _ : ProperSpace (Model k Z) := proper_product
  let v := WithLp.toLp 2 ((0 : Flat k),z)
  have hp : MovingLimit p v := h.of_rescalings (s:=r ∘ φ) (q:=q ∘ φ) P
  have hdim : (m:ℝ≥0∞) < dimH (univ : Set (Model k Z)) := H φ hφ _ v P
  obtain ⟨B,dB,N,c,⟨F⟩⟩ := h.ricci_limit M
  let _ : ∀ i, MetricSpace (B i) := dB
  have hs := (F.hasSegments fun i => (N i).hasSegments).factor
    (IsometryEquiv.refl (Model k Y)) (0 : Flat k)
  have hreach (i : ℕ) : ∃ y z' : Model k Y, dist (q i) y ≤ (r i).val / b i ∧
      dist o y + dist y z' = dist o z' ∧ b i * (r i).val ≤ dist y z' := by
    have hlt := (div_le_self (r i).property.le (hb i)).trans_lt
      ((hr i).trans_le (min_le_left _ _))
    obtain ⟨y,z',hy,he,hl⟩ := hE i _ (hq i) _
      ⟨div_pos (r i).property (hb' i),hlt⟩
    refine ⟨y,z',hy,he,?_⟩
    exact le_trans (le_of_eq (by field_simp [(hb' i).ne'])) hl
  obtain ⟨γ,hγ,h₀⟩ := line_in_residual (p:=o) (q:=q) (r:=r) hs ha hR
    (fun i => ⟨hr' i,(hsmall i).2⟩) (fun i => (hsub i (hq i)).1)
    (fun i => (hsub i (hq i)).2) hreach hφ L
  obtain ⟨W,dW,hW,_,e,_⟩ := splitsResidualLines M hm p k Z z hp γ hγ h₀
  let _ : MetricSpace W := dW
  let E := joinLine k e
  exact ⟨W,dW,hW,E v,hp.isometry E rfl,hdim.trans_eq E.dimH_univ⟩

end CheegerColding.BlowDown
