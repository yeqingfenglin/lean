import KahlerRigidity.CheegerColding.Iterated
import KahlerRigidity.CheegerColding.MovingLimit
import KahlerRigidity.CheegerColding.ProductPacking
import KahlerRigidity.CheegerColding.Segment

/-!
# Obtaining a Euclidean limit by iterating one-line splitting

Start with the proper limit at infinity. Maximize the number of Euclidean
factors among models obtained with controlled center drift. A nontrivial
remaining factor contains a segment, hence a tangent containing a line.
The metric splitting theorem on this factor would increase the Euclidean
dimension, contrary to maximality. No regular-set theorem is used here.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open MeasureTheory Metric

abbrev Flat (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev Model (k : ℕ) (Y : Type) := WithLp 2 (Flat k × Y)

variable {X : Type*} [MetricSpace X] {p : X}
  {T Y : Type} [MetricSpace T] [MetricSpace Y]

private def zeroFactor (Y : Type) [MetricSpace Y] : Y ≃ᵢ Model 0 Y where
  toFun y := WithLp.toLp 2 (0,y)
  invFun z := z.snd
  left_inv _ := rfl
  right_inv z := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (Subsingleton.elim _ _) rfl
  isometry_toFun := prod_slice_isometry _

private def removePoint (k : ℕ) (y : Y) [Subsingleton Y] : Model k Y ≃ᵢ Flat k where
  toFun z := z.fst
  invFun x := WithLp.toLp 2 (x,y)
  left_inv z := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro a b
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, prod_dist_sq a b,Subsingleton.elim a.snd b.snd]
    simp

/-- Move a split real line into the Euclidean coordinates. -/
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

private theorem joinLine_origin (k : ℕ) {o : T} {y : Y}
    (e : T ≃ᵢ WithLp 2 (ℝ × Y)) (he : e o = WithLp.toLp 2 (0,y)) :
    joinLine k e (WithLp.toLp 2 (0,o)) = WithLp.toLp 2 (0,y) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · ext j
    cases j using Fin.cases <;> simp [joinLine,he]
  · simp [joinLine,he]

/-- Only splitting of a residual line in a Euclidean product limit is
needed. The isometry of the residual factor is pointed at the line origin. -/
def SplitsResidualLines (p : X) : Prop :=
  ∀ (k : ℕ) (T : Type) [MetricSpace T] [ProperSpace T] (o : T),
    MovingLimit p (WithLp.toLp 2 ((0 : Flat k), o)) →
    ∀ l : ℝ → T, Isometry l → l 0 = o →
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y)
        (e : T ≃ᵢ WithLp 2 (ℝ × Y)), e o = WithLp.toLp 2 (0,y)

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- The metric Euclidean model needed for the dimension estimate. -/
theorem euclidean_of_splitting (p : X) (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (hseg : HasSegments X) (hsplit : SplitsResidualLines p) :
    ∃ k : ℕ, MovingLimit p (0 : Flat k) := by
  classical
  let P (k : ℕ) := ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
    MovingLimit p (WithLp.toLp 2 ((0 : Flat k),y))
  have h0 : P 0 := by
    obtain ⟨Z,m,proper,o,ho⟩ := exists_atInfinity bg hf hpos p
    exact ⟨Z,m,proper,o,ho.moving.isometry (zeroFactor Z) rfl⟩
  have bound (k : ℕ) (hk : P k) : k ≤ 2*n := by
    obtain ⟨Y,m,proper,y,hy⟩ := hk
    obtain ⟨D⟩ := hy.blowDown
    exact D.product_dimension_le bg hf hpos
  let k := Nat.findGreatest P (2*n)
  have hk : P k := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨Y,m,proper,y,hy⟩ := hk
  rcases subsingleton_or_nontrivial Y with hY|hY
  · exact ⟨k,hy.isometry (removePoint k y) rfl⟩
  obtain ⟨D⟩ := hy.blowDown
  obtain ⟨γ,a,ha,hγ⟩ := D.factor_segment hseg
  obtain ⟨T,m',proper',o,ht,l,hl,hl₀⟩ := tangent_with_line bg hf hpos D γ ha hγ
  have hu := hy.tangent (ht.euclidean_prod k)
  obtain ⟨W,mw,pw,w,e,he⟩ := hsplit k T o hu l hl hl₀
  have hh : P (k+1) := ⟨W,mw,pw,w,hu.isometry (joinLine k e) (joinLine_origin k e he)⟩
  exact False.elim (Nat.not_succ_le_self k (Nat.le_findGreatest (bound (k+1) hh) hh))

/-- The alternative regular-point input used in the original proof. It only
describes tangents when they exist. Existence is supplied by compactness. -/
def HasRegularPointAtInfinity (p : X) : Prop :=
  ∀ (Z : Type) [MetricSpace Z] [ProperSpace Z] (o : Z), AtInfinity p o →
    ∃ q : Z, ∀ (Y : Type) [MetricSpace Y] [ProperSpace Y] (y : Y), TangentAt q y →
      ∃ (k : ℕ) (e : Y ≃ᵢ Flat k), e y = 0

theorem euclidean_of_regular_point (p : X) (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (hregular : HasRegularPointAtInfinity p) :
    ∃ k : ℕ, MovingLimit p (0 : Flat k) := by
  obtain ⟨Z,m,proper,o,ho⟩ := exists_atInfinity bg hf hpos p
  obtain ⟨q,hq⟩ := hregular Z o ho
  obtain ⟨Y,m',proper',y,ht⟩ := exists_tangentAt bg hf hpos ho q
  obtain ⟨k,e,he⟩ := hq Y y ht
  exact ⟨k,ho.moving.tangent (ht.isometry e he)⟩

end KahlerRigidity.CheegerColding
