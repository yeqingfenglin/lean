import KahlerRigidity.PaperCovariantTaylor
import KahlerRigidity.PaperCovariantJets
import KahlerRigidity.PaperStatements

/-!
# The covariant formulation of Definition 2.1 and Theorems 2.4 and 2.5

For a complex scalar function we take the real covariant derivatives of
its two real components. In the preferred centered holomorphic chart we
identify the vanishing of every lower tensor with the vanishing of the
Taylor coefficients of those weights. The real and complex dimensions
are matched, and compatibility gives the smooth inverse required in the
proof. No curvature bound is needed for the local identification.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open PoincareMT
open scoped Manifold ContDiff

namespace KahlerRigidity

open Liu

variable {m n k : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

/-- Both components of the complex scalar have vanishing covariant
derivatives of all orders strictly below k, including order zero. -/
def CovariantVanishing (D : LeviCivitaData g) (p : X) (f : X → ℂ) (k : ℕ) : Prop :=
  (∀ j < k, ∀ w, ExtremalSplit.jet D (fun y => (f y).re) j p w = 0) ∧
  (∀ j < k, ∀ w, ExtremalSplit.jet D (fun y => (f y).im) j p w = 0)

/-- Definition 2.1. For nonzero polynomial-growth functions the maximum
is attained, as proved in the covariant form of Theorem 2.4 below. -/
def covariantOrder (D : LeviCivitaData g) (p : X) (f : X → ℂ) : ℕ :=
  sSup {k : ℕ | CovariantVanishing D p f k}

namespace Liu.ParallelComplexStructure

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  (K : ParallelComplexStructure D)

/-- Equivalence at every cutoff, including functions with a zero germ. -/
theorem covariantVanishing_iff (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p : X)
    (f : holomorphicAlgebra n (X := X)) (k : ℕ) :
    CovariantVanishing D p f.val k ↔
      ∀ b, weight b < k → (K.coordinates ha hd p).taylor b f = 0 := by
  obtain ⟨hr,hi⟩ := smooth_parts (K.smooth_and_linear ha f.property).1
  rw [CovariantVanishing,← ExtremalSplit.chart_jet_vanishing K ha hdim hd p hr,
    ← ExtremalSplit.chart_jet_vanishing K ha hdim hd p hi]
  let c := K.coordinates ha hd p
  constructor
  · rintro ⟨h₁,h₂⟩ b hb
    exact (c.taylor_weight_iff_real f (weight b)).mpr ⟨h₁ _ hb,h₂ _ hb⟩ b rfl
  intro h
  have hw (j : ℕ) (hj : j < k) := (c.taylor_weight_iff_real f j).mp
    (fun b hb => h b (hb.trans_lt hj))
  exact ⟨fun j hj => (hw j hj).1,fun j hj => (hw j hj).2⟩

/-- The exact order expressed by the maximum in Definition 2.1. -/
theorem hasOrder_iff_covariant (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p : X)
    (f : holomorphicAlgebra n (X := X)) (k : ℕ) :
    HasOrder (K.coordinates ha hd p).taylor f k ↔
      IsGreatest {j : ℕ | CovariantVanishing D p f.val j} k := by
  let c := K.coordinates ha hd p
  have hs : {j : ℕ | CovariantVanishing D p f.val j} =
      {j : ℕ | ∀ b, weight b < j → c.taylor b f = 0} :=
    Set.ext (fun j => K.covariantVanishing_iff ha hdim hd p f j)
  rw [hs]
  refine ⟨c.order_maximal,fun h => ⟨h.1,?_⟩⟩
  by_contra! hz
  have hk : k+1 ≤ k := by
    apply h.2
    intro b hb
    rcases (Nat.lt_succ_iff.mp hb).eq_or_lt with he|hl
    · exact hz b he
    exact h.1 b hl
  omega

theorem covariantOrder_eq (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p : X)
    (f : holomorphicAlgebra n (X := X)) :
    covariantOrder D p f.val = (K.coordinates ha hd p).vanishingOrder f :=
  congrArg sSup (Set.ext (fun j => K.covariantVanishing_iff ha hdim hd p f j))

variable [ConnectedSpace X]

/-- Theorem 2.4 in the covariant definition of order. The same centered
chart gives the polynomial and its evaluation as a Euclidean function. -/
theorem theorem_2_4_covariant (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X) (d : ℕ) :
    (∀ f : holomorphicAlgebra n (X := X), f ≠ 0 → (exponents p f.val).Nonempty →
      IsGreatest {k : ℕ | CovariantVanishing D p f.val k} (covariantOrder D p f.val) ∧
        (covariantOrder D p f.val : ℝ) ≤ sInf (exponents p f.val)) ∧
    Function.Injective ((K.coordinates ha hd p).poincareSiegelPolynomial d) ∧
    Function.Injective ((K.coordinates ha hd p).poincareSiegel d) ∧
    Module.finrank ℂ (O n p d) ≤ Module.finrank ℂ (euclideanSpaceO (n := n) 0 d) := by
  let c := K.coordinates ha hd p
  obtain ⟨h,ht⟩ := K.theorem_2_4_in_coordinates ha hc hd hb c d
  refine ⟨fun f hf hg => ?_,ht⟩
  rw [K.covariantOrder_eq ha hdim hd p f,← K.hasOrder_iff_covariant ha hdim hd p f]
  exact ⟨c.hasOrder_vanishingOrder (K.orderBound_complete ha hc hd hb p) hf hg,
    (h f hf hg).2⟩

end Liu.ParallelComplexStructure

namespace KahlerFactor

universe u

/-- Theorem 2.5 with the equality of Definitions 2.1 and 2.2. -/
theorem theorem_2_5_covariant (Y : KahlerFactor.{u} n)
    (f : holomorphicAlgebra n (X := Y.X)) (hg : (exponents Y.p f.val).Nonempty)
    (hne : ∃ x, f.val x ≠ f.val Y.p)
    (he : (covariantOrder Y.D Y.p f.val : ℝ) = sInf (exponents Y.p f.val)) :
    Nonempty (Split Y (n-1)) := by
  rw [Y.K.covariantOrder_eq Y.compatible rfl Y.intrinsic Y.p f] at he
  exact Y.theorem_2_5_of_equality f hg hne he

end KahlerFactor

end KahlerRigidity
