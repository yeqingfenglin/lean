import KahlerRigidity.PaperSplitting
import KahlerRigidity.GrowthExponentBasic
import KahlerRigidity.Thresholds
import KahlerRigidity.LiuApplications

/-!
# The growth hypotheses in Theorems 2.5 and 1.7

A nonconstant function of polynomial growth has positive degree, even
when its degree is defined as an infimum of real exponents. Thus the
order in the equality case is automatically positive. At the volume
threshold a single sufficiently large order suffices, with a cutoff
that works at every center.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open PoincareMT MeasureTheory
open scoped Manifold ContDiff

namespace KahlerRigidity

universe u

namespace KahlerFactor

open Liu Liu.ParallelComplexStructure Liu.GrowthApproximation

variable {n j : ℕ}

/-- On a complete factor, the infimum is an admissible positive
growth exponent for every nonconstant polynomial-growth function. -/
theorem degree_mem_pos (Y : KahlerFactor.{u} n)
    (f : holomorphicAlgebra n (X := Y.X)) (hg : (exponents Y.p f.val).Nonempty)
    (hne : ∃ x, f.val x ≠ f.val Y.p) :
    sInf (exponents Y.p f.val) ∈ exponents Y.p f.val ∧
      0 < sInf (exponents Y.p f.val) := by
  obtain ⟨x,hx⟩ := hne
  cases n with
  | zero =>
    let _ : Subsingleton Y.X := point_of_dimension_zero (n := 0) rfl
    exact (hx (congrArg f.val (Subsingleton.elim x Y.p))).elim
  | succ n =>
    have hf : MDifferentiable 𝓘(ℂ, Fin (n+1) → ℂ) 𝓘(ℂ, ℂ) f.val := f.property
    let _ : NoncompactSpace Y.X := not_compactSpace_iff.mp fun _ =>
      hx (hf.apply_eq_of_compactSpace x Y.p)
    let _ : ProperSpace Y.X := proper_of_complete Y.complete Y.intrinsic
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2*n+1+1))) Y.X := Y.realCharts
    let _ : IsManifold (𝓡 (2*n+1+1)) ∞ Y.X := Y.smooth
    obtain ⟨ht,hu⟩ := Y.K.estimates (m := 2*n+1) Y.compatible (by omega)
      Y.complete Y.intrinsic Y.nonnegative
    have h0 : f.val ≠ 0 := fun h => hx (by rw [h]; rfl)
    have hm := degree_mem (ht Y.p) f.property hf.continuous h0 hg
    refine ⟨hm,lt_of_le_of_ne hm.1 (fun h => hx ?_)⟩
    have hr := (mem_realGrowth hm.1).mpr ⟨f.property,hm⟩
    rw [← h] at hr
    exact realGrowth_zero hu hr x

/-- Theorem 2.5, with the degree of Definition 2.2. Neither a positive
order nor an integer growth bound at the infimum is assumed. -/
theorem theorem_2_5_of_degree_eq_order (Y : KahlerFactor.{u} n)
    (f : holomorphicAlgebra n (X := Y.X)) (hg : (exponents Y.p f.val).Nonempty)
    (hne : ∃ x, f.val x ≠ f.val Y.p) (ho : HasOrder Y.coords.taylor f j)
    (he : sInf (exponents Y.p f.val) = (j : ℝ)) :
    Nonempty (Split Y (n-1)) := by
  have hj := (Y.degree_mem_pos f hg hne).2
  rw [he] at hj
  have hj' : 0 < j := Nat.cast_pos.mp hj
  obtain ⟨x,hx⟩ := hne
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h =>
    hx (congrArg f.val ((point_of_dimension_zero (X := Y.X) h).allEq x Y.p))
  have hf : f ≠ 0 := fun h => hx (by rw [h]; rfl)
  exact Y.theorem_2_5 hn ⟨f,j,hf,hj',ho,he⟩

end KahlerFactor

namespace Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Theorem 1.7 with the quantifiers on the growth constant and order.
One lower bound at one order above the cutoff is enough. -/
theorem theorem_1_7_large_order [MeasurableSpace X] [BorelSpace X]
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) :
    ∀ c : ℝ, 0 < c → ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ p : X,
      c * (d : ℝ)^n ≤ (Module.finrank ℂ (O n p d) : ℝ) →
        MaximalVolumeGrowth g.volumeMeasure n := by
  intro c hpos
  refine ⟨⌊2^(n-1) / c⌋₊ + 1, Nat.succ_pos _, ?_⟩
  intro d hd₀ p hsize
  apply K.theorem_1_7 ha hdim hc hd hb _ hsize
  apply (div_lt_iff₀' hpos).mp
  apply (Nat.lt_floor_add_one _).trans_le
  exact_mod_cast hd₀

end Liu.ParallelComplexStructure
end KahlerRigidity
