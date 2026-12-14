import KahlerRigidity.CheegerColding.Amplification
import KahlerRigidity.CheegerColding.SmallPacking

/-!
# From finite sampling to maximal volume growth

Fix the large ball first. Its small-ball volume estimates become uniform
below a mesh threshold that can depend on this ball. Increase the growth
degree until the sampling mesh is finer than that threshold. The power
of the sample parameter in the dimension bound then cancels the power
of the mesh in the packing bound.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/-- A sampling estimate on each fixed ball suffices for maximal volume
growth. The proof uses no limit space. -/
theorem maximal_volume_of_sampling
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hs : ∀ R : ℝ, 0 < R → ∀ t : ℕ, 0 < t → ∀ S : Finset X,
      (∀ y ∈ closedBall p R, ∃ z ∈ S,
        dist y z ≤ R / ((8 * ((d : ℝ) + 1) * Real.exp 2) * (t : ℝ))) →
      Module.finrank ℂ (O n p (d*t^2)) ≤ S.card)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n := by
  have ht := (K.estimates ha hm hc hd hb).1
  obtain ⟨a,ha',hlower⟩ :=
    growth_amplification ht (fun y => smooth_control hd y (ha y).1) hsize
  obtain ⟨b,hb',hpack⟩ := small_packing D hdim hc hd (K.ricci_nonneg hb) p
  let A := 8 * ((d : ℝ) + 1) * Real.exp 2
  have hA : 0 < A := by unfold A; positivity
  refine ⟨p,a * b / (2 * A)^(2*n),by positivity,?_⟩
  intro R hR
  obtain ⟨r₀,hr₀,hnet⟩ := hpack (R/2) (half_pos hR)
  obtain ⟨t,ht⟩ := exists_nat_gt (R/2 / (A*r₀))
  have ht' : 0 < (t : ℝ) := lt_trans (by positivity) ht
  have ht₀ : 0 < t := Nat.cast_pos.mp ht'
  let r := R/2 / (A*t)
  have hr : 0 < r := by unfold r; positivity
  have hsmall : r < r₀ := by
    rw [div_lt_iff₀ (mul_pos hA hr₀)] at ht
    exact (div_lt_iff₀ (mul_pos hA ht')).mpr (ht.trans_eq (by ring))
  obtain ⟨S,_,hcover,hvol⟩ := hnet r hr hsmall
  rw [two_mul,add_halves,show r^(m+1) = r^(2*n) by rw [hdim]] at hvol
  have hdim' := hlower (t^2) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ ht₀.ne'))
  rw [Nat.cast_pow,← pow_mul] at hdim'
  have hcard : a * (t : ℝ)^(2*n) ≤ S.card :=
    hdim'.trans (Nat.cast_le.mpr (hs _ (half_pos hR) t ht₀ S hcover))
  calc
    _ = a * (t : ℝ)^(2*n) * b * r^(2*n) := by
      unfold r
      rw [div_pow,mul_pow (2 : ℝ) A,mul_pow A (t : ℝ),div_pow]
      field_simp
    _ ≤ (S.card : ℝ) * b * r^(2*n) := by gcongr
    _ ≤ _ := hvol

end KahlerRigidity.Liu.ParallelComplexStructure
