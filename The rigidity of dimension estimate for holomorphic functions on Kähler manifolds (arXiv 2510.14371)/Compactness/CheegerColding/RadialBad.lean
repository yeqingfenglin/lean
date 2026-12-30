import CheegerColding.RadialBadCover
import CheegerColding.RadialBadDimension
import CheegerColding.RenormalizedVolume
import CheegerColding.LargeDensity

/-!
# The codimension-one exceptional set for radial extension

A bad radius yields a bad dyadic radius at least half as large, with
the requested extension factor doubled. Summing the covers of all
smaller dyadic scales gives the dimension bound for failures at
arbitrarily small radii. The final form applies to a pointed limit
with its renormalized measure, including in the collapsed case.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {m : ℕ}

section Measured

variable [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [μ.Regular] [μ.IsOpenPosMeasure]

/-- At every fixed extension factor, failure at arbitrarily small
radii on an annulus has Hausdorff dimension at most m. -/
theorem radial_bad_dimension (h : CompactRadialComparison (m+1) 0 μ) (p : Y)
    {a R L : ℝ} (ha : 0 < a) (hR : 0 < R) (hL : 0 < L) :
    dimH {x : Y | a ≤ dist p x ∧ dist p x ≤ R ∧
      ∃ᶠ r in 𝓝[>] (0:ℝ), ¬∃ y z : Y, dist x y ≤ r ∧
        dist p y + dist y z = dist p z ∧ L*r ≤ dist y z} ≤ (m:ℝ≥0∞) := by
  let ρ (k : ℕ) := (1/2:ℝ)^k
  have hρ (k : ℕ) : 0 < ρ k := by unfold ρ; positivity
  have ht : Tendsto ρ atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall hρ⟩
  obtain ⟨C,hC,hcov⟩ := h.radial_bad_cover p ha hR (show 0 < 2*L by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually hcov)
  have hex (k : ℕ) : ∃ S : Finset Y, (S.card:ℝ)*(ρ k)^m ≤ C ∧
      (N ≤ k → ∀ x ∈ radialBadScale p a R (2*L) (ρ k), ∃ z ∈ S, dist x z ≤ 2*ρ k) := by
    by_cases hk : N ≤ k
    · obtain ⟨S,hS,_,hs⟩ := hN k hk
      exact ⟨S,hS,fun _ => hs⟩
    exact ⟨∅,by simpa using hC,fun h => (hk h).elim⟩
  choose S hS hs using hex
  refine dimH_le_of_dyadic_covers S hC hS ?_
  rintro x ⟨hx,hx',hf⟩ i
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < ρ (max i N) :=
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hρ (max i N))))
  obtain ⟨r,hbad,hr₀,hr⟩ := (hf.and_eventually hsmall).exists
  have hr₁ : r ≤ 1 := hr.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near_of_lt_one hr₀ hr₁
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hk₀ : max i N ≤ k+1 := by
    by_contra! hn
    exact (hk.trans hr).not_ge (pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hn.le)
  refine ⟨k+1,(le_max_left _ _).trans hk₀,
    hs _ ((le_max_right _ _).trans hk₀) x ⟨hx,hx',?_⟩⟩
  rintro ⟨y,z,hxy,he,hyz⟩
  apply hbad
  refine ⟨y,z,hxy.trans hk.le,he,?_⟩
  calc
    L*r ≤ L*(1/2:ℝ)^k := mul_le_mul_of_nonneg_left hk' hL.le
    _ = 2*L*ρ (k+1) := by unfold ρ; rw [pow_succ]; ring
    _ ≤ _ := hyz

end Measured

namespace PointedLimit

variable {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {q : ∀ i, X i}

/-- The annular estimate for arbitrary Ricci limits, using the
renormalized limit measure on a subsequence. -/
theorem radial_bad_dimension (H : PointedLimit o X q)
    (M : ∀ i, RicciModel m 0 (X i)) (p : Y) {a R L : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hL : 0 < L) :
    dimH {x : Y | a ≤ dist p x ∧ dist p x ≤ R ∧
      ∃ᶠ r in 𝓝[>] (0:ℝ), ¬∃ y z : Y, dist x y ≤ r ∧
        dist p y + dist y z = dist p z ∧ L*r ≤ dist y z} ≤ (m:ℝ≥0∞) := by
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ : ∀ i, MeasurableSpace (X i) := fun i => borel (X i)
  let _ : ∀ i, BorelSpace (X i) := fun i => ⟨rfl⟩
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  obtain ⟨φ,μ,hφ,⟨hμ⟩,hreg,hpos,_⟩ := H.renormalized_volume (k := fun _ => 0)
    (K := 0) M (fun _ => le_rfl)
  let _ := hreg
  let _ := hpos
  have hrad := hμ.radial_contraction (k := fun _ => 0) (K := 0) tendsto_const_nhds
    (n := m+1) (Eventually.of_forall fun i => (M (φ i)).radial_comparison.smul _)
  exact CheegerColding.radial_bad_dimension hrad p ha hR hL

/-- A single exceptional set suffices for every real extension factor
and for all radii sufficiently small at the point in question. -/
theorem radial_extension_off_small_set (H : PointedLimit o X q)
    (M : ∀ i, RicciModel m 0 (X i)) (p : Y) :
    ∃ E : Set Y, dimH E ≤ (m:ℝ≥0∞) ∧ ∀ x ∉ E, ∀ L : ℝ, 0 < L →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ y z : Y, dist x y ≤ r ∧
        dist p y + dist y z = dist p z ∧ L*r ≤ dist y z := by
  let b (j : ℕ) := (j:ℝ)+1
  have hb (j : ℕ) : 0 < b j := by unfold b; positivity
  let B (j : ℕ) := {x : Y | 1/b j ≤ dist p x ∧ dist p x ≤ b j ∧
    ∃ᶠ r in 𝓝[>] (0:ℝ), ¬∃ y z : Y, dist x y ≤ r ∧
      dist p y + dist y z = dist p z ∧ b j*r ≤ dist y z}
  refine ⟨{p} ∪ ⋃ j, B j,?_,?_⟩
  · rw [dimH_union,dimH_singleton,dimH_iUnion]
    refine max_le bot_le (iSup_le fun j => ?_)
    exact H.radial_bad_dimension M p (one_div_pos.mpr (hb j)) (hb j) (hb j)
  intro x hx L _
  have hx' : 0 < dist p x := dist_pos.mpr
    (fun he => hx (Or.inl (Set.mem_singleton_iff.mpr he.symm)))
  obtain ⟨j,hj⟩ := exists_nat_gt (max (1/dist p x) (max (dist p x) L))
  have hlarge : max (1/dist p x) (max (dist p x) L) ≤ b j :=
    hj.le.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨ha,hR,hL⟩ := (show 1/dist p x ≤ b j ∧ dist p x ≤ b j ∧ L ≤ b j by
    simpa only [max_le_iff] using hlarge)
  by_contra he
  apply hx
  refine Or.inr (mem_iUnion.mpr ⟨j,(div_le_iff₀' (hb j)).mpr
    ((div_le_iff₀ hx').mp ha),hR,?_⟩)
  refine ((not_eventually.mp he).and_eventually
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin)).mono ?_
  rintro r ⟨hr,hr'⟩ ⟨y,z,hxy,hseg,hyz⟩
  exact hr ⟨y,z,hxy,hseg,(mul_le_mul_of_nonneg_right hL hr'.le).trans hyz⟩

/-- Select a piece of the original set with dimension still above d,
on which one common range of radii works for the extension factor L. -/
theorem large_extension_set (H : PointedLimit o X q)
    (M : ∀ i, RicciModel m 0 (X i)) (p : Y) {d : ℝ≥0} (hd : (m:ℝ) < d)
    {S : Set Y} (hS : (d:ℝ≥0∞) < dimH S) {L : ℝ} (hL : 0 < L) :
    ∃ (A : Set Y) (t : ℝ), 0 < t ∧ (d:ℝ≥0∞) < dimH A ∧ A ⊆ S ∧
      ∀ x ∈ A, ∀ r ∈ Ioo (0:ℝ) t, ∃ y z : Y, dist x y ≤ r ∧
        dist p y + dist y z = dist p z ∧ L*r ≤ dist y z := by
  obtain ⟨E,hE,he⟩ := H.radial_extension_off_small_set M p
  have hd' : (m:ℝ≥0∞) < d := by
    rw [← ENNReal.coe_natCast,ENNReal.coe_lt_coe,← NNReal.coe_lt_coe,NNReal.coe_natCast]
    exact hd
  have hbig : (d:ℝ≥0∞) < dimH (S \ E) := by
    by_contra! h
    have hs : S ⊆ (S \ E) ∪ E := fun x hx => or_iff_not_imp_right.mpr fun hn => ⟨hx,hn⟩
    exact hS.not_ge ((dimH_mono hs).trans (by rw [dimH_union]; exact max_le h (hE.trans hd'.le)))
  let t (j : ℕ) := 1/((j:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let U (j : ℕ) := {x : Y | ∀ r ∈ Ioo (0:ℝ) (t j), ∃ y z : Y, dist x y ≤ r ∧
    dist p y + dist y z = dist p z ∧ L*r ≤ dist y z}
  have hc : S \ E ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨δ,hδ,hx'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (he x hx.2 L hL)
    obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
    exact mem_iUnion.mpr ⟨j,fun _ hr => hx' ⟨hr.1,hr.2.trans hj⟩⟩
  obtain ⟨j,hj⟩ := large_piece_of_cover hbig hc
  exact ⟨(S \ E) ∩ U j,t j,by unfold t; positivity,hj,
    inter_subset_left.trans sdiff_subset,fun _ hx => hx.2⟩

end PointedLimit

end CheegerColding
