import KahlerRigidity.PaperAuxiliaryBounds
import KahlerRigidity.Thresholds

/-!
# The threshold in Remark 4.2

Liu's dimension comparison uses the greatest dimension among the
possible real and mixed harmonic spaces. A contradiction by dimension
requires one more than this maximum. We keep the maximum and the
sufficient threshold separate, including at orders zero and one.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set PoincareMT MeasureTheory
open scoped Manifold ContDiff

namespace KahlerRigidity

namespace PaperMixed

variable {k n d : ℕ}

/-- All dimensions used in the two cases of Section 4.1, with
k the dimension of the collapsed Euclidean limit. -/
def candidateDimensions (n d : ℕ) : Set ℕ :=
  {r | (∃ k, k ≤ n ∧ k < 2*n ∧ r = Module.finrank ℂ (harmonicSpace k d)) ∨
       (∃ k, n < k ∧ k < 2*n ∧
         r = Module.finrank ℂ (mixedSpace (k-n) (2*n-k) d))}

/-- The first integer strictly above all the candidate dimensions. -/
def liuThreshold (n d : ℕ) := sSup (candidateDimensions n d) + 1

theorem no_candidates_in_dimension_zero (d : ℕ) : candidateDimensions 0 d = ∅ := by
  ext r
  simp [candidateDimensions]

theorem harmonic_dimension_zero (d : ℕ) :
    Module.finrank ℂ (harmonicSpace 0 d) = 1 := by
  have hi : Function.Injective (realSlice 0 d) := by
    intro f g h
    apply Subtype.ext
    funext z
    rw [Subsingleton.elim z 0]
    exact h
  rw [harmonicSpace,LinearMap.finrank_range_of_inj hi,full_space (.inl rfl)]
  simp

private theorem difference_eq_sum (hn : 0 < n) (hd : 0 < d) :
    (n+d).choose n - (n+d-2).choose n = N₃ n d + (n+d-2).choose (d-1) := by
  have h₁ : (n+d).choose n = (n+d-1).choose (n-1) + (n+d-1).choose n := by
    simpa only [Nat.sub_add_cancel hn, show n+d-1+1=n+d by omega] using
      Nat.choose_succ_succ' (n+d-1) (n-1)
  have h₂ : (n+d-1).choose n = (n+d-2).choose (n-1) + (n+d-2).choose n := by
    simpa only [Nat.sub_add_cancel hn,show n+d-2+1=n+d-1 by omega] using
      Nat.choose_succ_succ' (n+d-2) (n-1)
  have h₃ : (n+d-2).choose (n-1) = (n+d-2).choose (d-1) := by
    rw [show n+d-2=n-1+(d-1) by omega,Nat.choose_symm_add]
  rw [N₃,← Nat.choose_symm_add,show n-1+d=n+d-1 by omega]
  omega

private theorem harmonic_dimension_le (hn : 0 < n) (hk : k ≤ n) (d : ℕ) :
    Module.finrank ℂ (harmonicSpace k d) ≤ (n+d).choose n - (n+d-2).choose n := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · rw [Nat.add_zero,Nat.choose_self,Nat.choose_eq_zero_of_lt (by omega : n-2 < n)]
    rcases Nat.eq_zero_or_pos k with rfl|hk'
    · simp [harmonic_dimension_zero]
    rw [remark_2_10 hk',Nat.add_zero,Nat.choose_self]
    omega
  rw [difference_eq_sum hn hd]
  rcases Nat.eq_zero_or_pos k with rfl|hk'
  · rw [harmonic_dimension_zero]
    exact le_add_right (Nat.choose_pos (show d ≤ n-1+d by omega))
  rw [remark_2_10 hk',difference_eq_sum hk' hd,N₃,N₃]
  exact Nat.add_le_add (Nat.choose_le_choose _ (by omega)) (Nat.choose_le_choose _ (by omega))

theorem mixed_dimension_eq (hk : n < k) (hk' : k < 2*n) (d : ℕ) :
    Module.finrank ℂ (mixedSpace (k-n) (2*n-k) d) =
      (n+d).choose n - (n+d-2).choose n := by
  rw [lemma_2_9 _ (by omega : 0 < 2*n-k),show k-n+(2*n-k)=n by omega]

/-- The maximum is attained at k = n, including when the mixed range
is empty. Every k in the mixed range also attains it. -/
theorem candidate_maximum (hn : 0 < n) (d : ℕ) :
    IsGreatest (candidateDimensions n d) ((n+d).choose n - (n+d-2).choose n) := by
  refine ⟨.inl ⟨n,le_rfl,by omega,(remark_2_10 hn d).symm⟩,?_⟩
  rintro _ (⟨k,hk,_,rfl⟩|⟨k,hk,hk',rfl⟩)
  · exact harmonic_dimension_le hn hk d
  exact (mixed_dimension_eq hk hk' d).le

/-- The +1 belongs to the sufficient dimension condition in Remark
4.2. It is not part of the maximum of the dimensions. -/
theorem liuThreshold_eq (hn : 0 < n) (d : ℕ) :
    liuThreshold n d = ((n+d).choose n - (n+d-2).choose n) + 1 := by
  rw [liuThreshold,(candidate_maximum hn d).csSup_eq]

theorem liuThreshold_le_iff (hn : 0 < n) (d r : ℕ) :
    liuThreshold n d ≤ r ↔ ∀ t ∈ candidateDimensions n d, t < r := by
  rw [liuThreshold_eq hn]
  exact ⟨fun h _ ht => lt_of_le_of_lt ((candidate_maximum hn d).2 ht) h,
    fun h => h _ (candidate_maximum hn d).1⟩

/-- The difference from the improved threshold at every positive
integral order, without a binomial coefficient of negative index. -/
theorem liuThreshold_eq_add (hn : 0 < n) (hd : 0 < d) :
    liuThreshold n d = N₃ n d + 1 + (n+d-2).choose (d-1) := by
  rw [liuThreshold_eq hn,difference_eq_sum hn hd,Nat.add_right_comm]

theorem liuThreshold_gap (hn : 0 < n) (hd : 0 < d) :
    liuThreshold n d - (N₃ n d + 1) = (n+d-2).choose (d-1) ∧
      N₃ n d + 1 < liuThreshold n d := by
  have hp := Nat.choose_pos (by omega : d-1 ≤ n+d-2)
  rw [liuThreshold_eq_add hn hd]
  omega

theorem liuThreshold_zero (hn : 0 < n) :
    liuThreshold n 0 = 2 ∧ liuThreshold n 0 = N₃ n 0 + 1 := by
  simp [liuThreshold_eq hn,N₃,Nat.choose_eq_zero_of_lt (by omega : n-2 < n)]

theorem liuThreshold_one (hn : 0 < n) :
    liuThreshold n 1 = n+2 ∧ liuThreshold n 1 = N₃ n 1 + 2 := by
  rw [liuThreshold_eq_add hn one_pos]
  simp [N₃,Nat.sub_add_cancel hn,Nat.add_assoc]

theorem liuThreshold_curve (hd : 0 < d) : liuThreshold 1 d = 3 := by
  rw [liuThreshold_eq_add one_pos hd,show 1+d-2=d-1 by omega]
  simp [N₃]

theorem candidate_maximum_zero (hn : 0 < n) :
    IsGreatest (candidateDimensions n 0) 1 := by
  have h := candidate_maximum hn 0
  simpa [Nat.choose_eq_zero_of_lt (by omega : n-2 < n)] using h

theorem candidate_maximum_one (hn : 0 < n) :
    IsGreatest (candidateDimensions n 1) (n+1) := by
  have h := (liuThreshold_one hn).1
  rw [liuThreshold_eq hn] at h
  rw [show n+1=(n+1).choose n - (n+1-2).choose n by omega]
  exact candidate_maximum hn 1

theorem candidate_maximum_curve (hd : 0 < d) :
    IsGreatest (candidateDimensions 1 d) 2 := by
  have h := liuThreshold_curve hd
  rw [liuThreshold_eq one_pos] at h
  have he : (1+d).choose 1 - (1+d-2).choose 1 = 2 := by omega
  exact he ▸ candidate_maximum one_pos d

/-- The alternative binomial convention printed in the paper.
Starting with d = 2 avoids interpreting d - 2 as a truncated index. -/
theorem liuThreshold_degree_add_two (hn : 0 < n) (r : ℕ) :
    liuThreshold n (r+2) = ((n+(r+2)).choose (r+2) - (n+r).choose r) + 1 := by
  rw [liuThreshold_eq hn,show n+(r+2)-2=n+r by omega,Nat.choose_symm_add,
    Nat.choose_symm_add (a := n) (b := r)]

end PaperMixed

namespace Liu.ParallelComplexStructure

open PaperMixed KahlerRigidity.CheegerColding

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/-- Remark 4.2 with the strict dimension comparison. Its implication
for volume follows also from the stronger Theorem 1.8. -/
theorem remark_4_2 [MeasurableSpace X] [BorelSpace X]
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : liuThreshold n d ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n := by
  have hn : 0 < n := by omega
  apply K.theorem_1_8 (p := p) (d := d) ha hdim hc hd hb
  refine le_trans ?_ hsize
  rcases Nat.eq_zero_or_pos d with rfl|hd'
  · exact (liuThreshold_zero hn).2.ge
  exact (liuThreshold_gap hn hd').2.le

/-- In degrees zero and one the unrefined criterion exceeds the
sharp upper dimension bound, already on complex Euclidean space. -/
theorem below_liuThreshold_of_low_degree
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X) (h : d ≤ 1) :
    Module.finrank ℂ (O n p d) < liuThreshold n d := by
  have hn : 0 < n := by omega
  refine (K.dimension_le_complete ha hc hd hb p d).trans_lt ?_
  interval_cases d
  · rw [(liuThreshold_zero hn).1]
    simp [N₁]
  · rw [(liuThreshold_one hn).1]
    simp [N₁]

end Liu.ParallelComplexStructure

end KahlerRigidity
