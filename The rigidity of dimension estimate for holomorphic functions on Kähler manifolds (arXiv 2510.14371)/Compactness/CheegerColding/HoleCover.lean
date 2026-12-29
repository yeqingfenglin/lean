import CheegerColding.ImageHole
import CheegerColding.SmallImage

/-!
# A covering of the complement of a chart controlled by missing Euclidean volume
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {j : ℕ} {Y : Type*} [MetricSpace Y] {K A : Set Y}
  {f : Y → EuclideanSpace ℝ (Fin j)} {x : Y} {D r R : ℝ}

private theorem finite_hole_bound {ι : Type*} (J : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin j)) (d : ι → ℝ) (hp : ∀ i, 0 < d i)
    (hdis : (J : Set ι).PairwiseDisjoint fun i => ball (u i) (d i))
    {S : Set (EuclideanSpace ℝ (Fin j))} (hfin : volume S ≠ ⊤)
    (hs : ∀ i, ball (u i) (d i) ⊆ S) (hD : 0 < D) :
    (∑ i ∈ J, (5*D*d i)^j) * euclideanUnitBallVolume j ≤ (5*D)^j * volume.real S := by
  have hh := measureReal_mono (iUnion₂_subset (fun i (_ : i ∈ J) => hs i)) hfin
  rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (5*D)^j))
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [measureReal_def,Measure.addHaar_ball_of_pos _ _ (hp i),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_pos (hp _) _).le,finrank_euclideanSpace,Fintype.card_fin,
    euclideanUnitBallVolume,mul_pow,mul_assoc]

theorem complementary_cover (hK : IsCompact K) (hf : Continuous f)
    (hbi : BiLipOn D K f) (hk : K ⊆ controlSet D r f) (hx : x ∈ K)
    (hD : 0 < D) (hR : R < r) (hr : 2*D*D*R + R < r)
    (hA : IsCompact A) (hn : A.Nonempty) (hs : A ⊆ ball x R \ K) :
    ∃ (I : Finset ℕ) (b : ℕ → Y) (s : ℕ → ℝ), A ⊆ ballUnion I b s ∧
      (∀ i ∈ I, 0 < s i) ∧ (∑ i ∈ I, (s i)^j) * euclideanUnitBallVolume j ≤
        (5*D)^j * volume.real (closedBall (f x) (2*D*R) \ (f '' K)) := by
  classical
  let _ : Nonempty Y := ⟨x⟩
  let d (a : Y) := infDist (f a) (f '' K)
  have ha (a) (ha : a ∈ A) := image_hole hK hf hbi hk hx hD hR hr (hs ha)
  choose! b _hb hc using fun a ha' => (ha a ha').2.2.2
  obtain ⟨u,hu,hdis,hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    A f d (D*R) (fun a ha' => (ha a ha').2.1) 4 (by norm_num)
  have hp (a : u) : 0 < d a := (ha _ (hu a.property)).1
  have hct : u.Countable := hdis.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun a hu' => nonempty_ball.mpr (hp ⟨a,hu'⟩))
  let _ : Countable u := hct.to_subtype
  let O (a : u) := ball (b a) (5*D*d a)
  have hU : A ⊆ ⋃ a, O a := by
    intro y hy
    obtain ⟨a,ha',hy'⟩ := hcov y hy
    exact mem_iUnion.mpr ⟨⟨a,ha'⟩,hc a (hu ha') y (hs hy).1
      (hy' (mem_ball_self (ha y hy).1))⟩
  obtain ⟨J,hJ⟩ := hA.elim_finite_subcover O (fun _ => isOpen_ball) hU
  have hne : Nonempty u := by
    obtain ⟨a,_⟩ := mem_iUnion.mp (hU hn.choose_spec)
    exact ⟨a⟩
  obtain ⟨e,he⟩ := Countable.exists_injective_nat u
  let g := Function.invFun e
  have hg : ∀ a, g (e a) = a := Function.leftInverse_invFun he
  refine ⟨J.image e,fun i => b (g i),fun i => 5*D*d (g i),?_,?_,?_⟩
  · intro y hy
    obtain ⟨a,ha',hy'⟩ := mem_iUnion₂.mp (hJ hy)
    exact mem_iUnion₂.mpr ⟨e a,Finset.mem_image_of_mem e ha',by simp only [hg]; exact hy'⟩
  · exact fun i _ => mul_pos (by positivity) (hp _)
  · rw [Finset.sum_image he.injOn]
    simp only [hg]
    refine finite_hole_bound J (fun a => f a) (fun a => d a) hp ?_
      (measure_ne_top_of_subset sdiff_subset (isCompact_closedBall _ _).measure_lt_top.ne)
      (fun a => (ha _ (hu a.property)).2.2.1) hD
    intro a _ b _ hab
    exact hdis a.property b.property (fun he => hab (Subtype.ext he))

end CheegerColding