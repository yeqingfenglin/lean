import CheegerColding.NoHalfSpace

/-!
# The singular set of a noncollapsed limit has codimension at least two
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {m j l : ℕ} {Y : Type*} [MetricSpace Y] {o : Y}

theorem HasFlat.drop_one (h : HasFlat (m+1) o) : HasFlat m o := by
  obtain ⟨f,hf,h₀⟩ := h
  let g (x : EuclideanSpace ℝ (Fin m)) := (splitFirst m).symm (0,x)
  refine ⟨f ∘ g,hf.comp (Isometry.of_dist_eq fun x y => ?_),?_⟩
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, first_dist_sq]
    change dist (splitFirst m (g x)).1 (splitFirst m (g y)).1^2 + _ = _
    simp [g]
  · have hg : g 0 = 0 := (splitFirst m).symm.map_zero
    rw [Function.comp_apply,hg,h₀]

theorem HasFlat.mono (h : HasFlat l o) (hj : j ≤ l) : HasFlat j o := by
  induction hj with
  | refl => exact h
  | step _ ih => exact ih h.drop_one

variable [ProperSpace Y] {K : ℝ} {k : ℕ → ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}

omit [ProperSpace Y] in
theorem PointedLimit.stratum_mono (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hj : j ≤ l) : stratum j Y ⊆ stratum l Y := by
  intro z hz T _ _ v A h
  have hs : SplitsLines T := by
    intro γ hγ
    obtain ⟨e,he,_⟩ := A.splitting L hm M hk hγ
    exact ⟨e,he⟩
  exact hz T v A ((hs.splitsEuclidean_iff v).mpr ((h.hasFlat v).mono (Nat.succ_le_succ hj)))

variable [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

theorem PointedLimit.singular_eq_codim_two (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    {a : ℝ} (ha : 0 < a) (hnc : ∀ᶠ i in atTop, a ≤ (M i).volume.real (ball (p i) 1)) :
    singularSet (m+1) Y = stratum (m-1) Y := by
  apply Subset.antisymm
  · intro z hz
    by_contra hex
    obtain ⟨Z,d,q,κ,N,hκ,⟨P⟩⟩ := L.half_space_of_exception hm M hk ha hnc hz hex
    exact P.no_half_space hm N hκ
  · rw [L.singular_eq_stratum hm M hk]
    exact L.stratum_mono hm M hk (Nat.sub_le m 1)

theorem PointedLimit.singular_codimension_two (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    {a : ℝ} (ha : 0 < a) (hnc : ∀ᶠ i in atTop, a ≤ (M i).volume.real (ball (p i) 1)) :
    dimH (singularSet (m+1) Y) ≤ ↑(m-1:ℕ) := by
  rw [L.singular_eq_codim_two hm M hk ha hnc]
  exact L.stratum_dimension hm M hk ha hnc (m-1)

end CheegerColding