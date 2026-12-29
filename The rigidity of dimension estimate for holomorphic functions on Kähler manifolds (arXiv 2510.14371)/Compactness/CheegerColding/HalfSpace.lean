import CheegerColding.RankOneFactor

/-!
# The only possible codimension-one obstruction

A proper radial cone of dimension m+1 with an m-dimensional Euclidean
factor and without a full rank flat is a half-space. The vertex maps
to the origin on the boundary.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

open scoped NNReal

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] {o : Y} {z : Z} {m : ℕ}

abbrev HalfSpace (m : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ≥0)

def IsHalfSpace (m : ℕ) (o : Y) : Prop :=
  ∃ e : Y ≃ᵢ HalfSpace m, e o = WithLp.toLp 2 (0,0)

theorem RadialCone.ray_of_unique_unit (h : RadialCone z)
    (hne : ∃ x, x ≠ z) (hu : ∀ u v : Z, dist z u = 1 → dist z v = 1 → u = v) :
    ∃ e : Z ≃ᵢ ℝ≥0, e z = 0 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨a,ha⟩ := h.exists_direction hx
  let u : ConeLink h := ⟨a,ha.unit⟩
  let f (r : ℝ≥0) := u.ray r
  have hi : Isometry f := Isometry.of_dist_eq fun r s => u.ray_dist r.property s.property
  have hs : Function.Surjective f := by
    intro y
    by_cases hy : y = z
    · exact ⟨0,by simp [f,hy]⟩
    obtain ⟨b,hb⟩ := h.exists_direction hy
    have he := hu b a hb.unit ha.unit
    subst b
    exact ⟨⟨dist z y,dist_nonneg⟩,(u.ray_onRadius dist_nonneg).unique hb h.cosine⟩
  let e : ℝ≥0 ≃ᵢ Z := ⟨Equiv.ofBijective f ⟨hi.injective,hs⟩,hi⟩
  refine ⟨e.symm,e.injective ?_⟩
  rw [e.apply_symm_apply]
  exact u.ray_zero.symm

theorem factor_nontrivial (e : Y ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin m) × Z))
    (hd : ↑(m+1:ℕ) ≤ dimH (univ : Set Y)) (z : Z) : ∃ x, x ≠ z := by
  by_contra! he
  have hi : Isometry (fun y => (e y).fst) := by
    apply Isometry.of_dist_eq
    intro x y
    have ht := prod_dist_sq (e x) (e y)
    rw [e.dist_eq,he (e x).snd,he (e y).snd,dist_self] at ht
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
    simpa using ht.symm
  have ht := dimH_mono (subset_univ ((fun y => (e y).fst) '' univ))
  rw [hi.dimH_image,Real.dimH_univ_eq_finrank,finrank_euclideanSpace_fin] at ht
  exact Nat.not_succ_le_self m (by exact_mod_cast hd.trans ht)

theorem RadialCone.half_space (h : RadialCone o) (hs : HasSegments Y)
    (hd : dimH (univ : Set Y) = ↑(m+1:ℕ)) (hn : ¬HasFlat (m+1) o)
    (he : SplitsEuclidean m Y) : IsHalfSpace m o := by
  obtain ⟨Z,d,⟨e⟩⟩ := he
  obtain ⟨f,hf⟩ := (h.map e).factor.ray_of_unique_unit
    (factor_nontrivial e hd.ge _) (fun _ _ => unique_transverse_unit h hs hd.le hn e)
  let g (x : Y) : HalfSpace m :=
    WithLp.toLp 2 ((e x).fst - (e o).fst,f (e x).snd)
  have hi : Isometry g := by
    apply Isometry.of_dist_eq
    intro x y
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq]
    change dist ((e x).fst - (e o).fst) ((e y).fst - (e o).fst) ^ 2 +
      dist (f (e x).snd) (f (e y).snd) ^ 2 = _
    rw [dist_sub_right,f.dist_eq,← prod_dist_sq,e.dist_eq]
  have hsurj : Function.Surjective g := by
    intro x
    refine ⟨e.symm (WithLp.toLp 2 (x.fst + (e o).fst,f.symm x.snd)),?_⟩
    simp [g]
    rfl
  exact ⟨⟨Equiv.ofBijective g ⟨hi.injective,hsurj⟩,hi⟩,show g o = _ by simp [g,hf]⟩

end CheegerColding