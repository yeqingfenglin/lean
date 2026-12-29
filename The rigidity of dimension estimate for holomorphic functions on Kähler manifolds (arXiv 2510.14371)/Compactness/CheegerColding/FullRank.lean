import CheegerColding.ConeSpine
import CheegerColding.BusemannLine

/-!
# Full rank and geodesic factors

The second projection is a metric retraction. Any nontrivial factor
contains a positive length segment. Its product with an n-flat
contains a Euclidean open set of dimension n+1.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y Z E : Type*} [MetricSpace Y] [MetricSpace Z] [MetricSpace E] {n : ℕ}

theorem HasSegments.of_retraction (hs : HasSegments Y) {i : Z → Y} (hi : Isometry i)
    (p : Y → Z) (hp : ∀ x, p (i x) = x) (hl : ∀ x y, dist (p x) (p y) ≤ dist x y) :
    HasSegments Z := by
  intro x y
  obtain ⟨γ,h₀,h₁,hγ⟩ := hs (i x) (i y)
  rw [hi.dist_eq] at hγ
  have h (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      dist (p (γ s)) (p (γ t)) ≤ dist s t * dist x y := (hl _ _).trans_eq (hγ s hs t ht)
  have hh (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
      dist (p (γ s)) (p (γ t)) = dist s t * dist x y := by
    have ha := h 0 ⟨le_rfl,zero_le_one⟩ s hs
    have hb := h t ht 1 ⟨zero_le_one,le_rfl⟩
    rw [h₀,hp,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hs.1] at ha
    rw [h₁,hp,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)] at hb
    refine (h s hs t ht).antisymm ?_
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith only [ha,hb,dist_triangle4 x (p (γ s)) (p (γ t)) y]
  refine ⟨p ∘ γ,by simp [h₀,hp],by simp [h₁,hp],?_⟩
  intro s hs t ht
  rcases le_total s t with hst|hts
  · exact hh s hs t ht hst
  · rw [dist_comm,dist_comm s t]; exact hh t ht s hs hts

theorem factor_dist (a : E) (x y : Z) :
    dist (WithLp.toLp 2 (a,x)) (WithLp.toLp 2 (a,y)) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq]
  change dist a a ^ 2 + dist x y ^ 2 = _
  simp

theorem HasSegments.factor (hs : HasSegments Y) (e : Y ≃ᵢ WithLp 2 (E × Z)) (a : E) :
    HasSegments Z := by
  let f (x : Z) := e.symm (WithLp.toLp 2 (a,x))
  have hi : Isometry f := Isometry.of_dist_eq fun x y =>
    (e.symm.dist_eq _ _).trans (factor_dist a x y)
  apply hs.of_retraction hi (fun y => (e y).snd) (by intro x; simp [f])
  intro x y
  apply le_of_sq_le_sq _ dist_nonneg
  rw [← e.dist_eq x y,prod_dist_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem product_dimension_lower (hs : HasSegments Y)
    (e : Y ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin n) × Z)) {a b : Z} (hab : a ≠ b) :
    ↑(n+1:ℕ) ≤ dimH (univ : Set Y) := by
  obtain ⟨γ,_,_,hγ⟩ := (hs.factor e 0).unit_speed a b
  let D := dist a b
  have hD : 0 < D := dist_pos.mpr hab
  let U := {x : EuclideanSpace ℝ (Fin (n+1)) | x 0 ∈ Icc (0:ℝ) D}
  have hu : U ∈ 𝓝 (WithLp.toLp 2 (fun _ : Fin (n+1) => D/2) :
      EuclideanSpace ℝ (Fin (n+1))) := by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin (n+1)) => x 0) := by fun_prop
    exact hc.continuousAt (Icc_mem_nhds (half_pos hD) (half_lt_self hD))
  let v (x : U) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => x.val i.succ
  let f (x : U) := WithLp.toLp 2 (v x,γ (x.val 0))
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq]
    change dist (v x) (v y) ^ 2 + dist (γ (x.val 0)) (γ (y.val 0)) ^ 2 = dist x.val y.val ^ 2
    rw [hγ _ x.property _ y.property,EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq x.val,
      Fin.sum_univ_succ,add_comm]
  have hd := dimH_mono (subset_univ ((e.symm ∘ f) '' univ))
  rw [(e.symm.isometry.comp hi).dimH_image,← isometry_subtype_coe.dimH_image,
    image_univ,Subtype.range_coe,Real.dimH_of_mem_nhds hu,finrank_euclideanSpace_fin] at hd
  exact hd

theorem SplitsEuclidean.full_rank (h : SplitsEuclidean n Y) (hs : HasSegments Y) (o : Y)
    (hd : dimH (univ : Set Y) ≤ n) :
    Nonempty (Y ≃ᵢ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨Z,d,⟨e⟩⟩ := h
  have hz (a b : Z) : a = b := by
    by_contra hab
    have he := (product_dimension_lower hs e hab).trans hd
    exact Nat.not_succ_le_self n (by exact_mod_cast he)
  have hi : Isometry (fun y => (e y).fst) := by
    apply Isometry.of_dist_eq
    intro x y
    have he := prod_dist_sq (e x) (e y)
    rw [e.dist_eq,hz (e x).snd (e y).snd,dist_self] at he
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
    simpa using he.symm
  have hsurj : Function.Surjective (fun y => (e y).fst) :=
    fun a => ⟨e.symm (WithLp.toLp 2 (a,(e o).snd)),by simp⟩
  exact ⟨⟨Equiv.ofBijective _ ⟨hi.injective,hsurj⟩,hi⟩⟩

end CheegerColding