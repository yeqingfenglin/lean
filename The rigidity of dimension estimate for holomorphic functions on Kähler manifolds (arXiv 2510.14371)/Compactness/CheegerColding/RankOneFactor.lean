import CheegerColding.ProductCone
import CheegerColding.ConeDistances

/-!
# A one-dimensional transverse cone

A non-antipodal pair of distinct directions gives a Lipschitz image
with interior in two dimensions. A pair of antipodal directions
instead gives an extra Euclidean factor.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

open Real
open scoped NNReal

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] {o : Y} {m : ℕ}

theorem product_dimension_of_short_pair
    (e : Y ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin m) × Z))
    {z u v : Z} (h : RadialCone z) (hs : HasSegments Z)
    (hu : dist z u = 1) (hv : dist z v = 1) (hne : u ≠ v) (hshort : dist u v < 2) :
    ↑(m+1+1 : ℕ) ≤ dimH (univ : Set Y) := by
  let F (w : Z) := (dist z w,dist u w)
  let G (x : Y) := ((e x).fst,F (e x).snd)
  have hg : LipschitzWith 1 G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have ht := prod_second_le (e x) (e y)
    rw [e.dist_eq] at ht
    rw [NNReal.coe_one,one_mul]
    unfold G F
    rw [Prod.dist_eq,Prod.dist_eq]
    refine max_le ?_ (max_le ((dist_dist_dist_le_right _ _ _).trans ht)
      ((dist_dist_dist_le_right _ _ _).trans ht))
    apply le_of_sq_le_sq _ dist_nonneg
    rw [← e.dist_eq x y,prod_dist_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨p,hp⟩ := h.distance_interior hs hu hv hne hshort
  have hsub : (univ : Set (EuclideanSpace ℝ (Fin m))) ×ˢ range F ⊆ range G := by
    rintro ⟨a,b⟩ ⟨_,w,rfl⟩
    exact ⟨e.symm (WithLp.toLp 2 (a,w)),by simp [G]⟩
  have hi : (interior (range G)).Nonempty := by
    refine ⟨(0,p),interior_mono hsub ?_⟩
    rw [interior_prod_eq,interior_univ]
    exact ⟨mem_univ _,hp⟩
  have hd := hg.dimH_range_le
  rw [Real.dimH_of_nonempty_interior hi,Module.finrank_prod,Module.finrank_prod,
    Module.finrank_self,finrank_euclideanSpace_fin,← Nat.add_assoc] at hd
  exact hd

theorem flat_of_factor_line
    (e : Y ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin m) × Z))
    {γ : ℝ → Z} (hγ : Isometry γ) (h₀ : γ 0 = (e o).snd) : HasFlat (m+1) o := by
  let f (x : EuclideanSpace ℝ (Fin (m+1))) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i => x i.succ
  let g (x : EuclideanSpace ℝ (Fin (m+1))) :=
    WithLp.toLp 2 (f x + (e o).fst,γ (x 0))
  refine ⟨e.symm ∘ g,e.symm.isometry.comp (Isometry.of_dist_eq (fun x y => ?_)),?_⟩
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq]
    change dist (f x + (e o).fst) (f y + (e o).fst)^2 + dist (γ (x 0)) (γ (y 0))^2 = _
    rw [dist_add_right,hγ.dist_eq,EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq x,
      Fin.sum_univ_succ,add_comm]
  · have hg : g 0 = e o := by
      change WithLp.toLp 2 (0+(e o).fst,γ 0) = _
      rw [zero_add,h₀]
      rfl
    rw [Function.comp_apply,hg,e.symm_apply_apply]

theorem unique_transverse_unit (h : RadialCone o) (hs : HasSegments Y)
    (hd : dimH (univ : Set Y) ≤ ↑(m+1:ℕ)) (hn : ¬HasFlat (m+1) o)
    (e : Y ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin m) × Z))
    {u v : Z} (hu : dist (e o).snd u = 1) (hv : dist (e o).snd v = 1) : u = v := by
  have hz := (h.map e).factor
  by_contra hne
  have he : dist u v ≤ 2 := by
    linarith only [dist_triangle u (e o).snd v,dist_comm u (e o).snd,hu,hv]
  rcases he.eq_or_lt with he|he
  · have hp : dist (⟨u,hu⟩ : ConeLink hz) ⟨v,hv⟩ = π := by
      change arccos (1-dist u v^2/2) = π
      rw [he,show (1:ℝ)-2^2/2 = -1 by norm_num,arccos_neg_one]
    obtain ⟨γ,hγ,h₀,_⟩ := ConeLink.antipodal_line hp
    exact hn (flat_of_factor_line e hγ h₀)
  · have hh := (product_dimension_of_short_pair e hz (hs.factor e 0) hu hv hne he).trans hd
    exact Nat.not_succ_le_self (m+1) (by exact_mod_cast hh)

end CheegerColding