import CheegerColding.FlatProjection
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Finite-dimensional rigidity from splitting and extension

Any proper Euclidean flat can be enlarged by one dimension. Hausdorff
dimension bounds the iteration, even with no quantitative dimension
information on the individual residual factors.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {k n : ℕ}

theorem euclidean_flat_dimension {f : EuclideanSpace ℝ (Fin k) → Y} (hf : Isometry f)
    (hd : dimH (univ : Set Y) ≤ n) : k ≤ n := by
  have h := (dimH_mono (subset_univ (f '' univ))).trans hd
  rw [hf.dimH_image,Real.dimH_univ_eq_finrank,finrank_euclideanSpace_fin] at h
  exact_mod_cast h

variable [ProperSpace Y]

theorem SplitsLines.enlarge (h : SplitsLines Y) (hl : HasCompleteLines Y)
    {f : EuclideanSpace ℝ (Fin k) → Y} (hf : Isometry f) (hn : ¬Function.Surjective f) :
    ∃ g : EuclideanSpace ℝ (Fin (k+1)) → Y, Isometry g := by
  obtain ⟨γ,hγ,hz⟩ := h.normal hl hf hn
  obtain ⟨e,_⟩ := h γ hγ
  let u (x : EuclideanSpace ℝ (Fin (k+1))) : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 fun i => x i.succ
  let g (x : EuclideanSpace ℝ (Fin (k+1))) : WithLp 2 (ℝ × ZeroLevel (busemann γ)) :=
    WithLp.toLp 2 (x 0,⟨f (u x),hz _⟩)
  refine ⟨e.symm ∘ g,e.symm.isometry.comp (Isometry.of_dist_eq fun x y => ?_)⟩
  have he : dist (g x) (g y)^2 = dist x y^2 := by
    rw [prod_dist_sq]
    change dist (x 0) (y 0)^2 + dist (f (u x)) (f (u y))^2 = _
    rw [hf.dist_eq,EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq x,Fin.sum_univ_succ]
  exact le_antisymm (le_of_sq_le_sq he.le dist_nonneg) (le_of_sq_le_sq he.ge dist_nonneg)

theorem SplitsLines.exists_euclidean (h : SplitsLines Y) (hl : HasCompleteLines Y)
    (o : Y) (hd : dimH (univ : Set Y) ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nonempty (Y ≃ᵢ EuclideanSpace ℝ (Fin k)) := by
  by_contra hn
  have hflat (k : ℕ) : ∃ f : EuclideanSpace ℝ (Fin k) → Y, Isometry f := by
    induction k with
    | zero =>
      refine ⟨fun _ => o,Isometry.of_dist_eq fun x y => ?_⟩
      rw [Subsingleton.elim x y,dist_self,dist_self]
    | succ k ih =>
      obtain ⟨f,hf⟩ := ih
      apply h.enlarge hl hf
      intro hs
      let e : EuclideanSpace ℝ (Fin k) ≃ᵢ Y := ⟨Equiv.ofBijective f ⟨hf.injective,hs⟩,hf⟩
      exact hn ⟨k,euclidean_flat_dimension hf hd,⟨e.symm⟩⟩
  obtain ⟨_,hf⟩ := hflat (n+1)
  exact (Nat.not_succ_le_self n) (euclidean_flat_dimension hf hd)

theorem SplitsLines.euclidean (h : SplitsLines Y) (hl : HasCompleteLines Y)
    (o : Y) (hd : dimH (univ : Set Y) = n) :
    Nonempty (Y ≃ᵢ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨k,_,⟨e⟩⟩ := h.exists_euclidean hl o hd.le
  have he := e.dimH_univ
  rw [hd,Real.dimH_univ_eq_finrank,finrank_euclideanSpace_fin] at he
  have hnk : n = k := by exact_mod_cast he
  subst n
  exact ⟨e⟩

end CheegerColding
