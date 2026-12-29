import CheegerColding.VertexLine

/-!
# The spine of a cone with line splitting

If a new vertex lies outside the flat through the original vertex,
the line through its nearest point is normal to the whole flat.
It enlarges the flat through the original marked point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {o x : Y} {k : ℕ}

def HasFlat (k : ℕ) (o : Y) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin k) → Y, Isometry f ∧ f 0 = o

theorem hasFlat_zero (o : Y) : HasFlat 0 o := by
  refine ⟨fun _ => o,Isometry.of_dist_eq fun x y => ?_,rfl⟩
  rw [Subsingleton.elim x y,dist_self,dist_self]

universe v

def SplitsEuclidean (k : ℕ) (X : Type v) [MetricSpace X] : Prop :=
  ∃ (Z : Type v) (_ : MetricSpace Z), Nonempty (X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × Z))

theorem SplitsEuclidean.hasFlat (h : SplitsEuclidean k Y) (o : Y) : HasFlat k o := by
  obtain ⟨Z,d,⟨e⟩⟩ := h
  let f (a : EuclideanSpace ℝ (Fin k)) := WithLp.toLp 2 (a + (e o).fst,(e o).snd)
  refine ⟨e.symm ∘ f,e.symm.isometry.comp (Isometry.of_dist_eq fun x y => ?_),?_⟩
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq]
    change dist (x + (e o).fst) (y + (e o).fst) ^ 2 + dist (e o).snd (e o).snd ^ 2 = _
    simp
  · change e.symm (f 0) = _
    unfold f
    rw [zero_add]
    exact e.symm_apply_apply o

variable [ProperSpace Y]

theorem SplitsLines.splitsEuclidean_iff (h : SplitsLines Y) (o : Y) :
    SplitsEuclidean k Y ↔ HasFlat k o := by
  refine ⟨fun hs => hs.hasFlat o,?_⟩
  rintro ⟨f,hf,_⟩
  obtain ⟨P,e,_⟩ := h.flat_product hf
  exact ⟨FlatFiber P,inferInstance,⟨e⟩⟩

theorem SplitsLines.enlarge_at_vertex (h : SplitsLines Y) (ho : RadialCone o)
    {f : EuclideanSpace ℝ (Fin k) → Y} (hf : Isometry f) (h₀ : f 0 = o)
    (hx : RadialCone x) (hx' : x ∉ range f) : HasFlat (k+1) o := by
  subst o
  obtain ⟨_,⟨a,rfl⟩,ha⟩ :=
    hf.isClosedEmbedding.isClosed_range.exists_infDist_eq_dist ⟨f 0,mem_range_self _⟩ x
  have hmin (y) : dist x (f a) ≤ dist x (f y) := by
    rw [← ha]
    exact infDist_le_dist_of_mem (mem_range_self y)
  have hxa : x ≠ f a := fun he => hx' ⟨a,he.symm⟩
  obtain ⟨γ,hγ,hγ₀,hd⟩ := (h.vertex_on_flat hf ho a).line hx hxa
  have hz (y) : busemann γ (f y) = 0 := by
    have he := h.line_formula hγ (f y) (dist (f a) x)
    rw [hγ₀,hd,dist_comm (f y) x,dist_comm (f y) (f a),dist_comm (f a) x,
      h.projection hf hmin] at he
    exact (mul_eq_zero.mp (show 2 * dist x (f a) * busemann γ (f y) = 0 from
      by linarith only [he])).resolve_left (mul_ne_zero two_ne_zero (dist_ne_zero.mpr hxa))
  obtain ⟨e,he⟩ := h γ hγ
  have hs (y z) : dist (e (f y)).snd (e (f z)).snd^2 = dist y z ^ 2 := by
    have hq := prod_dist_sq (e (f y)) (e (f z))
    rw [e.dist_eq,hf.dist_eq,he,he,hz,hz,dist_self] at hq
    linarith only [hq]
  let u (b : EuclideanSpace ℝ (Fin (k+1))) : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 fun i => b i.succ
  let g (b : EuclideanSpace ℝ (Fin (k+1))) : WithLp 2 (ℝ × ZeroLevel (busemann γ)) :=
    WithLp.toLp 2 (b 0,(e (f (u b))).snd)
  refine ⟨e.symm ∘ g,e.symm.isometry.comp (Isometry.of_dist_eq fun y z => ?_),?_⟩
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq]
    change dist (y 0) (z 0)^2 + dist (e (f (u y))).snd (e (f (u z))).snd^2 = _
    rw [hs,EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq y,Fin.sum_univ_succ]
  · apply e.injective
    rw [Function.comp_apply,e.apply_symm_apply]
    apply WithLp.ofLp_injective 2
    exact Prod.ext ((he _).trans (hz _)).symm rfl

theorem SplitsLines.spine (h : SplitsLines Y) (ho : RadialCone o) (hk : ¬HasFlat (k+1) o) :
    ∃ j : ℕ, j ≤ k ∧ ∃ f : EuclideanSpace ℝ (Fin j) → Y, Isometry f ∧ f 0 = o ∧
      range f = {x | RadialCone x} := by
  have hmax : ∃ j : ℕ, j ≤ k ∧ HasFlat j o ∧ ¬HasFlat (j+1) o := by
    induction k with
    | zero => exact ⟨0,le_rfl,hasFlat_zero o,hk⟩
    | succ k ih =>
      by_cases hq : HasFlat (k+1) o
      · exact ⟨_,le_rfl,hq,hk⟩
      obtain ⟨j,hj,hj₀,hj₁⟩ := ih hq
      exact ⟨j,Nat.le_succ_of_le hj,hj₀,hj₁⟩
  obtain ⟨j,hj,⟨f,hf,h₀⟩,hn⟩ := hmax
  refine ⟨j,hj,f,hf,h₀,Set.ext fun x => ⟨?_,?_⟩⟩
  · rintro ⟨a,rfl⟩
    exact h.vertex_on_flat hf (h₀.symm ▸ ho) a
  · intro hx
    exact Classical.byContradiction fun he => hn (h.enlarge_at_vertex ho hf h₀ hx he)

end CheegerColding