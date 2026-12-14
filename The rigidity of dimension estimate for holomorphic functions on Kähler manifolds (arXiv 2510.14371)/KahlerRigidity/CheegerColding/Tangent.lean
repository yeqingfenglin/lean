import KahlerRigidity.CheegerColding.Infinity

/-!
# Tangents exist at every point of a limit at infinity

Separated configurations in the limit pull back to separated configurations
in the original space. Hence the same finite-net construction applies at
small scales on the limit. Euclideanity of a tangent at a regular point is a
separate geometric assertion.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter MeasureTheory Metric
open scoped Topology

variable {X Z Y Y' : Type*} [MetricSpace X] [MetricSpace Z] [MetricSpace Y] [MetricSpace Y']
  {p : X} {o q : Z} {y : Y} {y' : Y'}

/-- The small-scale approximation property is invariant under pointed
isometries of the tangent model. -/
theorem TangentAt.isometry (h : TangentAt q y) (E : Y ≃ᵢ Y') (he : E y = y') :
    TangentAt q y' := by
  subst y'
  intro R hR ε hε l hl
  obtain ⟨s,g,hs,hsl,hg,ha⟩ := h R hR ε hε l hl
  refine ⟨s,g ∘ E.symm,hs,hsl,by simp [hg],?_,?_⟩
  · intro a b ha' hb'
    have ha'' : dist (E.symm a) y ≤ R := by rw [← E.dist_eq, E.apply_symm_apply]; exact ha'
    have hb'' : dist (E.symm b) y ≤ R := by rw [← E.dist_eq, E.apply_symm_apply]; exact hb'
    have hd := ha.distortion (E.symm a) (E.symm b) ha'' hb''
    rw [E.symm.dist_eq] at hd
    exact hd
  · intro x hx
    simp only [Function.comp_apply,IsometryEquiv.symm_apply_apply] at hx ⊢
    obtain ⟨a,h₁,h₂⟩ := ha.dense x hx
    exact ⟨E a,by rw [E.dist_eq]; exact h₁,by simpa using h₂⟩

/-- Small-scale pointed compactness from scale-independent net bounds. -/
theorem exists_tangentAt_of_nets (q : Z)
    (hnets : ∀ R δ : ℝ, 0 < R → 0 < δ → δ ≤ R → ∃ N : ℕ, ∀ s : ℝ, 0 < s →
      ∃ z : Fin N → Z, (∀ a, dist (z a) q / s ≤ R) ∧
        ∀ x, dist x q / s ≤ R → ∃ a, dist x (z a) / s ≤ δ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y), TangentAt q y := by
  obtain ⟨Y,m,proper,y,hl⟩ := exists_scaleLimit_of_nets q
    (fun i => 1 / ((i : ℝ)+1)) (fun _ => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat hnets
  exact ⟨Y,m,proper,y,fun R hR ε hε l hl' => hl R hR ε hε (Set.Iio l) (gt_mem_nhds hl')⟩

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- Transfer the packing estimate to every center of the limit. No measure
on the limit itself is needed. -/
theorem AtInfinity.uniform_nets (hlim : AtInfinity p o)
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (q : Z) (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) (hd : δ ≤ R) :
    ∃ N : ℕ, ∀ s : ℝ, 0 < s → ∃ z : Fin N → Z, (∀ a, dist (z a) q / s ≤ R) ∧
      ∀ x, dist x q / s ≤ R → ∃ a, dist x (z a) / s ≤ δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((24 * R / δ)^(2*n))
  refine ⟨N,fun s hs => ?_⟩
  by_contra h
  obtain ⟨z,hz,hsep⟩ := separated_of_no_net q hR h
  obtain ⟨r,f,hr,_,_,ha⟩ := hlim (R*s + dist q o) (by positivity) (δ*s/2) (by positivity) 0
  have hrad (i : Fin N) : dist (z i) q ≤ R*s := (div_le_iff₀ hs).mp (hz i)
  have ho (i : Fin N) : dist (z i) o ≤ R*s + dist q o :=
    (dist_triangle _ q _).trans (add_le_add_left (hrad i) _)
  have hsmall : 0 < δ*s*r/4 := by positivity
  have hle : δ*s*r/4 ≤ 2*R*s*r := by
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hs.le) hr.le,
      mul_pos (mul_pos hR hs) hr]
  have hpack := packing_bound bg hf hpos (f q) (f ∘ z) hsmall hle (by
    intro i
    apply (div_le_iff₀ hr).mp
    have hu := (abs_le.mp (ha.distortion (z i) q (ho i)
      (le_add_of_nonneg_left (by positivity)))).2
    simp only [Function.comp_apply]
    linarith only [hu,hrad i,mul_le_mul_of_nonneg_right hd hs.le,mul_pos hR hs]) (by
    intro i j hij
    rw [show δ*s*r/4 + δ*s*r/4 = δ*s/2*r by ring, ← le_div_iff₀ hr]
    have hu := (abs_le.mp (ha.distortion (z i) (z j) (ho i) (ho j))).1
    simp only [Function.comp_apply]
    linarith only [hu,(lt_div_iff₀ hs).mp (hsep i j hij)])
  rw [Fintype.card_fin,show 3 * (2*R*s*r) / (δ*s*r/4) = 24 * R / δ by field_simp; ring] at hpack
  exact hN.not_ge hpack

/-- Every point admits a proper tangent. This includes singular points. -/
theorem exists_tangentAt (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (hlim : AtInfinity p o) (q : Z) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y), TangentAt q y :=
  exists_tangentAt_of_nets q (hlim.uniform_nets bg hf hpos q)

end KahlerRigidity.CheegerColding
