import Applications.OrderCheck

/-!
# The zero function, degree zero and the absence of real variables

Give Definition 2.1 an extended value at the zero function. Also state
Lemma 2.9 and Remarks 2.10 and 2.11 for every nonnegative input. The mixed
Laplacian imposes no constraint in the absence of real variables.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open PoincareMT KahlerRigidity.Liu KahlerRigidity.PaperMixed
open scoped Manifold ContDiff

namespace KahlerRigidity.PaperSupplement

section Order

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Extended vanishing order. On a connected manifold with a compatible
atlas and the intrinsic distance, the finite branch is the actual maximum
by `maximum_iff_nonzero`. -/
def orderAt (D : LeviCivitaData g) (p : X) (f : holomorphicAlgebra n (X:=X)) :
    WithTop ℕ := by
  classical
  exact if f = 0 then ⊤ else ↑(covariantOrder D p f.val)

omit [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
@[simp] theorem orderAt_eq_top (p : X) (f : holomorphicAlgebra n (X:=X)) :
    orderAt D p f = ⊤ ↔ f = 0 := by
  classical
  by_cases h : f = 0 <;> simp [orderAt,h]

/-- The covariant cutoff characterizes the extended order for every
holomorphic function, including zero. -/
theorem covariantVanishing_iff_le_orderAt (ha : K.AtlasCompatible n)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (p : X) (f : holomorphicAlgebra n (X:=X)) (j : ℕ) :
    CovariantVanishing D p f.val j ↔ (j : WithTop ℕ) ≤ orderAt D p f := by
  classical
  by_cases hf : f = 0
  · rw [K.covariantVanishing_iff ha (K.real_dimension_of_atlas ha p) hd,
      (orderAt_eq_top p f).mpr hf]
    simp [hf]
  rw [orderAt,if_neg hf,Nat.cast_le]
  have h := (maximum_iff_nonzero K ha hd p f).mpr hf
  exact ⟨fun hj => h.2 hj,fun hj =>
    ⟨fun i hi => h.1.1 i (hi.trans_le hj),fun i hi => h.1.2 i (hi.trans_le hj)⟩⟩

/-- The order estimate of Theorem 2.4, with the zero case stated
separately. Injectivity in that theorem is on the entire space. -/
theorem theorem_2_4_order (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X) (f : holomorphicAlgebra n (X:=X))
    (hg : (exponents p f.val).Nonempty) :
    (f = 0 ∧ orderAt D p f = ⊤) ∨
      (f ≠ 0 ∧ ∃ j : ℕ, orderAt D p f = ↑j ∧ (j : ℝ) ≤ sInf (exponents p f.val)) := by
  classical
  by_cases hf : f = 0
  · exact .inl ⟨hf,(orderAt_eq_top _ _).mpr hf⟩
  have h := (K.theorem_2_4_covariant ha (K.real_dimension_of_atlas ha p) hc hd hb p 0).1
    f hf hg
  exact .inr ⟨hf,_,if_neg hf,h.2⟩

end Order

/-- Lemma 2.9 for all parameters. The second binomial is absent if q = 0. -/
theorem lemma_2_9_all (p q d : ℕ) :
    Module.finrank ℂ (mixedSpace p q d) =
      (p+q+d).choose (p+q) - if q = 0 then 0 else (p+q+d-2).choose (p+q) := by
  by_cases hq : q = 0
  · rw [if_pos hq,Nat.sub_zero,full_space (.inl hq),Nat.choose_symm_add]
  rw [if_neg hq,lemma_2_9 p (Nat.pos_of_ne_zero hq)]

/-- Evaluation at the unique complex coordinate is injective. -/
theorem harmonic_dimension (q d : ℕ) :
    Module.finrank ℂ (harmonicSpace q d) = Module.finrank ℂ (mixedSpace 0 q d) := by
  apply LinearMap.finrank_range_of_inj
  intro f g h
  apply Subtype.ext
  funext z
  rw [Subsingleton.elim z 0]
  exact h

/-- Remark 2.10, also covering the point with its constant functions. -/
theorem remark_2_10_all (q d : ℕ) :
    Module.finrank ℂ (harmonicSpace q d) =
      if q = 0 then 1 else (q+d).choose q - (q+d-2).choose q := by
  by_cases hq : q = 0
  · simp [harmonic_dimension,lemma_2_9_all,hq]
  rw [if_neg hq,remark_2_10 (Nat.pos_of_ne_zero hq)]

/-- A bound for Remark 2.11(ii) valid at every degree. Use the full
polynomial growth exponent when the real factor is a point. -/
theorem remark_2_11_ii_all (p q d : ℕ) :
    Module.finrank ℂ (mixedSpace p q d) ≤
      if q = 0 then (d+1)^p else 2^(p+q) * (max 1 d)^(p+q-1) := by
  by_cases hq : q = 0
  · rw [if_pos hq,lemma_2_9_all,if_pos hq,Nat.sub_zero,hq,Nat.add_zero]
    simpa only [show p+d+1-p = d+1 by omega] using Nat.choose_le_sub_pow (p+d) p
  rw [if_neg hq]
  by_cases hd : 0 < d
  · rw [max_eq_right hd]
    exact remark_2_11_ii p (Nat.pos_of_ne_zero hq) hd
  have he : d = 0 := by omega
  rw [he,full_space (.inr (by decide)),Nat.choose_zero_right]
  exact Nat.succ_le_of_lt (by positivity)

/-- Remark 2.11(i) follows from the same estimate with p = 0. -/
theorem remark_2_11_i_all (q d : ℕ) :
    Module.finrank ℂ (harmonicSpace q d) ≤ 2^q * (max 1 d)^(q-1) := by
  rw [harmonic_dimension]
  by_cases hq : q = 0
  · simp [lemma_2_9_all,hq]
  simpa [hq] using remark_2_11_ii_all 0 q d

end KahlerRigidity.PaperSupplement
