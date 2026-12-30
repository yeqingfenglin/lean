import Applications.RigidityTheorems
import KahlerRigidity.FlatCurve
import KahlerRigidity.SectionalRigidity

/-!
# Curvature bounds in Definitions 1.1 and 6.1 and the three questions in Section 6

The questions are propositions at a specified order. Their universal
closures in the order give the existential-order formulations of the
paper. We prove the order-one case in every dimension and all orders
in complex dimension one.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT
open scoped Manifold ContDiff

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

section Curvature

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Definition 6.1 in real tangent notation, including the zero vector. -/
def SectionalLowerBound (c : ℝ) : Prop :=
  ∀ x (u : TangentSpace (𝓡 m) x),
    c * (g.inner x u u)^2 ≤ D.curvatureTensor x u (K.J x u) u (K.J x u)

/-- The complex inner product on the tangent space, linear in its first slot. -/
def hermitianPair (x : X) (u v : TangentSpace (𝓡 m) x) : ℂ :=
  ⟨g.inner x u v,-g.inner x (K.J x u) v⟩

theorem hermitianPair_J (x : X) (u v : TangentSpace (𝓡 m) x) :
    K.hermitianPair x (K.J x u) v = Complex.I * K.hermitianPair x u v := by
  apply Complex.ext <;> simp [hermitianPair,K.sq]

theorem hermitianPair_symm (x : X) (u v : TangentSpace (𝓡 m) x) :
    K.hermitianPair x u v = starRingEnd ℂ (K.hermitianPair x v u) := by
  apply Complex.ext
  · exact g.symm x u v
  simp [hermitianPair,K.skew x u v,g.symm x u (K.J x v)]

theorem hermitianPair_self (x : X) (u : TangentSpace (𝓡 m) x) :
    K.hermitianPair x u u = (g.inner x u u : ℂ) := by
  have h := K.skew x u u
  rw [g.symm x u (K.J x u)] at h
  exact Complex.ext rfl (show -g.inner x (K.J x u) u = 0 by linarith)

/-- Definition 1.1 with its two normalization terms. -/
def BisectionalLowerBound (c : ℝ) : Prop :=
  ∀ x (u v : TangentSpace (𝓡 m) x),
    c * (g.inner x u u * g.inner x v v + Complex.normSq (K.hermitianPair x u v)) ≤
      D.curvatureTensor x u (K.J x u) v (K.J x v)

theorem bisectionalLowerBound_zero :
    K.BisectionalLowerBound 0 ↔ K.NonnegativeBisectional := by
  simp only [BisectionalLowerBound,NonnegativeBisectional,zero_mul]

theorem sectionalLowerBound_of_bisectionalLowerBound {c : ℝ}
    (h : K.BisectionalLowerBound c) : K.SectionalLowerBound (2*c) := by
  intro x u
  have hb := h x u u
  rw [K.hermitianPair_self,Complex.normSq_ofReal] at hb
  exact le_trans (by apply le_of_eq; ring) hb

theorem sectionalLowerBound_iff (c : ℝ) :
    K.SectionalLowerBound c ↔ ∀ x (u : TangentSpace (𝓡 m) x),
      u ≠ 0 → c ≤ D.sectionalCurvature x u (K.J x u) := by
  have he (x : X) (u : TangentSpace (𝓡 m) x) :
      D.sectionalCurvature x u (K.J x u) =
        D.curvatureTensor x u (K.J x u) u (K.J x u) / (g.inner x u u)^2 := by
    have hs := K.skew x u u
    rw [g.symm x (K.J x u)] at hs
    have horth : g.inner x u (K.J x u) = 0 := by linarith
    unfold LeviCivitaData.sectionalCurvature
    rw [horth,K.isometry,zero_pow (by decide : 2 ≠ 0),sub_zero,pow_two]
  constructor
  · intro h x u hu
    rw [he,le_div_iff₀ (pow_pos (g.pos x u hu) 2)]
    exact h x u
  intro h x u
  by_cases hu : u = 0
  · subst u
    simp [D.curvatureTensor_zero_first]
  have hh := h x u hu
  rwa [he,le_div_iff₀ (pow_pos (g.pos x u hu) 2)] at hh

theorem sectionalLowerBound_of_bisectional (hb : K.NonnegativeBisectional) :
    K.SectionalLowerBound 0 :=
  fun x u => by rw [zero_mul]; exact hb x u u

/-- In real dimension two all complex lines agree. -/
theorem bisectional_of_sectional_curve (hm : m = 2)
    (hs : K.SectionalLowerBound 0) : K.NonnegativeBisectional := by
  subst m
  intro x u v
  by_cases hu : u = 0
  · subst u
    simp [D.curvatureTensor_zero_first]
  obtain ⟨a,b,rfl⟩ := K.curve_tangent_coordinates x u hu v
  have hn := hs x u
  rw [zero_mul] at hn
  have he : K.J x (a • K.J x u + b • u) = (-a) • u + b • K.J x u := by
    rw [map_add,map_smul,map_smul,K.sq,neg_smul,smul_neg]
  rw [he]
  simp only [D.curvatureTensor_add_third,D.curvatureTensor_add_last,
    D.curvatureTensor_smul_third,D.curvatureTensor_smul_last,D.curvatureTensor_zero_last,
    D.curvatureTensor_swap_last x u (K.J x u) (K.J x u) u]
  refine (mul_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)) hn).trans_eq ?_
  ring

end Curvature

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

section Questions
variable (n d : ℕ) [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

/-- Question 6.3, the first rigidity threshold for sectional curvature. -/
def Question_6_3 : Prop :=
  K.AtlasCompatible n → MetricComplete g → (∀ x y, dist x y = (g.edist x y).toReal) →
    K.SectionalLowerBound 0 → 1 ≤ d → ∀ p : X,
      N₂ n d + 1 ≤ Module.finrank ℂ (O n p d) → FlatAt n p

/-- Question 6.4, the volume threshold for sectional curvature. -/
def Question_6_4 [MeasurableSpace X] [BorelSpace X] : Prop :=
  K.AtlasCompatible n → MetricComplete g → (∀ x y, dist x y = (g.edist x y).toReal) →
    K.SectionalLowerBound 0 → 1 ≤ d → ∀ p : X,
      N₃ n d + 1 ≤ Module.finrank ℂ (O n p d) → MaximalVolumeGrowth g.volumeMeasure n

/-- Question 6.5, the second rigidity threshold for sectional curvature. -/
def Question_6_5 : Prop :=
  K.AtlasCompatible n → MetricComplete g → (∀ x y, dist x y = (g.edist x y).toReal) →
    K.SectionalLowerBound 0 → 1 ≤ d → ∀ p : X,
      N₃ n d + 1 ≤ Module.finrank ℂ (O n p d) → BiholomorphicToSpace n X

end Questions

section OrderOne

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

/-- At order one the first threshold already gives equality in Theorem 6.2. -/
theorem question_6_3_order_one : K.Question_6_3 n 1 := by
  intro ha hc hd hs hd₁ p hsize
  obtain ⟨hle,heq⟩ := K.theorem_6_2 ha (K.real_dimension_of_atlas ha p) hc hd
    ((K.sectionalLowerBound_iff 0).mp hs) hd₁ p
  apply heq.mp
  simp only [N₂,N₁,Nat.sub_self,Nat.choose_zero_right,Nat.choose_one_right] at hle hsize ⊢
  omega

/-- The second threshold at order one also gives equality. The vanishing
curvature conclusion lets us apply both bisectional results. -/
private theorem bisectional_at_order_one (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hs : K.SectionalLowerBound 0) {p : X}
    (hsize : N₃ n 1 + 1 ≤ Module.finrank ℂ (O n p 1)) :
    K.NonnegativeBisectional := by
  let _ := noncompact_of_threshold hsize
  have hdim := K.real_dimension_of_atlas ha p
  have hsec := (K.sectionalLowerBound_iff 0).mp hs
  have hle := (K.theorem_6_2 ha hdim hc hd hsec (d:=1) le_rfl p).1
  have heq : Module.finrank ℂ (O n p 1) = N₁ n 1 := by
    simp only [N₁,N₃,Nat.choose_one_right] at hle hsize ⊢
    omega
  have hz := K.curvature_zero_of_maximal_sectional ha hdim hc hd hsec le_rfl heq
  exact fun x u v => (hz x u (K.J x u) v (K.J x v)).ge

theorem question_6_4_order_one [MeasurableSpace X] [BorelSpace X] :
    K.Question_6_4 n 1 := by
  intro ha hc hd hs _ p hsize
  exact K.theorem_1_8_paper ha hc hd (K.bisectional_at_order_one ha hc hd hs hsize) hsize

theorem question_6_5_order_one : K.Question_6_5 n 1 := by
  intro ha hc hd hs _ p hsize
  exact K.theorem_1_9 ha hc hd (K.bisectional_at_order_one ha hc hd hs hsize) hsize

end OrderOne

section Curves

variable [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) 1 X]

theorem question_6_3_curve (d : ℕ) : K.Question_6_3 1 d := by
  intro ha hc hd hs hpos p hsize
  have hb := K.bisectional_of_sectional_curve (K.real_dimension_of_atlas ha p) hs
  exact (K.theorem_1_6_paper ha hc hd hb le_rfl hpos hsize).2

theorem question_6_4_curve [MeasurableSpace X] [BorelSpace X] (d : ℕ) :
    K.Question_6_4 1 d := by
  intro ha hc hd hs _ p hsize
  have hb := K.bisectional_of_sectional_curve (K.real_dimension_of_atlas ha p) hs
  exact K.theorem_1_8_paper ha hc hd hb hsize

theorem question_6_5_curve (d : ℕ) : K.Question_6_5 1 d := by
  intro ha hc hd hs _ p hsize
  have hb := K.bisectional_of_sectional_curve (K.real_dimension_of_atlas ha p) hs
  exact K.theorem_1_9 ha hc hd hb hsize

end Curves

end KahlerRigidity.Liu.ParallelComplexStructure
