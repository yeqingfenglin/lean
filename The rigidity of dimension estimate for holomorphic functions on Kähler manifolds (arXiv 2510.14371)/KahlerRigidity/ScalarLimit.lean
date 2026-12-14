import KahlerRigidity.Normalized
import KahlerRigidity.Manifold

/-! # From scalar compactness to the subspace in Lemma 4.1

Only a scalar convergence theorem, point compactness and harmonicity are
used here. We choose normalized functions on each ball, extract a common
subsequence by induction and prove independence and degree control in
the limit. No basis, dimension or degree is prescribed for the limit.
-/

noncomputable section
namespace KahlerRigidity

open MvPolynomial Filter MeasureTheory
open scoped Topology

section Approximation
variable {X σ : Type*} {s : Finset σ} {u : ℕ → (σ → ℂ) → X}
  {f g : ℕ → X → ℂ} {P Q : MvPolynomial σ ℂ}

theorem Approximates.subseq (h : Approximates s u f P) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : Approximates s (u ∘ φ) (f ∘ φ) P := by
  intro v hv z hz
  obtain ⟨W,hW,he⟩ := h v hv z hz
  exact ⟨W,hW,hφ.tendsto_atTop.eventually he⟩

theorem Approximates.add (h : Approximates s u f P) (k : Approximates s u g Q) :
    Approximates s u (f+g) (P+Q) := by
  simpa only [Approximates,map_add,Pi.add_def] using TendstoLocallyUniformlyOn.add h k

theorem Approximates.smul (a : ℂ) (h : Approximates s u f P) :
    Approximates s u (a • f) (a • P) := by
  have hc : TendstoLocallyUniformlyOn (fun _ : ℕ => fun _ : σ → ℂ => a)
      (fun _ => a) atTop (mixedDomain s) :=
    (tendsto_const_nhds.tendstoUniformlyOn_const _).tendstoLocallyUniformlyOn
  simpa only [Approximates,smul_eval,Pi.smul_def,Pi.mul_def,smul_eq_mul] using!
    hc.mul₀ h continuousOn_const P.continuous_eval.continuousOn

theorem Approximates.zero (s : Finset σ) (u : ℕ → (σ → ℂ) → X) :
    Approximates s u 0 0 := by
  simp only [Approximates,Pi.zero_apply,map_zero]
  exact (tendsto_const_nhds.tendstoUniformlyOn_const _).tendstoLocallyUniformlyOn

end Approximation

variable {X : Type*} [MetricSpace X] {A : Subalgebra ℂ (X → ℂ)} {p : X} {n d k : ℕ}

/-- Scalar version of the external compactness input in §4. The rescaled
unit balls have radii rᵢ in the original metric. The point condition is the
convergence of locally uniformly convergent functions at moving points of
a subsequence. It is imposed separately from function compactness. -/
structure ScalarCompactness (A : Subalgebra ℂ (X → ℂ)) (p : X) (n d : ℕ) where
  m : ℕ
  fewer : m < n
  realVars : Finset (Option (Fin m))
  distinguished : none ∈ realVars
  radius : ℕ → ℝ
  pos : ∀ i, 0 < radius i
  sample : ℕ → (Option (Fin m) → ℂ) → X
  bounds : ∀ z ∈ mixedDomain realVars, ∀ᶠ i in atTop,
    dist p (sample i z) ≤ radius i * (2 + ‖z‖)
  functions : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ f : ℕ → X → ℂ,
    (∀ i, f i ∈ growthSpace A p d) → (∀ i y, dist p y ≤ radius (φ i) → ‖f i y‖ ≤ 1) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ P, Approximates realVars (sample ∘ φ ∘ ψ) (f ∘ ψ) P
  points : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ y : ℕ → X,
    (∀ i, dist p (y i) ≤ radius (φ i)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ z ∈ mixedDomain realVars,
      ∀ (f : ℕ → X → ℂ) P, (∀ i, f i ∈ growthSpace A p d) →
        (∀ i w, dist p w ≤ radius (φ i) → ‖f i w‖ ≤ 1) →
        Approximates realVars (sample ∘ φ) f P →
        Tendsto (fun i => f (ψ i) (y (ψ i))) atTop (𝓝 (eval z P))
  harmonic : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ j : ℕ, j = d ∨ j = 2*d →
    ∀ (f : ℕ → X → ℂ), (∀ i, f i ∈ growthSpace A p j) → ∀ P,
    Approximates realVars (sample ∘ φ) f P →
    ∀ z ∈ mixedDomain realVars, euclideanLap realVars (fun w => eval w P) z = 0

namespace ScalarCompactness

variable (L : ScalarCompactness A p n d)

/-- Extract a common subsequence for any finite family from scalar compactness. -/
theorem simultaneous (g : Fin k → ℕ → X → ℂ)
    (hg : ∀ j i, g j i ∈ growthSpace A p d)
    (hb : ∀ j i y, dist p y ≤ L.radius i → ‖g j i y‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : Fin k → MvPolynomial (Option (Fin L.m)) ℂ,
      ∀ j, Approximates L.realVars (L.sample ∘ φ) (g j ∘ φ) (P j) := by
  induction k with
  | zero => exact ⟨id,strictMono_id,Fin.elim0,fun j => Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨φ,hφ,P,hP⟩ := ih (fun j => g j.succ) (fun j => hg j.succ) (fun j => hb j.succ)
    obtain ⟨ψ,hψ,Q,hQ⟩ := L.functions φ hφ (g 0 ∘ φ)
      (fun i => hg 0 (φ i)) (fun i => hb 0 (φ i))
    refine ⟨φ ∘ ψ,hφ.comp hψ,Fin.cons Q P,fun j => ?_⟩
    cases j using Fin.cases with
    | zero => exact hQ
    | succ j =>
      rw [Fin.cons_succ]
      exact (hP j).subseq hψ

/-- Triangular node evaluations survive the limit even when different
nodes require different subsequences. -/
theorem independent {g : Fin k → ℕ → X → ℂ} {y : Fin k → ℕ → X}
    (hg : ∀ j i, g j i ∈ growthSpace A p d)
    (hb : ∀ j i w, dist p w ≤ L.radius i → ‖g j i w‖ ≤ 1)
    (hy : ∀ j i, dist p (y j i) ≤ L.radius i)
    (he : ∀ j i, g j i (y j i) = 1) (ht : ∀ j a, j < a → ∀ i, g j i (y a i) = 0)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : Fin k → MvPolynomial (Option (Fin L.m)) ℂ}
    (hP : ∀ j, Approximates L.realVars (L.sample ∘ φ) (g j ∘ φ) (P j)) :
    LinearIndependent ℂ P := by
  have nodes (a : Fin k) : ∃ z, eval z (P a) = 1 ∧ ∀ j, j < a → eval z (P j) = 0 := by
    obtain ⟨ψ,_,z,_,hz⟩ := L.points φ hφ (y a ∘ φ) (fun i => hy a (φ i))
    have h (j : Fin k) := hz (g j ∘ φ) (P j) (fun i => hg j (φ i))
      (fun i => hb j (φ i)) (hP j)
    refine ⟨z, ?_,fun j hj => ?_⟩
    · have ha := h a
      simp only [Function.comp_apply,he] at ha
      exact tendsto_nhds_unique ha tendsto_const_nhds
    · have ha := h j
      simp only [Function.comp_apply,ht j a hj] at ha
      exact tendsto_nhds_unique ha tendsto_const_nhds
  choose z hz hz' using nodes
  exact independent_of_triangular hz (fun i j hij => hz' j i hij)

variable [ProperSpace X]

include L in
/-- The same-dimensional polynomial subspace of Lemma 4.1 is constructed
from scalar input. All degree estimates use three-circle comparison. -/
theorem toLiuLimit (h : ThreeCircle p A) (hc : ∀ f ∈ A, Continuous f) :
    Nonempty (LiuLimit A p n d) := by
  let k := Module.finrank ℂ (growthSpace A p d)
  choose f y hf hy hb he ht using fun i => normalized_family h hc (L.pos i) (le_refl k)
  let g := fun j i => f i j
  obtain ⟨φ,hφ,P,hP⟩ := L.simultaneous g (fun j i => hf i j) (fun j i => hb i j)
  have hi := L.independent (y := fun j i => y i j) (g := g) (fun j i => hf i j)
    (fun j i => hb i j) (fun j i => hy i j) (fun j i => he i j)
    (fun j a hja i => ht i j a hja) hφ hP
  let V := Submodule.span ℂ (Set.range P)
  refine ⟨⟨L.m,L.fewer,L.realVars,L.distinguished,L.sample ∘ φ,V,?_,?_,?_,L.harmonic φ hφ⟩⟩
  · rw [show Module.finrank ℂ V = Fintype.card (Fin k) from finrank_span_eq_card hi,
      Fintype.card_fin]
  · have hV : V ≤ restrictTotalDegree _ ℂ d := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply (mem_restrictTotalDegree ..).mpr
      exact degree_of_normalized_limit h (fun i => hf (φ i) j)
        (fun i => L.pos (φ i)) (fun z hz => hφ.tendsto_atTop.eventually (L.bounds z hz))
        zero_lt_one (fun i => hb (φ i) j) (hP j)
    exact fun Q hQ => (mem_restrictTotalDegree ..).mp (hV hQ)
  · intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem Q hQ =>
      obtain ⟨j,rfl⟩ := hQ
      exact ⟨_,fun i => hf (φ i) j,hP j⟩
    | zero => exact ⟨0,fun _ => (growthSpace A p d).zero_mem,Approximates.zero _ _⟩
    | add Q R _ _ h₁ h₂ =>
      obtain ⟨a,ha,ha'⟩ := h₁
      obtain ⟨b,hb,hb'⟩ := h₂
      exact ⟨a+b,fun i => (growthSpace A p d).add_mem (ha i) (hb i),ha'.add hb'⟩
    | smul a Q _ h₁ =>
      obtain ⟨b,hb,hb'⟩ := h₁
      exact ⟨a • b,fun i => (growthSpace A p d).smul_mem a (hb i),hb'.smul a⟩

end ScalarCompactness

/-- Theorems 1.8 and 1.9 given scalar compactness, three-circle comparison
and the geometric implication from maximal volume growth to uniformization. -/
theorem second_rigidity_of_scalar_compactness [ProperSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → ℂ) X] {μ : Measure X}
    (h : ThreeCircle p (holomorphicAlgebra n))
    (collapse : ¬MaximalVolumeGrowth μ n →
      Nonempty (ScalarCompactness (holomorphicAlgebra n) p n d))
    (uniformization : MaximalVolumeGrowth μ n → BiholomorphicToSpace n X)
    (hdim : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth μ n ∧ BiholomorphicToSpace n X := by
  apply second_rigidity_of_limit_alternative n _ uniformization hdim
  intro hc
  obtain ⟨L⟩ := collapse hc
  exact L.toLiuLimit h (fun f hf => MDifferentiable.continuous hf)

end KahlerRigidity
