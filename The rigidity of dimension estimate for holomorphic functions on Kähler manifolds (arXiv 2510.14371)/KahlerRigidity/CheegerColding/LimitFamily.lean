import KahlerRigidity.CheegerColding.MovingCenter
import KahlerRigidity.Normalized

/-!
# Finite-dimensional families on a moving-center limit

Normalize a triangular family on each moving ball. Extract the functions
on one common subsequence and use point compactness separately for each
node. The limit is a linearly independent family of continuous functions.
No harmonicity or polynomiality is assumed here.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding.BlowDown

open Filter
open scoped Topology

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [ProperSpace E]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {d k : ℕ} (D : BlowDown X (0 : E))

/-- All functions in a finite family admit limits along the same subsequence. -/
theorem simultaneous (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A)
    (g : Fin k → ℕ → X → ℂ) (hg : ∀ j i, g j i ∈ growthSpace A p d)
    (hb : ∀ j i y, dist (D.center i) y ≤ D.scale i → ‖g j i y‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : Fin k → E → ℂ, ∀ j,
      TendstoLocallyUniformly (fun i z => g j (φ i) (D.sample (φ i) z)) (F j) atTop := by
  induction k with
  | zero => exact ⟨id,strictMono_id,Fin.elim0,fun j => Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨φ,hφ,F,hF⟩ := ih (fun j => g j.succ) (fun j => hg j.succ) (fun j => hb j.succ)
    obtain ⟨ψ,hψ,G,hG,_,_⟩ := D.compactness hc h hφ (f := g 0 ∘ φ)
      (fun i => hg 0 (φ i)) (fun i => hb 0 (φ i))
    refine ⟨φ ∘ ψ,hφ.comp hψ,Fin.cons G F,fun j => ?_⟩
    cases j using Fin.cases with
    | zero => exact hG
    | succ j =>
      rw [Fin.cons_succ]
      intro v hv z
      obtain ⟨W,hW,he⟩ := hF j v hv z
      exact ⟨W,hW,hψ.tendsto_atTop.eventually he⟩

/-- The limiting values at the selected nodes form a triangular matrix
with diagonal entries one. -/
theorem triangular_nodes (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A)
    {g : Fin k → ℕ → X → ℂ} {y : Fin k → ℕ → X}
    (hg : ∀ j i, g j i ∈ growthSpace A p d)
    (hb : ∀ j i w, dist (D.center i) w ≤ D.scale i → ‖g j i w‖ ≤ 1)
    (hy : ∀ j i, dist (D.center i) (y j i) ≤ D.scale i)
    (he : ∀ j i, g j i (y j i) = 1) (ht : ∀ j a, j < a → ∀ i, g j i (y a i) = 0)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {F : Fin k → E → ℂ}
    (hF : ∀ j, TendstoLocallyUniformly (fun i z => g j (φ i) (D.sample (φ i) z)) (F j) atTop)
    (hcont : ∀ j, Continuous (F j)) :
    ∃ z : Fin k → E, (∀ j, F j (z j) = 1) ∧ ∀ j a, j < a → F j (z a) = 0 := by
  have nodes (a : Fin k) : ∃ z, F a z = 1 ∧ ∀ j, j < a → F j z = 0 := by
    obtain ⟨ψ,_,z,hz⟩ := D.moving_points hc h p d hφ (y := y a ∘ φ) (fun i => hy a (φ i))
    have hev (j : Fin k) := hz (g j ∘ φ) (F j) (fun i => hg j (φ i))
      (fun i => hb j (φ i)) (hF j) (hcont j)
    refine ⟨z,?_,fun j hj => ?_⟩
    · have ha := hev a
      simp only [Function.comp_apply,he] at ha
      exact tendsto_nhds_unique ha tendsto_const_nhds
    · have ha := hev j
      simp only [Function.comp_apply,ht j a hj] at ha
      exact tendsto_nhds_unique ha tendsto_const_nhds
  choose z hz hz' using nodes
  exact ⟨z,hz,fun i j hij => hz' j i hij⟩

omit [NormedAddCommGroup E] [ProperSpace E] in
private theorem independent_at_nodes {F : Fin k → E → ℂ} {z : Fin k → E}
    (h₁ : ∀ i, F i (z i) = 1) (h₀ : ∀ i j, i < j → F i (z j) = 0) :
    LinearIndependent ℂ F := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c h i hi
  by_contra hne
  let t := s.filter (fun j => c j ≠ 0)
  have ht : t.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hne⟩⟩
  let j := t.max' ht
  have hj : j ∈ t := Finset.max'_mem _ ht
  obtain ⟨hjs,hjc⟩ := Finset.mem_filter.mp hj
  have hh := congrFun h (z j)
  rw [Finset.sum_apply,Pi.zero_apply,Finset.sum_eq_single_of_mem j hjs] at hh
  · exact hjc (by simpa only [Pi.smul_apply,smul_eq_mul,h₁,mul_one] using hh)
  · intro a ha hne'
    by_cases hca : c a = 0
    · simp [hca]
    have haj : a < j := lt_of_le_of_ne (Finset.le_max' t a
      (Finset.mem_filter.mpr ⟨ha,hca⟩)) hne'
    simp [h₀ a j haj]

variable [ProperSpace X]

/-- A sequence of subspaces of dimension at least `k` retains `k`
independent limits. Membership uses the same subsequence as the samples. -/
theorem varying_limit_family (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A)
    (p : X) (d : ℕ) (hcont : ∀ f ∈ A, Continuous f)
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ growthSpace A p d)
    (hk : ∀ i, k ≤ Module.finrank ℂ (V i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (f : Fin k → ℕ → X → ℂ)
        (F : Fin k → E → ℂ),
        LinearIndependent ℂ F ∧ (∀ j i, f j i ∈ V (φ i)) ∧
        (∀ j, TendstoLocallyUniformly (fun i z => f j i (D.sample (φ i) z)) (F j) atTop) ∧
        (∀ j, Continuous (F j)) ∧ (∀ j x, ‖F j x‖ ≤ (2+‖x‖)^d) ∧
        (∀ j i y, dist (D.center (φ i)) y ≤ D.scale (φ i) → ‖f j i y‖ ≤ 1) := by
  have normalized (i : ℕ) : ∃ (g : Fin k → X → ℂ) (y : Fin k → X),
      (∀ j, g j ∈ V i) ∧ (∀ j, dist (D.center i) (y j) ≤ D.scale i) ∧
      (∀ j x, dist (D.center i) x ≤ D.scale i → ‖g j x‖ ≤ 1) ∧
      (∀ j, g j (y j) = 1) ∧ (∀ j a, j < a → g j (y a) = 0) := by
    have hVi : V i ≤ growthSpace A (D.center i) d := by
      rw [growthSpace_center_eq A (D.center i) p]
      exact hV i
    exact normalized_subfamily (h _) hcont (D.pos i) hVi (hk i)
  choose f y hf hy hb he ht using normalized
  let g := fun j i => f i j
  have hg (j : Fin k) (i : ℕ) : g j i ∈ growthSpace A p d := hV i (hf i j)
  obtain ⟨φ,hφ,F,hF⟩ := D.simultaneous hc h g hg (fun j i => hb i j)
  have hlim (j : Fin k) := D.limit_estimates hc h hφ (f := g j ∘ φ)
    (fun i => hg j (φ i)) (fun i => hb (φ i) j) (hF j)
  obtain ⟨z,hz,hz'⟩ := D.triangular_nodes hc h (g := g) (y := fun j i => y i j)
    hg (fun j i => hb i j) (fun j i => hy i j) (fun j i => he i j)
    (fun j a hja i => ht i j a hja) hφ hF (fun j => (hlim j).1)
  exact ⟨φ,hφ,fun j => g j ∘ φ,F,independent_at_nodes hz hz',fun j i => hf (φ i) j,
    hF,fun j => (hlim j).1,fun j => (hlim j).2,fun j i => hb (φ i) j⟩

/-- The limiting family retains the full finrank of the fixed growth space
and a common system of approximating maps. -/
theorem limit_family (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A)
    (p : X) (d : ℕ) (hcont : ∀ f ∈ A, Continuous f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (f : Fin (Module.finrank ℂ (growthSpace A p d)) → ℕ → X → ℂ)
        (F : Fin (Module.finrank ℂ (growthSpace A p d)) → E → ℂ),
        LinearIndependent ℂ F ∧ (∀ j i, f j i ∈ growthSpace A p d) ∧
        (∀ j, TendstoLocallyUniformly (fun i z => f j i (D.sample (φ i) z)) (F j) atTop) ∧
        (∀ j, Continuous (F j)) ∧ (∀ j x, ‖F j x‖ ≤ (2+‖x‖)^d) ∧
        (∀ j i y, dist (D.center (φ i)) y ≤ D.scale (φ i) → ‖f j i y‖ ≤ 1) :=
  D.varying_limit_family hc h p d hcont (fun _ => growthSpace A p d)
    (fun _ => le_rfl) (fun _ => le_rfl)

end KahlerRigidity.CheegerColding.BlowDown
