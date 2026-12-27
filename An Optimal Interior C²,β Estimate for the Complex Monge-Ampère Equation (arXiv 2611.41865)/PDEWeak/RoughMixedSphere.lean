import PDEWeak.RoughMixedTests
/-!
# Infinitesimal ellipsoidal lower bound

Apply spherical comparison in coordinates adapted to the fixed matrix.
The scale is uniform on the compact support of a single test function.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Metric MeasureTheory Set Filter Laplacian InnerProductSpace InteriorCMA TopologicalSpace
open scoped Topology ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak.RoughMixed
variable {n : ℕ} [NeZero n]
local notation "X" => ComplexModel n

omit [NeZero n] in
private theorem uniform_ellipsoids {K : Set X} {g : X → ℝ} {ε : ℝ} {S : Set X} (hS : IsOpen S)
    (hg : Continuous g) (hK : IsCompact K) (hz : K ⊆ S)
    (A : X ≃L[ℝ] X) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ∀ x ∈ closedBall (0:X) δ,
      p + A x ∈ S ∧ g p - ε < g (p + A x) := by
  let F (w : X × X) := w.1 + A w.2
  let V := {w : X × X | F w ∈ S ∧ g w.1 - ε < g (F w)}
  have hF : Continuous F := by unfold F; fun_prop
  have hV : IsOpen V := by
    exact (hS.preimage hF).inter
      (isOpen_lt ((hg.comp continuous_fst).sub continuous_const) (hg.comp hF))
  have hsub : K ×ˢ ({0} : Set X) ⊆ V := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    have hx' : x = 0 := hx
    simp only [V,mem_ofPred_eq,F,hx',map_zero,add_zero]
    exact ⟨hz hp,sub_lt_self _ hε⟩
  obtain ⟨U,W,_,hW,hU,h0,hUW⟩ := generalized_tube_lemma
    hK isCompact_singleton hV hsub
  obtain ⟨δ,hδ,hδW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hW.mem_nhds (h0 (mem_singleton _)))
  exact ⟨δ,hδ,fun p hp x hx => hUW (a := (p,x)) ⟨hU hp,hδW hx⟩⟩

theorem Subsolution.ellipsoid_lower {Ω : Opens X} {u g : X → ℝ} {φ : X → ℝ} {ε : ℝ}
    (h : Subsolution Ω u (fun z => g z ^ n))
    (hu : Continuous u) (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z)
    {M : Herm n} (hM : M.PosDef) (hdet : M.det = 1) (A : X ≃L[ℝ] X)
    (hA : ∀ (v : X → ℝ) (p y : X), ContDiffAt ℝ 2 v (p + A y) →
      Δ (fun x => v (p + A x)) y = 4 * (M * complexHessian v (p + A y)).trace.re)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ (Ω : Set X)) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ tsupport φ,
      g p - ε ≤ (sphereMean (fun x => u (p + A x)) t 0 - u p) / t^2 := by
  have hn := NeZero.pos n
  have hpos : (0:ℝ) < 4 * n := by positivity
  obtain ⟨δ,hδ,hsmall⟩ := uniform_ellipsoids Ω.isOpen hg hc hs A hε
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  intro p hp
  have hv : Continuous (fun x => u (p + A x)) := by fun_prop
  have hh := sphere_lower_of_upper_tests (c := g p - ε) hv ht.1
  simp only [map_zero, add_zero] at hh
  rw [le_div_iff₀ (pow_pos ht.1 2), le_sub_iff_add_le']
  apply hh
  intro x hx ψ hψ he hle
  obtain ⟨hmem,hgψ⟩ := hsmall p hp x
    (closedBall_subset_closedBall ht.2.le (ball_subset_closedBall hx))
  exact (mul_lt_mul_of_pos_left hgψ hpos).trans_le
    (h.viscosity_laplacian hn hu hg hg0 hM hdet A hA hmem hψ he hle)

end PDEWeak.RoughMixed
