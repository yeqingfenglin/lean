import KahlerRigidity.RichbergGeometry
import KahlerRigidity.LocalPSHBasic
import PoincareLib.Geometry.Riemannian.ScalarOperators.Hessian.Norm
import Mathlib.Topology.MetricSpace.ShrinkingLemma
import PoincareLib.Geometry.Manifold.ContDiff.CompactCutoff

/-!
# Local branches for Richberg approximation

After fixing a cutoff, choose the error in the smooth approximation
small compared with the strictness constant divided by the norm of its
Hessian. This permits a downward shift towards the outer boundary.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle
open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure
namespace KahlerRigidity.Richberg

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

set_option quotPrecheck false
local notation "TX" => TangentSpace (𝓡 m)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

open Metric

variable (K : ParallelComplexStructure D)

theorem compact_planeTrace_bound {S : Set X} (hS : IsCompact S)
    {f : X → ℝ} (hf : ContMDiff Iᵣ R ∞ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ v, |K.planeTrace f x v| ≤ C * g.inner x v v := by
  obtain ⟨b,hb⟩ := hS.exists_bound_of_continuousOn
    (D.contMDiff_hessian_normSq hf).continuous.sqrt.continuousOn
  refine ⟨2 * (|b| + 1), by positivity, ?_⟩
  intro x hx v
  have h := hb x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have h₁ := D.abs_hessian_quadratic_le_normSq (hf x) v
  have h₂ := D.abs_hessian_quadratic_le_normSq (hf x) (K.J x v)
  rw [K.isometry] at h₂
  have h₃ : 0 ≤ g.inner x v v := by
    by_cases he : v = 0
    · simp [he]
    exact (g.pos _ _ he).le
  have h₄ := mul_le_mul_of_nonneg_right (h.trans (le_abs_self b)) h₃
  apply (abs_add_le _ _).trans
  linarith only [h₁,h₂,h₃,h₄]

theorem make_branch {V : X → ℝ} {W : Set X} (ho : IsOpen W)
    {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ δ : ℝ, 0 < δ → ∃ φ : X → ℝ, ContMDiffOn Iᵣ R ∞ φ W ∧
      ∀ y ∈ W, |φ y - V y| < δ ∧ ∀ v, ε * g.inner y v v ≤ K.planeTrace φ y v)
    {U : Set X} (hUW : U ⊆ W) (hc : IsCompact (closure U))
    {χ : X → ℝ} (hs : ContMDiff Iᵣ R ∞ χ) (hχ : ∀ y, χ y ∈ Icc 0 1) :
    ∃ (a : ℝ) (f : X → ℝ), 0 < a ∧ ContMDiffOn Iᵣ R ∞ f U ∧
      ∀ y ∈ U, f y ≤ V y + 1 ∧ (χ y = 0 → f y ≤ V y) ∧
        (χ y = 1 → 1 < a * (f y - V y)) ∧
        ∀ v, v ≠ 0 → 0 < K.planeTrace f y v := by
  obtain ⟨C,hC,hb⟩ := compact_planeTrace_bound K hc hs
  obtain ⟨δ,hδ,hd⟩ := exists_between
    (show (0 : ℝ) < min (1/3) (ε / (4*C)) by positivity)
  have hδ₁ := (lt_min_iff.mp hd).1
  have hδ₂ := (lt_div_iff₀ (by positivity : 0 < 4*C)).mp (lt_min_iff.mp hd).2
  obtain ⟨φ,hφ,h⟩ := ha δ hδ
  refine ⟨δ⁻¹,fun y => φ y + (4*δ) * χ y - 2 * δ, inv_pos.mpr hδ, ?_,?_⟩
  · exact ((hφ.mono hUW).add (contMDiffOn_const.mul hs.contMDiffOn)).sub contMDiffOn_const
  intro y hy
  dsimp only
  obtain ⟨happrox,htrace⟩ := h y (hUW hy)
  obtain ⟨hl,hr⟩ := abs_lt.mp happrox
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [hr,hδ₁, mul_le_mul_of_nonneg_left (hχ y).2 hδ.le]
  · intro hz
    rw [hz]
    linarith
  · intro hone
    rw [hone, ← div_eq_inv_mul, lt_div_iff₀ hδ]
    linarith
  · intro v hv
    have h₁ : SmoothGerm m φ y :=
      (ho.eventually_mem (hUW hy)).mono fun _ Hz => hφ.contMDiffAt (ho.mem_nhds Hz)
    have h₂ : SmoothGerm m (fun z => (4*δ) * χ z) y :=
      Eventually.of_forall fun z => contMDiffAt_const.mul (hs z)
    have h₃ : SmoothGerm m (fun z => φ z + (4*δ) * χ z) y :=
      (h₁.and h₂).mono fun _ hz => hz.1.add hz.2
    have h₄ : SmoothGerm m (fun _ => 2*δ) y := Eventually.of_forall fun _ => contMDiffAt_const
    rw [K.planeTrace_sub h₃ h₄, K.planeTrace_add h₁ h₂, planeTrace_scale,
      planeTrace_constant, sub_zero]
    have hk := mul_le_mul_of_nonneg_left
      (abs_le.mp (hb y (subset_closure hy) v)).1 hδ.le
    linarith only [htrace v,hk,mul_lt_mul_of_pos_right hδ₂ (g.pos y v hv)]

end KahlerRigidity.Richberg
