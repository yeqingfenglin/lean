import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Option

open Filter
open scoped Topology

/-!
# Recovering the coefficients of a convergent family

This is the finite-dimensional step leading to (6.2) in Section 6
of Gang Liu's uniformization paper. The sample points need not be
continuous in either variable, and no uniform bound on the coefficients
is assumed.
-/

noncomputable section
set_option autoImplicit false

namespace LiuUniformization

variable {ι X Y : Type*} [Fintype ι]

/-- If the limiting family is linearly independent, convergence of the
linear combinations determines every coefficient. -/
theorem coefficient_limit {u : ℕ → ι → X → ℂ} {q : ℕ → Y → X}
    {v : ι → Y → ℂ} {C : ℕ → ι → ℂ} {a : ι → ℂ}
    (hv : LinearIndependent ℂ v)
    (hlim : ∀ i y, Tendsto (fun k => u k i (q k y)) atTop (𝓝 (v i y)))
    (h : ∀ y, Tendsto (fun k => ∑ i, C k i * u k i (q k y)) atTop (𝓝 (∑ i, a i * v i y))) :
    ∀ i, Tendsto (fun k => C k i) atTop (𝓝 (a i)) := by
  have hsmall (y : Y) :
      Tendsto (fun k => ∑ i, (C k i - a i) * u k i (q k y)) atTop (𝓝 0) := by
    have ha : Tendsto (fun k => ∑ i, a i * u k i (q k y)) atTop (𝓝 (∑ i, a i * v i y)) :=
      tendsto_finsetSum _ fun i _ => (hlim i y).const_mul _
    simpa only [sub_mul,Finset.sum_sub_distrib,sub_self] using (h y).sub ha
  suffices hz : Tendsto C atTop (𝓝 a) from tendsto_pi_nhds.mp hz
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hnot
  choose φ hφ hfar using hnot
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  let d := fun k => C (φ k) - a
  have hd (k : ℕ) : ε ≤ ‖d k‖ := by simpa only [d,dist_eq_norm] using hfar k
  let b := fun k => (‖d k‖ : ℂ)⁻¹ • d k
  have hb (k : ℕ) : b k ∈ Metric.sphere (0 : ι → ℂ) 1 := by
    have hpos := hε.trans_le (hd k)
    rw [Metric.mem_sphere,dist_zero_right]
    unfold b
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hpos.le,inv_mul_cancel₀ hpos.ne']
  obtain ⟨w,hw,ψ,hψ,hconv⟩ := (isCompact_sphere _ _).tendsto_subseq hb
  have hzero (y : Y) : ∑ i, w i * v i y = 0 := by
    have hsum : Tendsto (fun k => ∑ i, b (ψ k) i * u (φ (ψ k)) i (q (φ (ψ k)) y))
        atTop (𝓝 (∑ i, w i * v i y)) :=
      tendsto_finsetSum _ fun i _ =>
        (tendsto_pi_nhds.mp hconv i).mul ((hlim i y).comp (ht.comp hψ.tendsto_atTop))
    apply tendsto_nhds_unique hsum
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu := (((hsmall y).comp (ht.comp hψ.tendsto_atTop)).norm).const_mul ε⁻¹
    rw [norm_zero,mul_zero] at hu
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hu
    simp only [b,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,norm_mul,norm_inv,
      Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (hd _)) (norm_nonneg _)
  have he : ∑ i, w i • v i = 0 := by
    funext y
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hzero y
  have hw' : w = 0 := funext (Fintype.linearIndependent_iff.mp hv w he)
  simp [hw'] at hw

/-- The affine coefficient matrix of (6.2) approaches the diagonal matrix
of the limiting weights. Columns are indexed by the input functions. -/
theorem affine_coefficient_limit {N : ℕ} {u : ℕ → Option (Fin N) → X → ℂ}
    {q : ℕ → Y → X} {v : Option (Fin N) → Y → ℂ}
    {B : ℕ → Matrix (Fin N) (Fin N) ℂ} {c : ℕ → Fin N → ℂ} {w : Fin N → ℂ}
    (hv : LinearIndependent ℂ v)
    (hlim : ∀ i y, Tendsto (fun k => u k i (q k y)) atTop (𝓝 (v i y)))
    (hone : ∀ k, u k none = 1)
    (h : ∀ i y, Tendsto (fun k => c k i + ∑ j, B k j i * u k (some j) (q k y))
      atTop (𝓝 (w i * v (some i) y))) :
    ∀ i j, Tendsto (fun k => B k i j) atTop (𝓝 (if i = j then w i else 0)) := by
  intro i j
  let C := fun k (t : Option (Fin N)) => t.elim (c k j) (fun l => B k l j)
  let a := fun t : Option (Fin N) => if t = some j then w j else 0
  have hc (y : Y) : Tendsto (fun k => ∑ t, C k t * u k t (q k y))
      atTop (𝓝 (∑ t, a t * v t y)) := by
    have hsum : ∑ t, a t * v t y = w j * v (some j) y := by
      simp [a,ite_mul]
    rw [hsum]
    simpa only [Fintype.sum_option,C,Option.elim,hone,Pi.one_apply,mul_one] using h j y
  have hh := coefficient_limit hv hlim hc (some i)
  by_cases he : i = j
  · subst i
    simpa [C,a] using hh
  · simpa [C,a,he] using hh

end LiuUniformization

