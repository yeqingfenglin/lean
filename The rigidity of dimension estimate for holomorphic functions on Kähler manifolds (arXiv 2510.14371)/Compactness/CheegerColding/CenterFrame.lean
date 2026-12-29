import CheegerColding.FrameLinear
import CheegerColding.GramInverse

/-!
# Orthonormalization at one center

The actual basis change depends on the center. All its estimates use
one common function on the manifold, so the center may be chosen after
averaging the costs over scales.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {o p : X} {L δ R : ℝ} {u : Fin (m+1) → X → ℝ}

def coordinateGram (D : LeviCivitaData g) (u : Fin (m+1) → X → ℝ) (x : X) : ℝ :=
  ∑ j, ∑ i, |g.inner x (D.gradient (u i) x) (D.gradient (u j) x) -
    if i = j then 1 else 0|

def inverseLip (m : ℕ) (L : ℝ) : ℝ := ((m+1:ℕ):ℝ) * (2*L*L)

theorem inverseLip_nonneg (m : ℕ) (L : ℝ) : 0 ≤ inverseLip m L := by
  unfold inverseLip
  rw [mul_assoc (2:ℝ),← sq]
  positivity

def frameHess (D : LeviCivitaData g) (u : Fin (m+1) → X → ℝ) (L δ : ℝ) (y : X) : ℝ :=
  δ + (((m+1:ℕ):ℝ) * (2*L)^2) * (∑ i, hessianSq D (u i) y) / δ

theorem continuous_frameHess (D : LeviCivitaData g)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i)) (L δ : ℝ) :
    Continuous (frameHess D u L δ) := by
  have h (i) : Continuous (hessianSq D (u i)) := (D.contMDiff_hessian_normSq (hu i)).continuous
  exact continuous_const.add ((continuous_const.mul
    (continuous_finsetSum _ (fun i _ => h i))).div_const _)

theorem frameHess_nonneg (D : LeviCivitaData g) (u : Fin (m+1) → X → ℝ)
    (L : ℝ) (hδ : 0 < δ) (y : X) : 0 ≤ frameHess D u L δ y := by
  have : 0 ≤ ∑ i, hessianSq D (u i) y :=
    Finset.sum_nonneg fun _ _ => hessianSq_nonneg _ _ _
  unfold frameHess
  positivity

theorem sqrt_le_linear {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hb : a ≤ b) :
    Real.sqrt a ≤ δ + b / δ := by
  rw [← sub_le_iff_le_add',le_div_iff₀ hδ]
  nlinarith [Real.sq_sqrt ha,sq_nonneg (Real.sqrt a - δ)]

theorem exists_frame_of_gram (hL : 0 ≤ L) (hδ : 0 < δ)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i))
    (hc : ∀ i, HasCompactSupport (u i))
    (hh : ∀ i, ∀ y ∈ ball p R, D.laplacian (u i) y = 0)
    (hl : ∀ i, ∀ y ∈ ball p R, g.tangentNorm y (D.gradient (u i) y) ≤ L)
    (hR : 0 < R) (hg : coordinateGram D u p ≤ 1/2) :
    ∃ w : Fin (m+1) → X → ℝ, HarmonicFrame D p R (inverseLip m L) (frameHess D u L δ) w := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let v (i) := D.gradient (u i) p
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 (m+1)) p) = m+1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+1))) = m+1
    simp
  have hgram : gramError v ≤ 1/2 := hg
  have hv (i) : ‖v i‖ ≤ L := hl i p (mem_ball_self hR)
  choose c hcv hcb using fun i =>
    gram_unit_coefficients hdim hgram hv ((frameBasis g p).norm_eq_one i)
  let w := fun i y => ∑ j, c i j * u j y
  have hw (i) := coordinate_sum D hu hc (c i) Finset.univ
  refine ⟨w,fun i => (hw i).1,fun i => (hw i).2.1,?_,?_,?_,?_⟩
  · intro i y hy
    unfold w
    rw [(hw i).2.2.2.2]
    exact Finset.sum_eq_zero fun j _ => by rw [hh j y hy,mul_zero]
  · intro i
    exact ((hw i).2.2.1 p).trans (hcv i)
  · intro i y hy
    have h := gradient_combination_le (u := u) D (c i) y (w := w i)
      ((hw i).2.2.1 y) (by positivity : 0 ≤ 2*L) (hcb i) (fun j => hl j y hy)
    rwa [Fintype.card_fin] at h
  · intro i y _
    apply sqrt_le_linear hδ (hessianSq_nonneg _ _ _)
    have h := hessianSq_combination (u := u) D (c i) y (w := w i) ((hw i).2.2.2.1 y)
    have hb := coeff_sq_sum_le (hcb i)
    rw [Fintype.card_fin] at hb
    exact h.trans (mul_le_mul_of_nonneg_right hb
      (Finset.sum_nonneg fun _ _ => hessianSq_nonneg _ _ _))

end CheegerColding
