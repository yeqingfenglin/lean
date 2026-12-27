import PDEWeak.RoughContactLocal
import InteriorCMA.Weighted

/-!
# Boundary-distance absorption in Proposition 4.3

When δ vanishes the Taylor estimate is already quadratic. Otherwise
the positive power γ permits a maximum of the weighted Green error.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Filter Metric Set MeasureTheory InteriorCMA InteriorCMA.Density
open scoped Topology ComplexOrder ContDiff MatrixOrder ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian complexHessian_add complexHessian_smul)
noncomputable section
namespace PDEWeak.RoughContact
variable {n : ℕ} {o x p : ComplexModel n} {u f g : ComplexModel n → ℝ}
  {a b c h t r m K κ θ M G D L I α δ A : ℝ}
local notation "X" => ComplexModel n

theorem Bounds.center (P : Bounds n α m G D K κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : X) (u g : X → ℝ), Prepared o u g α m G D K →
      ∀ t, 0 < t → t ≤ 1/2 →
        0 ≤ error u (green u) t o ∧ error u (green u) t o ≤ C*t^2 := by
  rcases P.parameters.nonneg.eq_or_lt with he | hd
  · refine ⟨K,P.parameters.Kpos,?_⟩
    intro o u g s t ht ht'
    have h := (P.scales s.laws s.grad s.estimate).point t ht ht' o
      (mem_closedBall_self zero_le_one)
    refine ⟨h.1,?_⟩
    simpa only [← he, sub_zero, Real.rpow_two] using h.2.1
  let γ := gamma n (1-α)
  have hγ : 0 < γ := hd.trans_le P.delta_le_gamma
  obtain ⟨hθ,hθ'⟩ := absorbFactor_mem hγ.le
  let B := localCost n (1-α) m G D K κ (absorbFactor γ)
  have hB : 0 < B := P.localCost_pos hθ
  refine ⟨2*(2:ℝ)^γ*2^γ*B,by positivity,?_⟩
  intro o u g s t ht ht'
  have data := P.scales s.laws s.grad s.estimate
  have hnon (z : X) (hz : z ∈ closedBall o 1) :=
    (data.point t ht ht' z hz).1
  have h := weighted_absorption hγ (by positivity : 0 ≤ B*t^2)
    (data.cont t ht ht') hnon (fun p r hr hr' hsub M hM =>
      P.rescale s hθ hθ' ht ht' hr hr' (hsub (mem_closedBall_self hr.le)) hM)
    o (mem_closedBall_self (by norm_num))
  exact ⟨hnon o (mem_closedBall_self zero_le_one), h.trans_eq (by ring)⟩

theorem origin (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (K : ℝ) (hm : 0 < m) (hL : 0 ≤ L) (I : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : X) (u f : X → ℝ), Continuous u →
      BTSolution (interiorBall o) u f → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (∫ z in ball o 2, root f z) ≤ I → ∀ t, 0 < t → t ≤ 1/2 →
        0 ≤ error u (green u) t o ∧ error u (green u) t o ≤ C*t^2 := by
  let _ : NeZero n := ⟨by omega⟩
  have P := bounds hn hα hα1 hm
    (zero_lt_one.trans_le (le_max_left 1 (rootUpper n (1/2) L I)))
    (Rough.correction_nonneg n hL) (le_max_left 1 ((n:ℝ)*K))
  obtain ⟨C,hC,h⟩ := P.center
  refine ⟨C,hC,?_⟩
  intro o u f hu hs grad hf hflo hl hi
  exact h o u _ (prepare hu hn (alpha_positive hn hα) hm hL hs grad hf hflo hl hi)

end PDEWeak.RoughContact
