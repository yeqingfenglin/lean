import PDEWeak.RoughContactInterior
import PDEWeak.InteriorExtensions
import InteriorCMA.LaplaceDensity
import InteriorCMA.OriginalData

/-!
# The distributional Laplacian on every interior ball

In the chart of scale a centred at y the normalized potential is
a⁻² u(y + a z). Taking a = (2-r)/2 allows every centre in the ball of
radius r. At r = 3/2 the scale is 1/4 as in the proof of Theorem 1.2.
No bound for the real Hessian is used here.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
open MeasureTheory Metric Set Filter Laplacian
open scoped Topology ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Annuli InteriorCMA.Density
noncomputable section
namespace PDEWeak
variable {n : ℕ} {o : ComplexModel n} {u v f : ComplexModel n → ℝ}
  {α K m L r R B : ℝ}
local notation "X" => ComplexModel n

theorem laplacian_congr_ball (h : LaplacianDensity o r v B)
    (he : EqOn u v (ball o R)) (hr : r < R) :
    LaplacianDensity o r u B := by
  obtain ⟨w,hw,hb,h⟩ := h
  refine ⟨w,hw,hb,?_⟩
  intro φ hφ hs
  refine Eq.trans (integral_congr_ae ?_) (h φ hφ hs)
  filter_upwards with x
  by_cases hx : x ∈ ball o R
  · rw [he hx]
  have ht : tsupport φ ⊆ ball o R :=
    (closure_minimal (hs.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball hr)
  have he' : φ =ᶠ[𝓝 x] (fun _ => 0) :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hh => hx (ht hh))
  rw [(InnerProductSpace.laplacian_congr_nhds he').eq_of_nhds]
  simp

/-- The interior Laplacian bound on all concentric subballs, uniform in
the solution for fixed data and fixed distance to the boundary. -/
theorem rough_interior_laplacian (o : X) (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) (hr : r < 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ u f : X → ℝ, BTSolution (interiorBall o) u f →
      GradientBound u (ball o 2) α K → IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M → LaplacianDensity o r u B := by
  let _ : NeZero n := ⟨by omega⟩
  let a := (2-r)/2
  have ha : 0 < a := half_pos (sub_pos.mpr hr)
  have heq : 2-2*a = r := by unfold a; ring
  obtain ⟨D,hD,h⟩ := RoughContact.small_scales hn hα hα1 K hm hL
    (volume.real (ball o 2) * M) ha
  refine ⟨8*((n:ℝ)+1)*D,by positivity,?_⟩
  intro u f hs grad hf hfloor hl hav
  have hvol : 0 < volume.real (ball o 2) := ENNReal.toReal_pos
    (measure_ball_pos volume o (by norm_num : (0:ℝ) < 2)).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol] at hav
  have hpos := alpha_positive hn hα
  obtain ⟨v,hv,he⟩ := potential_extension hpos hK grad
  have hs' := hs.congr_potential he
  have hv' := gradient_congr isOpen_ball he grad
  have hest := h o v f hv hs' hv' hf hfloor hl hav
  rw [heq] at hest
  apply laplacian_congr_ball _ he hr
  apply laplacian_density hv hr.le
  filter_upwards [Ioo_mem_nhdsGT (half_pos ha)] with t ht
  exact hest t ht.1 ht.2.le

end PDEWeak
