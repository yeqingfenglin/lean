import KahlerRigidity.ChengYau
import KahlerRigidity.LiuAtlas
import KahlerRigidity.Comparison
import KahlerRigidity.CheegerColding.MovingCenter
import PoincareLib.Geometry.Riemannian.Metric.Gradient.LevelDistance

/-!
# From Cheng–Yau to the metric estimates for moving centers

For nearby points the minimizing segment stays in the ball of radius 3r/2.
The signed estimate on balls of radius r/4 centered along that segment
therefore uses only data on the original ball of radius 2r. For more distant
points the bound on the function suffices.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KahlerRigidity
open PoincareMT Liu CheegerColding
open scoped Manifold ContDiff Bundle NNReal

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

namespace ChengYau

/-- A dimension-only coefficient for increments of real harmonic functions. -/
def realConstant (m : ℕ) : ℝ := 4 * (C m + 1)

theorem realConstant_pos (m : ℕ) : 0 < realConstant m := by
  have := C_pos m
  unfold realConstant
  positivity

/-- Scale-invariant interior Lipschitz estimate for a real harmonic function. -/
theorem abs_sub_le_on (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hRic : ∀ z (v : TangentSpace (𝓡 (m+1)) z), 0 ≤ D.ricci z v v)
    {u : X → ℝ} (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u)
    {p x y : X} {r M : ℝ} (hΔ : ∀ z, dist p z < 2*r → D.laplacian u z = 0)
    (hr : 0 < r) (hM : 0 < M)
    (hbound : ∀ z, dist p z ≤ 2*r → |u z| ≤ M)
    (hx : dist p x ≤ r) (hy : dist p y ≤ r) :
    |u x - u y| ≤ realConstant m * M * (dist x y / r) := by
  have hC := C_pos m
  rcases le_total (dist x y) (r/2) with hnear|hfar
  · let L : ℝ≥0 := ⟨C m * M / (r / 4), by positivity⟩
    have hgrad (z : X) (hz : dist z x ≤ dist x y) :
        g.tangentNorm z (D.gradient u z) ≤ L := by
      have hpz : dist p z ≤ 3*r/2 := by
        rw [dist_comm] at hz
        linarith only [dist_triangle p x z, hx, hz, hnear]
      apply gradient_le_of_abs_le D hm hc hRic (p := z) (by positivity : 0 < r/4)
        hM hu.contMDiffOn
      · intro w hw
        rw [← hd z w] at hw
        exact hΔ w (by linarith only [dist_triangle p z w, hpz, hw])
      · intro w hw
        rw [← hd z w] at hw
        exact hbound w (by linarith only [dist_triangle p z w, hpz, hw])
      · rw [← hd z z, dist_self]
        positivity
    have hinc := g.abs_sub_le_mul_toReal_edist_of_gradient_bound_closedBall
      hc hu x y (L := L) (fun z hz => hgrad z (by
        rw [hd z x, hd x y]
        exact hz))
    rw [abs_sub_comm, ← hd x y] at hinc
    refine hinc.trans ?_
    change C m * M / (r/4) * dist x y ≤ _
    unfold realConstant
    field_simp
    linarith only [dist_nonneg (x := x) (y := y)]
  · have hl : 1/2 ≤ dist x y / r := (le_div_iff₀ hr).mpr (by linarith)
    have hlow := mul_le_mul_of_nonneg_left hl (mul_nonneg (realConstant_pos m).le hM.le)
    refine (abs_sub _ _).trans ((add_le_add (hbound x (by linarith))
      (hbound y (by linarith))).trans (le_trans ?_ hlow))
    unfold realConstant
    nlinarith only [mul_pos hC hM]

theorem abs_sub_le (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hRic : ∀ z (v : TangentSpace (𝓡 (m+1)) z), 0 ≤ D.ricci z v v)
    {u : X → ℝ} (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u)
    (hΔ : ∀ z, D.laplacian u z = 0)
    {p x y : X} {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hbound : ∀ z, dist p z ≤ 2*r → |u z| ≤ M)
    (hx : dist p x ≤ r) (hy : dist p y ≤ r) :
    |u x - u y| ≤ realConstant m * M * (dist x y / r) :=
  abs_sub_le_on D hm hc hd hRic hu (fun z _ => hΔ z) hr hM hbound hx hy

end ChengYau

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X]

/-- The constant in the complex estimate is independent of both center and
scale. No regularity of the comparison maps is used. -/
theorem Liu.ParallelComplexStructure.uniformGradient (K : ParallelComplexStructure D)
    (ha : K.AtlasCompatible d) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hRic : ∀ z (v : TangentSpace (𝓡 (m+1)) z), 0 ≤ D.ricci z v v) :
    UniformGradient (holomorphicAlgebra d (X := X)) := by
  refine ⟨2 * ChengYau.realConstant m, mul_pos (by norm_num)
    (ChengYau.realConstant_pos _), ?_⟩
  intro p f hf r M hr hM hbound x y hx hy
  obtain ⟨hs,hl⟩ := K.smooth_and_linear ha hf
  obtain ⟨hu,hv⟩ := ParallelComplexStructure.smooth_parts hs
  have hΔ := K.laplacian_pair hu hv (K.isCR_of_mvfderiv hs hl)
  have h₁ := ChengYau.abs_sub_le D hm hc hd hRic hu (fun z => (hΔ z).1) hr hM
    (fun z hz => (Complex.abs_re_le_norm _).trans (hbound z hz)) hx hy
  have h₂ := ChengYau.abs_sub_le D hm hc hd hRic hv (fun z => (hΔ z).2) hr hM
    (fun z hz => (Complex.abs_im_le_norm _).trans (hbound z hz)) hx hy
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The original fixed-center comparison interface follows by specialization. -/
theorem CheegerColding.UniformGradient.interior {Y : Type*} [MetricSpace Y]
    {A : Subalgebra ℂ (Y → ℂ)} (h : UniformGradient A) (p : Y) : InteriorGradient p A := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h p⟩

end KahlerRigidity
