import PDEWeak.RoughPoissonHessian

/-!
# The cofactor inequality on the ball of radius 3/2

Both bounds are statements at the same almost-everywhere points, for
every scale. Testing with the identity gives the extra trace needed
to turn the lower source bound into a homogeneous inequality.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Metric Set MeasureTheory InteriorCMA InteriorCMA.Density
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.Rough
variable {n : ℕ} [NeZero n] {o : ComplexModel n} {u f g : ComplexModel n → ℝ}
  {U : ComplexModel n → Herm n} {B m L : ℝ}

theorem MatrixApproximation.linearization (h : MatrixApproximation o u f B U)
    (hm : 0 < m) (data : Data o g m L)
    (he : ∀ᵐ z ∂volume.restrict (ball o 2), representative o g L z ^ n = f z)
    (mix : MixedEstimate o u (representative o g L)) :
    ∀ᵐ z ∂volume.restrict (ball o (3/2)), ∀ t : ℝ, 0 < t → t ≤ 1/8 →
      let a := representative o g L z
      let b := green (representative o g L) t z
      let H := (t^2)⁻¹ • (averageHessian u t z - U z);
      -((n:ℝ)*L/(8*((n:ℝ)+1))*a^(n-1)) ≤ (n:ℝ)*a^n/t^2*(b/a-1) ∧
      (n:ℝ)*a^n/t^2*(b/a-1) ≤ ((U z).adjugate * H).trace.re ∧
      0 ≤ ((U z).adjugate * (H + correction n L • (1 : Herm n))).trace.re := by
  have hi : ball o (3/2) ⊆ ball o 2 := ball_subset_ball (by norm_num)
  filter_upwards [h.values,ae_mono (Measure.restrict_mono hi le_rfl) he,
    ae_restrict_mem measurableSet_ball] with z hz he' hmem
  intro t ht ht'
  let a := representative o g L z
  let b := green (representative o g L) t z
  have ha : 0 < a := hm.trans_le (data.pointwise (hi hmem))
  have hd : (U z).det.re = a^n := hz.2.2.1.trans he'.symm
  have hpos := positive_of_det hz.1 (pow_pos ha n) hd.ge
  have hcl := ball_subset_closedBall hmem
  obtain ⟨h₁,h₂,_⟩ := linearization_lower (NeZero.pos n) ht hpos ha hd
    (green_source hm data ht ht' hcl) (mix t ht z (inside_green ht' hcl))
  have heq : (n:ℝ)*a^n/t^2*(b/a-1) = (n:ℝ)*a^(n-1)*(b-a)/t^2 := by
    rw [show a^n = a^(n-1)*a by rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos n)]]
    field_simp
  exact ⟨h₁.trans_eq heq.symm,heq.trans_le h₂,pointwise hm data mix ht ht' hcl hz.1 hd⟩

end PDEWeak.Rough
