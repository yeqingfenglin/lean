import PDEWeak.RoughContactScales
import PDEWeak.RoughContactPoint

/-!
# The two Green radii on the unit ball

Choose the auxiliary radius once for a fixed absorption parameter.
The comparison test is only needed when the error exceeds t² and
the smoothing radius is smaller than the auxiliary radius.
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

def cost (n : ℕ) (δ m G D K κ θ : ℝ) : ℝ :=
  1 + K * (aux n δ K κ θ)^(-δ) +
    traceCost n m G D * ((floorValue n δ K κ θ)^(n-1))⁻¹

theorem traceCost_nonneg (n : ℕ) (hm : 0 < m) (hG : 0 < G) (hD : 0 ≤ D) :
    0 ≤ traceCost n m G D := by
  unfold traceCost
  positivity

theorem Bounds.cost_pos (P : Bounds n α m G D K κ) (hθ : 0 < θ) :
    0 < cost n (1-α) m G D K κ θ := by
  have hK := P.parameters.Kpos
  have hκ := P.floor_pos
  have hc := traceCost_nonneg n P.pos P.upper P.source
  unfold cost floorValue aux
  positivity

theorem Bounds.unit (P : Bounds n α m G D K κ)
    (laws : GreenLaws o u g) (grad : GradientBound u (ball o 2) α (K/(n:ℝ)))
    (root : RootBound o g m G 2 D) (hfloor : ∀ x ∈ closedBall o 1, m ≤ g x)
    (hθ : 0 < θ) (hθ1 : θ < 1) (ht : 0 < t) (ht1 : t ≤ 1/2)
    (hM : ∀ z ∈ closedBall o 1, error u (green u) t z ≤ M) :
    error u (green u) t o ≤ θ*M + cost n (1-α) m G D K κ θ * t^2 := by
  have hn : 0 < n := by have := P.dim; omega
  have hK := P.parameters.Kpos
  have hδ := P.parameters.nonneg
  have data := P.scales laws grad root
  have ho := mem_closedBall_self (x := o) zero_le_one
  have hpt := data.point t ht ht1 o ho
  have hM0 : 0 ≤ M := hpt.1.trans (hM o ho)
  let h := aux n (1-α) K κ θ
  let b := floorValue n (1-α) K κ θ
  obtain ⟨hh,hh1,hb,hb1,he⟩ := radius P.dim hδ P.parameters.gap P.size
    P.floor_pos P.floor_le hθ hθ1
  change 0 < h at hh
  change 0 < b at hb
  have hc := traceCost_nonneg n P.pos P.upper P.source
  have hθM : 0 ≤ θ*M := mul_nonneg hθ.le hM0
  have hsmall : 0 ≤ K*h^(-(1-α))*t^2 := by positivity
  have hlarge : 0 ≤ traceCost n m G D * (b^(n-1))⁻¹ * t^2 := by positivity
  change _ ≤ θ*M + (1 + K*h^(-(1-α)) + traceCost n m G D * (b^(n-1))⁻¹) * t^2
  rcases le_total h t with hht | hth
  · apply hpt.2.1.trans
    rw [sub_eq_add_neg (2:ℝ), Real.rpow_add ht, Real.rpow_two, ← mul_assoc]
    have hi := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hh hht (neg_nonpos.mpr hδ))
      (by positivity : 0 ≤ K*t^2)
    linarith only [hi, hlarge, hθM, sq_nonneg t]
  let N := min M (K*t^(2-(1-α)))
  have hN (z : X) (hz : z ∈ closedBall o 1) : error u (green u) t z ≤ N :=
    le_min (hM z hz) (data.point t ht ht1 z hz).2.1
  rcases le_or_gt N (t^2) with hl | hl
  · linarith only [hN o ho, hl, hθM, hsmall, hlarge]
  have hN' : N ≤ K*h^(2-(1-α)) := (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.le hth (sub_nonneg.mpr P.parameters.delta_le)) hK.le)
  let A := 4*N/b
  obtain ⟨hA,hAθ,hAN⟩ := amplitude hK hθ hb hh he ((sq_nonneg t).trans_lt hl) hN'
  have hAh (z : X) (hz : z ∈ closedBall o 1) :
      A * error u (green u) h z ≤ θ*N :=
    (mul_le_mul_of_nonneg_left (data.point h hh hh1 z hz).2.1 hA.le).trans_eq hAN
  obtain ⟨x,hx,c,hle,heq,hbar⟩ := exists_contact one_pos ((sq_nonneg t).trans_lt hl) hθ1
    (data.cont t ht ht1) (data.cont h hh hh1)
    hpt.1 (mul_nonneg hA.le (data.point h hh hh1 o ho).1) hN hAh
  simp only [one_pow,div_one] at heq hbar
  have hx' := ball_subset_closedBall hx
  obtain ⟨_,_,hT,_,_,_,hQt⟩ := data.point t ht ht1 x hx'
  obtain ⟨_,_,_,_,hlow,_,_⟩ := data.point h hh hh1 x hx'
  let d := m^n/K^(n-1) * h^(((n:ℝ)-1)*(1-α))
  have hbd : b ≤ d := mul_le_mul_of_nonneg_right P.floor_scale (by positivity)
  have hH : (averageHessian u h x - b • (1 : Herm n)).PosSemidef := by
    rw [show averageHessian u h x - b • (1 : Herm n) =
      (averageHessian u h x - d • (1 : Herm n)) + (d-b) • (1 : Herm n) by module]
    exact hlow.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hbd))
  have haux := at_contact hn P.pos P.upper P.source laws root hx (hfloor x hx')
    ht ht1 hh hh1 hT hH hQt hb hb1 hl (A := A) rfl (hAθ.trans hθ1.le) heq hbar
  have hNM : N ≤ M := min_le_left _ _
  linarith only [hle,haux,mul_le_mul_of_nonneg_left hNM hθ.le,hsmall,sq_nonneg t]

end PDEWeak.RoughContact
