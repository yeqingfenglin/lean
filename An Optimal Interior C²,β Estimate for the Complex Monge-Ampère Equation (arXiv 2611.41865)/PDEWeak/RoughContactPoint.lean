import PDEWeak.RoughContactTouch

/-!
# The Green error at the point of contact

The deficit in the mixed trace is quadratic in t. The large maximum
case absorbs it into the inverse trace bound. The spherical mean
identity then controls the error at the touching point.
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

def traceCost (n : ℕ) (m G D : ℝ) : ℝ :=
  2 * G^n * (2*(n:ℝ)+(n:ℝ)*D/m)^(n-1)

theorem at_contact (hn : 0 < n) (hm : 0 < m) (hG : 0 < G) (hD : 0 ≤ D)
    (laws : GreenLaws o u g) (root : RootBound o g m G 2 D)
    (hx : x ∈ ball o 1) (hfloor : m ≤ g x)
    (ht : 0 < t) (ht' : t ≤ 1/2) (hh : 0 < h) (hh' : h ≤ 1/2)
    (hT : (averageHessian u t x).PosDef)
    (hH : (averageHessian u h x - b • (1 : Herm n)).PosSemidef)
    (hQ : error u (green u) t x ≤ t^2 / (n:ℝ) * (averageHessian u t x).trace.re)
    (hb : 0 < b) (hb' : b ≤ 1) (hM : t^2 < M) (hA : A = 4*M/b) (hA1 : A ≤ 1)
    (he : barrier (green u) t h A (2*M) c o x = (1+A) * u x)
    (hle : ∀ z ∈ closedBall o 1, barrier (green u) t h A (2*M) c o z ≤ (1+A) * u z) :
    error u (green u) t x ≤ traceCost n m G D * (b^(n-1))⁻¹ * t^2 := by
  obtain ⟨hP,hd,hs⟩ := touching_matrix laws hx ht ht' hh hh' hT hH hb
    ((sq_nonneg _).trans_lt hM) hA he hle
  have hx' := ball_subset_closedBall hx
  have hl := (root.lower t ht ht' x hx').2
  rw [Real.rpow_two] at hl
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨h₁,h₂⟩ := trace_sandwich hn hP hT hm hfloor hD hd hs (t := t)
    (fun Y hX hdet => (mul_le_mul_of_nonneg_left hl hn'.le).trans
      (laws.mixed t ht ht' x hx' Y hX hdet))
  have hg := root.values x hx'
  have htr := trace_upper hn hP hT hm hD hG
    (hd.trans (pow_le_pow_left₀ hg.1 hg.2 n)) hb hb' hM hA hA1 h₁ h₂
  refine hQ.trans ((mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ t^2/(n:ℝ))).trans_eq ?_)
  unfold traceCost
  field_simp

end PDEWeak.RoughContact
