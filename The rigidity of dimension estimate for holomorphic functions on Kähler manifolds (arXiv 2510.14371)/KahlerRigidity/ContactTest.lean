import KahlerRigidity.ContactRadial

/-!
# A scalar differential inequality for the top bisectional curvature

At a maximum we extend a single maximizing unit vector. No choice of a
smooth eigenvector field, or even simplicity of the eigenvalue, is needed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 n) y
local notation "IT" => ((𝓡 n).prod (𝓡 n))
local notation "TX" => TangentSpace (𝓡 n)

variable {p x : X} {F : X → ℝ} {K}

/-- Supersolutions touching all normalized bisectional curvatures from
above must have a large enough second derivative in log radius. -/
theorem LogContact.curvature_test (h : K.LogContact p F x)
    (hc : MetricComplete g) (hd : ∀ a b, dist a b = (g.edist a b).toReal)
    (hb : K.NonnegativeBisectional) {b : ℝ → ℝ} (hreg : ContDiff ℝ ∞ b)
    {w : TX x} (hw : g.inner x w w = 1)
    (hval : radialWeight (F x) * D.curvatureTensor x (D.gradient F x)
      (K.J x (D.gradient F x)) w (K.J x w) = b (F x))
    (hbound : ∀ᶠ y in 𝓝 x, F y = Real.log (dist p y) → ∀ v,
      radialWeight (F y) * D.curvatureTensor y (D.gradient F y)
        (K.J y (D.gradient F y)) v (K.J y v) ≤ b (F y) * g.inner y v v) :
    2 * radialWeight (F x) * b (F x) ^ 2 ≤ deriv (deriv b) (F x) := by
  obtain ⟨W,hW,rfl,hn⟩ := normal_field D x w
  let U := D.gradient F
  let s := g.inner x (U x) (U x)
  let q := radialWeight (F x)
  let L := ddField D U U W x + ddField D (K.rotate U) (K.rotate U) W x
  have hU : SmoothField U x := gradient_reg D h.reg
  have hsec := K.radialParallelNonneg_iff.mpr (fun y v _ => K.sectional_nonneg hb y v)
  let N (y : X) := g.inner y (W y) (W y)
  let φ (y : X) := radialWeight (F y) * K.bisec U W y - b (F y) * N y
  have hB := K.bisec_reg hU hW
  have hN : SmoothGerm n N x := inner_reg g hW hW
  have hpos := weight_pos (F x)
  have hm : ∀ᶠ y in 𝓝 x, F y = Real.log (dist p y) → φ y ≤ φ x := by
    filter_upwards [hbound] with y hy
    intro he
    unfold φ bisec U N
    rw [hval,hw,mul_one,sub_self]
    exact sub_nonpos.mpr (hy he (W y))
  have hleft : SmoothGerm n (fun y => radialWeight (F y) * K.bisec U W y) x :=
    (h.reg.comp weight_smooth).mul hB
  have hright : SmoothGerm n (fun y => (b ∘ F) y * N y) x := (h.reg.comp hreg).mul hN
  have hmax := h.max hc hd hsec (φ := φ) (hleft.sub hright) hm
  obtain ⟨hzero,h₁⟩ := h.gradient_eq hc hd hb
  have h₃ : ddField D U U U x + ddField D (K.rotate U) (K.rotate U) U x = 0 := by
    have ha : ∀ᶠ y in 𝓝 x, ∀ a, K.J y (D.connection U y (K.J y a)) = D.connection U y a := by
      filter_upwards [h.trace, Filter.Eventually.eventually_nhds h.reg] with y ht hr
      exact K.gradient_anti hr ht
    rw [K.ddField_anti_trace hU hU ha, K.null_curvature_action x hb hzero, map_zero]
  have he := K.moving_trace hU hW hn h₁ (h.derivative_J hc hd hb) h₃
  have hp := K.bisec_eigenvector (hbound.self_of_nhds h.touch)
    (show q * D.curvatureTensor x (U x) (K.J x (U x)) (W x) (K.J x (W x)) =
      b (F x) * g.inner x (W x) (W x) by rw [hw,mul_one]; exact hval) L
  have hdn (a : TX x) : mvfderiv (𝓡 n) N x a = 0 := by
    unfold N
    rw [inner_derivative D hW hW, hn, map_zero, zero_apply, map_zero, add_zero]
  have htn : K.planeTrace N x (U x) = 2 * g.inner x L (W x) := by
    change D.hessian N x (U x) (U x) + D.hessian N x (K.rotate U x) (K.rotate U x) = _
    unfold N L
    rw [hessian_field_sq D hU hW, hessian_field_sq D (K.rotate_reg hU) hW]
    simp only [hn, map_zero, map_add, add_apply]
    ring
  have hu : q * s = 1 := h.unit_gradient hc hd hb
  have hn₀ : N x = 1 := hw
  have hva : q * K.bisec U W x = b (F x) := hval
  have htr := h.trace.self_of_nhds
  change K.planeTrace (fun y => radialWeight (F y) * K.bisec U W y - (b ∘ F) y * N y)
    x (D.gradient F x) ≤ 0 at hmax
  rw [K.planeTrace_sub hleft hright, K.weighted_trace h.reg htr hB,
    K.planeTrace_mul (h.reg.comp hreg) hN, K.planeTrace_comp h.reg htr _ hreg,
    hn₀, hdn, hdn, Function.comp_apply] at hmax
  have hbnd := K.radial_ddR hb x hzero hw
  have hfinal : q * (2 * K.bisec U W x ^ 2) ≤ deriv (deriv b) (F x) * s ^ 2 := by
    unfold L U at hp htn
    unfold s q bisec U
    unfold U at he hmax
    rw [he, htn] at hmax
    linarith! only [hmax, hp, mul_le_mul_of_nonneg_left hbnd hpos.le]
  calc
    _ = (q * (2 * K.bisec U W x ^ 2)) * q ^ 2 := by rw [← hva]; unfold q; ring
    _ ≤ (deriv (deriv b) (F x) * s ^ 2) * q ^ 2 :=
      mul_le_mul_of_nonneg_right hfinal (sq_nonneg _)
    _ = _ := by rw [mul_assoc, ← mul_pow, mul_comm s, hu, one_pow, mul_one]

end KahlerRigidity.Liu.ParallelComplexStructure
