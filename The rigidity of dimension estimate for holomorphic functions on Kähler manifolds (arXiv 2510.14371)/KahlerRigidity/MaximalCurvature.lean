import KahlerRigidity.Peaking
import KahlerRigidity.LeadingBound
import KahlerRigidity.HolomorphicPolarization

/-!
# Flat curvature at the maximal dimension

Test the radial bound with a power of a norm-one linear form. A limiting
direction of equality belongs to the prescribed line. Strict comparison
along the maximizing segments gives zero holomorphic sectional curvature.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open PoincareMT Filter MvPolynomial
open scoped Topology Manifold ContDiff

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n d : ℕ} {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]
  [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 Y]
  {g : RiemannianMetric m Y} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D) {p : Y}

local notation "T" => TangentSpace (𝓡 m)
local notation "E" => (Fin n → ℂ)

theorem unit_null_of_maximal
    (ha : K.AtlasCompatible n) (hdim : m = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : Module.finrank ℂ (O n p d) = N₁ n d)
    (q : Y) (w : T q) (hw : g.inner q w w = 1) :
    D.sectionalCurvature q w (K.J q w) = 0 := by
  have ht := (second_lt_first hn hpos).trans_eq hsize.symm
  have hs := K.chart_surjective_of_threshold ha hc hd hb hn hpos ht q
  let L := mvfderiv (𝓡 m) (chartAt E q) q
  obtain ⟨P,hP,hne,hpeak,hline⟩ := K.peaking_power hdim L (ha q).2 hs w hw hpos
  obtain ⟨f,hf,hg,ho,he,hterm⟩ := K.prescribed_extremal ha hc hd hb hn hpos hsize q P hP hne
  obtain ⟨hC,hbd,hsph⟩ := K.extremal_sphere ha hc hd hb hpos q f hf hg ho he
  have hlow := K.leading_bound ha hc hd f ho hC hbd w hw
  rw [hterm,hpeak,norm_one] at hlow
  obtain ⟨u,x,r,_,hu,hκ,hx,hr,hm,hv⟩ :=
    K.null_tangent_of_power_bound ha hc hd hb f.property hpos hC hbd (fun s h => (hsph s h).2)
  have hnorm := (K.coordinates ha hd q).leading_norm f ho hx hr hm
    (hv (chartAt E q) (ha q).1)
  rw [hterm] at hnorm
  exact hline u hu hκ (hlow.trans_eq hnorm.symm)

/-- The curvature tensor vanishes everywhere in the equality case of
Theorem 1.5, for every positive integral order and complex dimension. -/
theorem curvature_zero_of_maximal
    (ha : K.AtlasCompatible n) (hdim : m = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : Module.finrank ℂ (O n p d) = N₁ n d)
    (q : Y) (u v w z : T q) : D.curvatureTensor q u v w z = 0 := by
  refine K.curvatureTensor_zero_of_holomorphic_sectional_zero q ?_ u v w z
  intro y
  by_cases hy : y = 0
  · rw [K.sectional_J,hy]
    simp
  let a := Real.sqrt (g.inner q y y)
  have h₀ : 0 < a := Real.sqrt_pos.mpr (g.pos q y hy)
  have h₁ : a^2 = g.inner q y y := Real.sq_sqrt (g.pos q y hy).le
  have hunit : g.inner q (a⁻¹ • y) (a⁻¹ • y) = 1 := by
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← h₁]
    field_simp
  have h := K.unit_null_of_maximal ha hdim hc hd hb hn hpos hsize q _ hunit
  have hne : a⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero h₀.ne') hy
  simpa only [zero_smul, add_zero, smul_inv_smul₀ h₀.ne'] using K.null_line hne h a 0

end KahlerRigidity.Liu.ParallelComplexStructure
