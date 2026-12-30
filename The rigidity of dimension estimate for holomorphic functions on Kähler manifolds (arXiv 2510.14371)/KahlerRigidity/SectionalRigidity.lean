import KahlerRigidity.SectionalRigidityJet
import KahlerRigidity.MaximalRigidity
import KahlerRigidity.RealInverse

/-!
# Theorem 6.2 under nonnegative holomorphic sectional curvature

At maximal dimension, testing with powers of linear forms forces each
complex line to have zero sectional curvature. Polarization then gives
the full curvature identity needed for global exponential descent.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open PoincareMT Filter MvPolynomial
open scoped Topology Manifold ContDiff

namespace KahlerRigidity.Liu.ParallelComplexStructure

open private zero_flat from KahlerRigidity.MaximalRigidity

variable {m n d : ℕ} {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]
  [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 Y]
  {g : RiemannianMetric m Y} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D) {p : Y}

local notation "T" => TangentSpace (𝓡 m)
local notation "E" => (Fin n → ℂ)

theorem unit_null_of_maximal_sectional [NoncompactSpace Y]
    (ha : K.AtlasCompatible n) (hdim : m = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 m) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    (hpos : 1 ≤ d)
    (hsize : Module.finrank ℂ (O n p d) = N₁ n d)
    (q : Y) (w : T q) (hw : g.inner q w w = 1) :
    D.sectionalCurvature q w (K.J q w) = 0 := by
  let : ProperSpace Y := proper_of_complete hc hd
  have hs := (K.bijective_chartAt_mvfderiv ha hdim q (mem_chart_source E q)).2
  let L := mvfderiv (𝓡 m) (chartAt E q) q
  obtain ⟨P,hP,hne,hpeak,hline⟩ := K.peaking_power hdim L (ha q).2 hs w hw hpos
  obtain ⟨f,M,ho,hterm,hC,hbd,hsph⟩ := power_bound_of_prescribed_term
    (K.coordinates ha hd q) (K.threeCircle ha hc hd hsec q) hpos hsize P hP hne
  have hlow := K.leading_bound ha hc hd f ho hC hbd w hw
  rw [hterm,hpeak,norm_one] at hlow
  obtain ⟨u,x,r,_,hu,hκ,hx,hr,hm,hv⟩ :=
    K.null_tangent_of_power_bound_of_sectional ha hc hd hsec f.property hpos hC hbd hsph
  have hnorm := (K.coordinates ha hd q).leading_norm f ho hx hr hm
    (hv (chartAt E q) (ha q).1)
  rw [hterm] at hnorm
  exact hline u hu hκ (hlow.trans_eq hnorm.symm)

/-- The curvature tensor vanishes everywhere in the equality case of
Theorem 6.2, for every positive integral order and complex dimension. -/
theorem curvature_zero_of_maximal_sectional [NoncompactSpace Y]
    (ha : K.AtlasCompatible n) (hdim : m = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 m) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    (hpos : 1 ≤ d)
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
  have h := K.unit_null_of_maximal_sectional ha hdim hc hd hsec hpos hsize q _ hunit
  have hne : a⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero h₀.ne') hy
  simpa only [zero_smul, add_zero, smul_inv_smul₀ h₀.ne'] using K.null_line hne h a 0

/-- Liu's sharp dimension estimate and its rigidity statement, including
the compact and zero-dimensional cases. -/
theorem theorem_6_2
    (ha : K.AtlasCompatible n) (hdim : m = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 m) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    (hpos : 1 ≤ d) (p : Y) :
    Module.finrank ℂ (O n p d) ≤ N₁ n d ∧
    (Module.finrank ℂ (O n p d) = N₁ n d ↔ FlatAt n p) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hf := zero_flat p
    exact ⟨(hf.dimension d).le,fun _ => hf,fun h => h.dimension d⟩
  have hn' : 1 ≤ n := by omega
  have hlt := (third_le_second hn' hpos).trans_lt (second_lt_first hn' hpos)
  rcases lt_or_ge (Module.finrank ℂ (O n p d)) (N₁ n d) with h | h
  · exact ⟨h.le,fun he => (h.ne he).elim,fun hf => hf.dimension d⟩
  let : NoncompactSpace Y := noncompact_of_threshold
    (show N₃ n d + 1 ≤ Module.finrank ℂ (O n p d) by omega)
  refine ⟨K.dimension_le ha hc hd hsec p d,?_,fun hf => hf.dimension d⟩
  intro hsize
  cases m with
  | zero => omega
  | succ k =>
    have hz := K.curvature_zero_of_maximal_sectional ha hdim hc hd hsec hpos hsize
    have hb : K.NonnegativeBisectional :=
      fun x u v => (hz x u (K.J x u) v (K.J x v)).ge
    obtain ⟨L,hL,h₀,hF⟩ := K.flat_holomorphic_exponential ha hdim hc hz p
    exact K.flat_of_holomorphic_exponential ha hdim hc hd hb hpos hsize L hL h₀ hF

end KahlerRigidity.Liu.ParallelComplexStructure
