import KahlerRigidity.DivisionBall
import KahlerRigidity.DivisionHarnack
import KahlerRigidity.DivisionGrowth
import KahlerRigidity.CheegerColding.DimensionRigidity

/-!
# Mok's division lemma

This is Proposition 6.2 in Gang Liu, arXiv:1606.08958. We follow the
harmonic replacement and Cheng–Yau argument. To avoid singularities of
logarithms, take the harmonic replacement of log(2+|h|²) and compare
it with a constant minus log(δ+|G|²). On each ball, δ is chosen so
small that δ(2+|h|²) ≤ 1. The identity G h = f then bounds the boundary
sum in terms of f and G alone. Evaluation at a point with G ≠ 0 gives
the logarithmic growth bound needed in Harnack's inequality.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open PoincareMT Set Filter Metric Real
open scoped Manifold ContDiff Bundle Topology NNReal

namespace KahlerRigidity.Liu.ParallelComplexStructure.Division

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "R" => 𝓘(ℝ, ℝ)


variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

theorem log_quotient_bound [MeasurableSpace X] [BorelSpace X] [NoncompactSpace X]
    (ha : K.AtlasCompatible n) (hm : 0 < m)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hRic : ∀ z (v : TangentSpace Iᵣ z), 0 ≤ D.ricci z v v)
    {f G h : X → ℂ} (hG : MDifferentiable Iₙ 𝓘(ℂ, ℂ) G)
    (hh : MDifferentiable Iₙ 𝓘(ℂ, ℂ) h) (he : G * h = f)
    {p : X} (hp : G p ≠ 0) (y : X) (r : ℝ) (hr : 1 ≤ r) (hy : dist p y ≤ r)
    (B : ℝ) (hB : 1 ≤ B) (hb : ∀ z, dist p z ≤ 4*r → 1 + 2*‖G z‖^2 + ‖f z‖^2 ≤ B) :
    log (2+‖h y‖^2) ≤ exp (ChengYau.positiveConstant m) * (log B - log (‖G p‖^2)) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have hr' := zero_lt_one.trans_le hr
  obtain ⟨L,hL⟩ := (isCompact_closedBall p (4*r)).exists_bound_of_continuousOn
    (hh.continuous.norm.pow 2).continuousOn
  let δ := (2 + |L|)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  let q := fun z => log (2+‖h z‖^2)
  let v := fun z => log (δ+‖G z‖^2)
  have hvb (z : X) (hz : dist p z ≤ 4*r) : q z + v z ≤ log B := by
    have hz' : z ∈ closedBall p (4*r) := mem_closedBall.mpr (by rwa [dist_comm])
    have hl : ‖h z‖^2 ≤ |L| := (le_abs_self _).trans ((hL z hz').trans (le_abs_self _))
    have hδ' : (2+‖h z‖^2) * δ ≤ 1 := by
      unfold δ
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr (by linarith)
    have hmul : ‖f z‖^2 = ‖G z‖^2 * ‖h z‖^2 := by rw [← he,Pi.mul_apply,norm_mul,mul_pow]
    unfold q v
    rw [← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    linarith only [hδ',hmul,hb z hz]
  obtain ⟨hq,hlq⟩ := log_subharmonic K ha hh (by norm_num : (0:ℝ) < 2)
  obtain ⟨hv,hlv⟩ := log_subharmonic K ha hG hδ
  obtain ⟨u,hu,hΔ,hlo,hup⟩ := ball_comparison (by omega) hc p hr' (log_nonneg hB)
    hq hv hlq hlv hvb
  have hmem (z : X) (hz : dist p z < 2*r) : z ∈ ball p (2*r) := by
    rwa [mem_ball,dist_comm]
  have hpos (z : X) (hz : dist p z < 2*r) : 0 < u z :=
    (log_pos (by linarith [sq_nonneg ‖h z‖] : 1 < 2+‖h z‖^2)).trans_le (hlo z (hmem z hz))
  have hhar := harnack (D := D) hm hc hd hRic hr' hy
    (fun z hz => hu.contMDiffAt (isOpen_ball.mem_nhds (hmem z hz)))
    (fun z hz => hΔ z (hmem z hz)) hpos
  refine ((hlo y (hmem y (by linarith))).trans hhar).trans (mul_le_mul_of_nonneg_left ?_
    (exp_pos _).le)
  have hlow := log_le_log (sq_pos_of_pos (norm_pos_iff.mpr hp)) (le_add_of_nonneg_left hδ.le)
  linarith only [hup p (mem_ball_self (by positivity)),hlow]

end KahlerRigidity.Liu.ParallelComplexStructure.Division

namespace KahlerRigidity.Liu.ParallelComplexStructure

open Division CheegerColding

variable {m n d a b : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X} {f G h : X → ℂ}

/-- Mok's division lemma under the Ricci bound, in the noncompact case. -/
theorem polynomial_growth_of_division_noncompact [NoncompactSpace X]
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hRic : ∀ z (v : TangentSpace (𝓡 (m+1)) z), 0 ≤ D.ricci z v v)
    (hf : f ∈ O n p a) (hG : G ∈ O n p b) (hne : G ≠ 0)
    (hh : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) h) (he : G * h = f) :
    ∃ k : ℕ, h ∈ O n p k := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨q,hq⟩ := Function.ne_iff.mp hne
  change G q ≠ 0 at hq
  rw [O,growthSpace_center_eq _ p q] at hf hG
  obtain ⟨k,hk⟩ := growth_of_log_bound (mem_growthSpace.mp hf).2 (mem_growthSpace.mp hG).2
    (sq_pos_of_pos (norm_pos_iff.mpr hq))
    (log_quotient_bound K ha hm hc hd hRic hG.1 hh he hq)
  refine ⟨k,?_⟩
  rw [O,growthSpace_center_eq _ p q]
  exact mem_growthSpace.mpr ⟨hh,hk⟩

/-- Mok's division lemma for complete Kähler manifolds with nonnegative Ricci curvature. -/
theorem polynomial_growth_of_division_ricci
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hRic : ∀ z (v : TangentSpace (𝓡 (m+1)) z), 0 ≤ D.ricci z v v)
    (hf : f ∈ O n p a) (hG : G ∈ O n p b) (hne : G ≠ 0)
    (hh : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) h) (he : G * h = f) :
    ∃ k : ℕ, h ∈ O n p k := by
  by_cases hcompact : CompactSpace X
  · obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuous.continuousOn
    exact ⟨0,mem_growthSpace.mpr ⟨hh,|C|,abs_nonneg _,fun z => by
      simpa only [pow_zero,mul_one] using (hC z (mem_univ _)).trans (le_abs_self C)⟩⟩
  let _ := not_compactSpace_iff.mp hcompact
  exact K.polynomial_growth_of_division_noncompact ha hm hc hd hRic hf hG hne hh he

/-- The threshold hypotheses of Theorem 1.9 imply the required division property. -/
theorem polynomial_growth_of_division
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    (hf : f ∈ O n p a) (hG : G ∈ O n p b) (hne : G ≠ 0)
    (hh : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) h) (he : G * h = f) :
    ∃ k : ℕ, h ∈ O n p k := by
  let _ := noncompact_of_threshold hsize
  exact K.polynomial_growth_of_division_noncompact ha (by omega) hc hd (K.ricci_nonneg hb)
    hf hG hne hh he

end KahlerRigidity.Liu.ParallelComplexStructure
