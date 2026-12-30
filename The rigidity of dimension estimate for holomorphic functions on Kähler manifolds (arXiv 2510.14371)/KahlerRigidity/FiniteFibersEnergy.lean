import KahlerRigidity.FiniteFibersProjective
import KahlerRigidity.FiniteFibersCutoff
import KahlerRigidity.CheegerColding.RicciTransport

/-!
# Logarithmic energy growth on a surface

An intrinsic ball cutoff costs at most a constant times the square
of the radius in real dimension four. Combining this with the
logarithmic height bound gives a summable-by-subsequence control of
the flux across disjoint geometric annuli.
-/


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

open Set Filter MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {F : X → Fin n → ℂ}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "TX" => TangentSpace (𝓡 m)
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)

open UniformWeight

open CheegerColding Metric

variable [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X]

theorem projective_mass (hdim : m = 2*2) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hr : ∀ z v, 0 ≤ D.ricci z v v)
    (hf : HolomorphicTuple K F) (j : Fin n) (p : X)
    {r M : ℝ} (h₁ : 1 ≤ r) (hp : 0 < M)
    (hm : ∀ x, dist p x ≤ 5*r → Real.log (projectiveDenom F j x) ≤ M) :
    (∫ x in ball p r, projectiveDensity D F j x ∂g.volumeMeasure) ≤
      M * (volumeRatio g.volumeMeasure 2 p 1 * 6^4 * heatCutoffConstant^2) * r^2 := by
  let _ := g.volumeMeasure_isLocallyFinite
  let _ := proper_of_complete hc hd
  obtain ⟨η,hη,ht,_,hone,hs,hg⟩ := D.exists_intrinsic_ball_cutoff hc p h₁
  have hr' : 0 < r := by linarith
  have hV := volume_ball_ne_top hc hd
  have hB := (measureContraction_of_ricci D (by omega) hdim hc hd hr).bishopGromov hV
  have hvol : (g.volumeMeasure (ball p (6*r))).toReal ≤
      volumeRatio g.volumeMeasure 2 p 1 * (6*r)^4 :=
    (div_le_iff₀ (by positivity : 0 < (6*r)^4)).mp
      (hB p (show (1:ℝ) ∈ Set.Ioi 0 from by norm_num) (show 6*r ∈ Set.Ioi 0 from by change 0<6*r; positivity) (by linarith))
  let b := (ball p (6*r)).indicator (fun _ : X => (heatCutoffConstant/r)^2)
  have hi : Integrable b g.volumeMeasure :=
    (integrableOn_const (hV p (6*r) (by positivity))).integrable_indicator measurableSet_ball
  have hηs (x : X) (hx : x ∈ tsupport η) : dist p x ≤ 5*r :=
    (hd _ _).le.trans (hs hx)
  have hb (x) : g.inner x (D.gradient η x) (D.gradient η x) ≤ b x := by
    unfold b
    by_cases hx : x ∈ ball p (6*r)
    · rw [indicator_of_mem hx]
      exact hg x
    have ht' : x ∉ tsupport η := by
      intro h
      exact hx (mem_ball.mpr (by rw [dist_comm]; linarith [hηs x h]))
    rw [indicator_of_notMem hx,D.gradient_eq_zero_of_notMem_tsupport ht']
    simp
  have hh := projective_caccioppoli K hf j hη ht hp
    (fun x hx => hm x (hηs x (subset_tsupport η hx))) hi hb
  have hs₁ : Integrable (fun x => (η x)^2 * projectiveDensity D F j x) g.volumeMeasure := by
    simp_rw [pow_two]
    exact ((hη.continuous.mul hη.continuous).mul
      (projectiveDensity_continuous K hf j)).integrable_of_hasCompactSupport ht.mul_right.mul_right
  have he : (∫ x in ball p r, projectiveDensity D F j x ∂g.volumeMeasure) =
      ∫ x in ball p r, (η x)^2 * projectiveDensity D F j x ∂g.volumeMeasure := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have h : dist p x < r := by rw [dist_comm]; exact mem_ball.mp hx
    rw [hone x (by rw [← hd]; exact h.le),one_pow,one_mul]
  rw [he]
  refine (setIntegral_le_integral hs₁ (Eventually.of_forall fun x =>
    mul_nonneg (sq_nonneg _) (projectiveDensity_nonneg D F j x))).trans (hh.trans ?_)
  unfold b
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvol
    (sq_nonneg (heatCutoffConstant/r))) hp.le).trans_eq ?_
  field_simp

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X] in
private theorem log_radius_bound {j : Fin n} {p : X} {d : ℕ}
    (he : HasGrowth p d (fun x => F x j)) : ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (x : X), dist p x ≤ 5*(6^(k+1)) →
        Real.log (projectiveDenom F j x) ≤ C * (k+1) := by
  obtain ⟨M,hM,h⟩ := he
  let L := 1 + (M*6^d)^2
  have hL : 1 ≤ L := le_add_of_nonneg_right (sq_nonneg _)
  have hlog := Real.log_nonneg hL
  have h₆ := Real.log_pos (by norm_num : (1:ℝ) < 6)
  refine ⟨1 + Real.log L + (2*d)*Real.log 6,by positivity,?_⟩
  intro k x hx
  let r : ℝ := 6^(k+1)
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have h₁ : ‖F x j‖ ≤ (M*6^d)*r^d := by
    rw [mul_assoc,← mul_pow]
    exact (h x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by change dist p x ≤ 5*r at hx; linarith) _) hM)
  have h₂ : projectiveDenom F j x ≤ L * (r^d)^2 := by
    rw [projectiveDenom_eq]
    unfold L
    rw [add_mul,one_mul,← mul_pow]
    exact add_le_add (one_le_pow₀ (one_le_pow₀ hr))
      (pow_le_pow_left₀ (norm_nonneg _) h₁ _)
  refine (Real.log_le_log (projectiveDenom_pos F j x) h₂).trans ?_
  have hL' : L ≠ 0 := (zero_lt_one.trans_le hL).ne'
  have hr' : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  rw [Real.log_mul hL' (pow_ne_zero _ (pow_ne_zero _ hr')),Real.log_pow,Real.log_pow]
  unfold r
  rw [Real.log_pow]
  push_cast
  nlinarith [mul_nonneg hlog (Nat.cast_nonneg (α := ℝ) k)]

theorem projective_geometric_mass (hdim : m = 2*2) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hr : ∀ z v, 0 ≤ D.ricci z v v)
    (hf : HolomorphicTuple K F) (j : Fin n) {p : X} {d : ℕ}
    (he : HasGrowth p d (fun x => F x j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      (∫ x in ball p (6^(k+1)), projectiveDensity D F j x ∂g.volumeMeasure) ≤
        C * (k+1) * (6^k)^2 := by
  obtain ⟨A,hA,hh⟩ := log_radius_bound he
  let V := volumeRatio g.volumeMeasure 2 p 1
  have hV : 0 ≤ V := volumeRatio_nonneg _ _ _ zero_lt_one
  refine ⟨A * (V*6^4*heatCutoffConstant^2) * 6^2,by positivity,fun k => ?_⟩
  refine (projective_mass K hdim hc hd hr hf j p
    (one_le_pow₀ (by norm_num)) (by positivity) (hh k)).trans_eq ?_
  unfold V
  rw [pow_succ]
  ring


end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
