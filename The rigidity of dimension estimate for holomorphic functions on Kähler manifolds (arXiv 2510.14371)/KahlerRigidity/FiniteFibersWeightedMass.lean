import KahlerRigidity.FiniteFibersMinorTest
import KahlerRigidity.FiniteFibersEnergy

/-!
# Mixed projective mass at arbitrary rank

Iterating the cofactor test gives an intrinsic estimate at geometric
scales. It retains the actual volume of the larger ball, so in collapsing
situations it gives more than the Euclidean volume bound.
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

open scoped ComplexConjugate
open Equiv


open CheegerColding Metric
open private log_radius_bound from KahlerRigidity.FiniteFibersEnergy

variable [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X]

theorem weighted_mass_step {H : X → Fin (n+1) → ℂ} (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hf : HolomorphicTuple K H) (i : Fin (n+1)) (p : X)
    {r M : ℝ} (h₁ : 1 ≤ r) (hp : 0 < M)
    (hm : ∀ x, dist p x ≤ 5*r → Real.log (projectiveDenom H i x) ≤ M) :
    (∫ x in ball p r, weightedVolume D H x ∂g.volumeMeasure) ≤
      M * (heatCutoffConstant/r)^2 *
        (∫ x in ball p (6*r), weightedVolume D (omitComponent H i) x ∂g.volumeMeasure) := by
  let _ := g.volumeMeasure_isLocallyFinite
  let _ := proper_of_complete hc hd
  obtain ⟨η,hη,ht,_,hone,hs,hg⟩ := D.exists_intrinsic_ball_cutoff hc p h₁
  let b := (ball p (6*r)).indicator (fun x =>
    (heatCutoffConstant/r)^2 * weightedVolume D (omitComponent H i) x)
  have hh := omit_holomorphic K hf i
  have hi : Integrable b g.volumeMeasure :=
    IntegrableOn.integrable_indicator
      ((((weightedVolume_continuous K hh).continuousOn.integrableOn_compact
      (isCompact_closedBall p _)).mono_set ball_subset_closedBall).const_mul _) measurableSet_ball
  have hηs (x : X) (hx : x ∈ tsupport η) : dist p x ≤ 5*r :=
    (hd _ _).le.trans (hs hx)
  have hb (x) : g.inner x (D.gradient η x) (D.gradient η x) *
      weightedVolume D (omitComponent H i) x ≤ b x := by
    unfold b
    by_cases hx : x ∈ ball p (6*r)
    · rw [indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (hg x) (weightedVolume_nonneg K hh _)
    have ht' : x ∉ tsupport η := by
      intro h
      exact hx (mem_ball.mpr (by rw [dist_comm]; linarith [hηs x h]))
    rw [indicator_of_notMem hx,D.gradient_eq_zero_of_notMem_tsupport ht']
    simp
  have h := weighted_caccioppoli K hf i hη ht hp
    (fun x hx => hm x (hηs x (subset_tsupport η hx))) hi hb
  have hs₁ : Integrable (fun x => (η x)^2 * weightedVolume D H x) g.volumeMeasure := by
    simp_rw [pow_two]
    exact ((hη.continuous.mul hη.continuous).mul
      (weightedVolume_continuous K hf)).integrable_of_hasCompactSupport ht.mul_right.mul_right
  have he : (∫ x in ball p r, weightedVolume D H x ∂g.volumeMeasure) =
      ∫ x in ball p r, (η x)^2 * weightedVolume D H x ∂g.volumeMeasure := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have h : dist p x < r := by rw [dist_comm]; exact mem_ball.mp hx
    rw [hone x (by rw [← hd]; exact h.le),one_pow,one_mul]
  rw [he]
  refine (setIntegral_le_integral hs₁ (Eventually.of_forall fun x =>
    mul_nonneg (sq_nonneg _) (weightedVolume_nonneg K hf x))).trans (h.trans_eq ?_)
  unfold b
  rw [integral_indicator measurableSet_ball,integral_const_mul,mul_assoc]

theorem weighted_mass (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hf : HolomorphicTuple K F) {p : X} {d : ℕ}
    (he : ∀ i, HasGrowth p d (fun x => F x i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      (∫ x in ball p (6^(k+1)), weightedVolume D F x ∂g.volumeMeasure) ≤
      C * (((k:ℝ)+1)/(6^k)^2)^n * (g.volumeMeasure (ball p (6^(k+n+1)))).toReal := by
  induction n with
  | zero =>
    refine ⟨1,zero_le_one,fun k => ?_⟩
    have heq (x : X) : weightedVolume D F x = 1 := by
      simp [weightedVolume,targetWeight,targetHeight,complexVolume]
    simp_rw [heq]
    simp [Measure.real]
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := log_radius_bound (F := F) (j := 0) (he 0)
    obtain ⟨C,hC,hc'⟩ := ih (omit_holomorphic K hf 0) (fun i => he _)
    refine ⟨A * (heatCutoffConstant/6)^2 * C,by positivity,fun k => ?_⟩
    refine (weighted_mass_step K hc hd hf 0 p
      (one_le_pow₀ (by norm_num)) (by positivity) (ha k)).trans ?_
    have h6 : 6 * (6:ℝ)^(k+1) = 6^(k+1+1) := by ring
    rw [h6]
    refine (mul_le_mul_of_nonneg_left (hc' (k+1)) (by positivity)).trans ?_
    rw [show k+1+n+1 = k+Nat.succ n+1 by omega]
    have hpow : (((k+1:ℕ) : ℝ)+1)/(6^(k+1))^2 ≤ ((k:ℝ)+1)/(6^k)^2 := by
      rw [pow_succ (6:ℝ) k]
      push_cast
      field_simp
      linarith
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpow n) hC)
      ENNReal.toReal_nonneg) (by positivity)).trans_eq ?_
    rw [pow_succ _ n,pow_succ _ k]
    ring

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
