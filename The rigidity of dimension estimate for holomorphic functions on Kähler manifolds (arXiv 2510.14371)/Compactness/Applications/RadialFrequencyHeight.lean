import Applications.RadialFrequencyPotential

/-!
# The height at two fixed scales

The support of the height cutoff at scale t lies in the ball of radius
3tR. Its normalized integral has a common upper bound as soon as the
polynomial comparison at that one scale holds.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace CheegerColding.RadialFrequency

open PoincareMT PoincareMT.LeviCivitaData KahlerRigidity.ExtremalSplit
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

local notation "Iᵣ" => (𝓡 (m+1))
local notation "I₀" => 𝓘(ℝ,ℝ)
local notation "TX" => TangentSpace (𝓡 (m+1))


open KahlerRigidity.Liu
open ConePotential (Sharp hessianError hessianError_nonneg)

variable {p : X} {u f : X → ℝ} {K : ParallelComplexStructure D}
  {V R L δ ε : ℝ}

variable {t α a b M : ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem lower_scale (ha : 0 < a) (hat : a ≤ t) (hR : 0 < R)
    (hs : δ*L^2 ≤ a^2) {x : X}
    (hx : |u x - dist p x^2/2| ≤ δ*(L*R)^2) :
    -1 ≤ u x/(t*R)^2 ∧ (3*t*R ≤ dist p x → 2 ≤ u x/(t*R)^2) := by
  have ht := ha.trans_le hat
  have h : δ*(L*R)^2 ≤ (t*R)^2 := by
    rw [mul_pow,mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs.trans (pow_le_pow_left₀ ha.le hat _)) (sq_nonneg _)
  have hpos : 0 < (t*R)^2 := by positivity
  constructor
  · rw [le_div_iff₀ hpos]
    linarith only [(abs_le.mp hx).1,h,sq_nonneg (dist p x)]
  · intro hy
    rw [le_div_iff₀ hpos]
    nlinarith only [(abs_le.mp hx).1,h,pow_le_pow_left₀ (by positivity) hy 2,
      sq_nonneg (t*R)]

omit [MeasurableSpace X] [BorelSpace X] in
theorem upper_scale (hR : 0 < R) (ht : 1 ≤ t) (hs : δ*L^2 ≤ 1/2)
    {x : X} (hx : |u x - dist p x^2/2| ≤ δ*(L*R)^2) (h : x ∈ ball p R) :
    u x/(t*R)^2 ≤ 1 := by
  have ht' := one_pos.trans_le ht
  have hd : dist p x ≤ R := (dist_comm _ _).trans_le (mem_ball.mp h).le
  rw [div_le_iff₀ (by positivity),one_mul]
  have h₁ := pow_le_pow_left₀ hR.le (le_mul_of_one_le_left hR.le ht) 2
  have h₂ : δ*(L*R)^2 ≤ 1/2*R^2 := by
    rw [mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  linarith only [h₁,h₂,pow_le_pow_left₀ dist_nonneg hd 2,(abs_le.mp hx).2]

def heightCost (m : ℕ) (V α : ℝ) := V*3^m * (2*(3:ℝ)^α)^2

theorem height_factor {m : ℕ} (ht : 0 < t) (V α M : ℝ) :
    (t^(-((m:ℝ)+2*α)) * (2*(3*t)^α*M)^2) * (V*(3*t)^m) =
      heightCost m V α * M^2 := by
  rw [Real.rpow_neg ht.le,Real.rpow_add ht,Real.rpow_natCast,mul_comm (2:ℝ) α,
    Real.rpow_mul ht.le,Real.rpow_two,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) ht.le,
    mul_pow (3:ℝ) t m]
  unfold heightCost
  have hp := Real.rpow_pos_of_pos ht α
  field_simp

variable [ProperSpace X]

theorem height_bound (hv : VolumeControl g p V) (hu : Sharp K p (L*R) δ u)
    (hf : Continuous f) (hR : 0 < R) (ha : 0 < a) (hat : a ≤ t)
    (hs : δ*L^2 ≤ a^2) (ht : 3*t ≤ L)
    (hb : ∀ x ∈ ball p (3*t*R), |f x| ≤ 2*(3*t)^α*M) :
    A g p u f (L*R) R α t ≤ heightCost (m+1) V α *
      (M^2 * g.volumeMeasure.real (ball p R)) := by
  let _ := g.volumeMeasure_isLocallyFinite
  let S := ball p (3*t*R)
  have hsub : S ⊆ ball p (L*R) := ball_subset_ball (mul_le_mul_of_nonneg_right ht hR.le)
  have ht' := ha.trans_le hat
  let F := fun x => height ((m+1:ℕ)+2*α) R (u x) (f x) t
  have hi : IntegrableOn F S g.volumeMeasure :=
    integrable_ball_of_continuous (height_continuous hu.smooth.continuous hf _ _ _) _ _
  have he : A g p u f (L*R) R α t = ∫ x in S, F x ∂g.volumeMeasure := by
    unfold A
    have hh := setIntegral_indicator (μ:=g.volumeMeasure) (f:=F) (t:=S) (s:=ball p (L*R))
      measurableSet_ball
    rw [inter_eq_self_of_subset_right hsub] at hh
    rw [←hh]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    have hh : 3*t*R ≤ dist p x := by
      rw [dist_comm]
      exact not_lt.mp (mt mem_ball.mpr h)
    change height ((m+1:ℕ)+2*α) R (u x) (f x) t = 0
    rw [height,weight_zero ((lower_scale ha hat hR hs (hu.value x hx)).2 hh),zero_mul,mul_zero]
  rw [he]
  have hnn : 0 ≤ t^(-(((m+1:ℕ):ℝ)+2*α)) := by positivity
  have hmono := (MeanBound.const (μ:=g.volumeMeasure) (S:=S) measure_ball_lt_top.ne
    (t^(-(((m+1:ℕ):ℝ)+2*α))*(2*(3*t)^α*M)^2)).mono measurableSet_ball hi
    (fun x hx => mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (sq_nonneg (f x)) (weight_bound _).2).trans
        (by simpa using pow_le_pow_left₀ (abs_nonneg (f x)) (hb x hx) 2)) hnn)
  apply hmono.le.trans
  exact (mul_le_mul_of_nonneg_left (hv.bound R (3*t) hR (by positivity))
    (mul_nonneg hnn (sq_nonneg _))).trans_eq (by rw [←mul_assoc,height_factor ht',mul_assoc])

theorem dissipation_bound (D : LeviCivitaData g) (hu : ContMDiff Iᵣ I₀ ∞ u)
    (hf : ContMDiff Iᵣ I₀ ∞ f) (ht : 1 ≤ t) (hR : 0 < R)
    (hL : 1 ≤ L) (hs : δ*L^2 ≤ 1/2)
    (hv : ∀ x ∈ ball p (L*R), |u x-dist p x^2/2| ≤ δ*(L*R)^2) (α : ℝ) :
    4 * (∫ x in ball p R, defect D u f α x ∂g.volumeMeasure) ≤
      ∫ x in ball p (L*R), dissipation D u f (t*R) α x ∂g.volumeMeasure := by
  let _ := g.volumeMeasure_isLocallyFinite
  have hsub := ball_subset_ball (x:=p) (le_mul_of_one_le_left hR.le hL)
  have hi := integrable_ball_of_continuous (ν:=g.volumeMeasure)
    (dissipation_continuous D hu hf (t*R) α) p (L*R)
  have hn (x : X) : 0 ≤ dissipation D u f (t*R) α x :=
    mul_nonneg (mul_nonneg (by norm_num) (weight_bound _).1) (sq_nonneg _)
  apply le_trans _ (setIntegral_mono_set hi (Eventually.of_forall hn) (Eventually.of_forall hsub))
  rw [←integral_const_mul]
  exact le_of_eq (setIntegral_congr_fun measurableSet_ball (fun x hx => by
    rw [dissipation,weight_one (upper_scale hR ht hs (hv x (hsub hx)) hx),mul_one]))

end CheegerColding.RadialFrequency
