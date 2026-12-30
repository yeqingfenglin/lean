import Applications.RadialFrequencyPotential
import Applications.ConePotentialDbar

/-!
# Mean error bounds for the first and second variations

The averaged square of the Hessian defect controls its contraction
against the bounded gradient of a harmonic function. The other errors
are of first order in the discrepancy of the squared gradient length.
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

omit [MeasurableSpace X] [BorelSpace X] in
theorem contraction_error (D : LeviCivitaData g) (hu : ContMDiff Iᵣ I₀ ∞ u)
    (x : X) (v : TX x) :
    |g.inner x v v - D.hessian u x v v| ≤
      g.inner x v v * Real.sqrt (hessianError D u x) := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  let e := D.connection (D.gradient u) x v - v
  have hh : g.inner x e e ≤ g.inner x v v * hessianError D u x :=
    ConePotential.hessian_error_apply D u x v
  have hn : ‖e‖^2 ≤ ‖v‖^2 * hessianError D u x := by
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
    exact hh
  have he : ‖e‖ ≤ ‖v‖ * Real.sqrt (hessianError D u x) := by
    simpa only [Real.sqrt_sq (norm_nonneg e),Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg v)] using Real.sqrt_le_sqrt hn
  have hv : g.inner x v v = ‖v‖^2 := real_inner_self_eq_norm_sq v
  rw [abs_sub_comm,D.hessian_eq_inner_connection_gradient (hu x),
    ←sub_apply,←map_sub,hv]
  exact (abs_real_inner_le_norm e v).trans
    ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq (by ring))

variable [ProperSpace X]

theorem gradient_error_mean (hu : Sharp K p (L*R) δ u) :
    MeanBound g.volumeMeasure (ball p (L*R))
      (fun x => |energy D u x - 2*u x|) (3*δ*(L*R)^2) := by
  let _ := g.volumeMeasure_isLocallyFinite
  have hi : IntegrableOn (fun x => |energy D u x - 2*u x|) (ball p (L*R)) g.volumeMeasure :=
    integrable_ball_of_continuous (((energy_smooth D hu.smooth).continuous.sub
      (continuous_const.mul hu.smooth.continuous)).abs) p (L*R)
  have h := hu.gradientMean.add (MeanBound.const measure_ball_lt_top.ne (2*δ*(L*R)^2))
  refine (h.mono measurableSet_ball hi ?_).weaken (le_of_eq (by ring))
  intro x hx
  change |energy D u x - 2*u x| ≤ |energy D u x - dist p x ^ 2| + 2*δ*(L*R)^2
  have hv := abs_le.mp (hu.value x hx)
  apply abs_le.mpr
  constructor <;> linarith only [hv,le_abs_self (energy D u x - dist p x ^ 2),
    neg_le_abs (energy D u x - dist p x ^ 2)]

theorem hessian_mean_majorant (hu : Sharp K p (L*R) δ u) (hδ : 0 < δ) :
    ∃ w : X → ℝ, MeanBound g.volumeMeasure (ball p (L*R)) w (2*Real.sqrt δ) ∧
      ∀ x, Real.sqrt (hessianError D u x) ≤ w x := by
  let _ := g.volumeMeasure_isLocallyFinite
  have he := Real.sqrt_pos.mpr hδ
  have h := (hu.hessianMean.mul (inv_pos.mpr he).le).add
    (MeanBound.const measure_ball_lt_top.ne (Real.sqrt δ))
  refine ⟨_,h.weaken ?_,fun x => ?_⟩
  · have hh : (Real.sqrt δ)⁻¹ * δ = Real.sqrt δ := by
      rw [inv_mul_eq_div,div_eq_iff he.ne',←sq,Real.sq_sqrt hδ.le]
    linarith only [hh]
  rw [inv_mul_eq_div,←sub_le_iff_le_add,le_div_iff₀ he]
  nlinarith only [Real.sq_sqrt (hessianError_nonneg D u x),
    sq_nonneg (Real.sqrt (hessianError D u x) - Real.sqrt δ),hessianError_nonneg D u x]

variable {a b t C Q M α : ℝ}

def firstCost (a L C Q δ : ℝ) := C/a^2 * Q * (3*δ*L^2)

def secondCost (b L C Q δ : ℝ) := 2*b^2*C*Q*(2*Real.sqrt δ) + Q*(3*δ*L^2)

def fluxCost (a b L C Q α δ : ℝ) := 2*secondCost b L C Q δ + 2*|α| * firstCost a L C Q δ

theorem first_error_mean (hu : Sharp K p (L*R) δ u)
    (hf : ContMDiff Iᵣ I₀ ∞ f) (hR : 0 < R) (ha : 0 < a) (ht : a ≤ t)
    (hC : 0 < C) (hQ : 0 < Q)
    (hw : ∀ x ∈ ball p (L*R), |deriv weight (u x/(t*R)^2)| ≤ C)
    (hb : ∀ x ∈ ball p (L*R), f x^2 ≤ Q*M^2) :
    MeanBound g.volumeMeasure (ball p (L*R))
      (fun x => |firstError D u f (t*R) x|) (firstCost a L C Q δ * M^2) := by
  let _ := g.volumeMeasure_isLocallyFinite
  have hi := integrable_ball_of_continuous (ν:=g.volumeMeasure)
    (firstError_continuous D hu.smooth hf (t*R)).abs p (L*R)
  have h := (gradient_error_mean hu).mul
    (show 0 ≤ C/(a*R)^2 * (Q*M^2) by positivity)
  refine (h.mono measurableSet_ball hi ?_).weaken (le_of_eq ?_)
  · intro x hx
    unfold firstError
    rw [abs_mul,abs_mul,abs_div,abs_of_nonneg (sq_nonneg (t*R)),abs_of_nonneg (sq_nonneg (f x)),
      mul_right_comm]
    gcongr
    · exact hw x hx
    · exact hb x hx
  · unfold firstCost
    field_simp

theorem second_error_mean (hu : Sharp K p (L*R) δ u) (hδ : 0 < δ)
    (hf : ContMDiff Iᵣ I₀ ∞ f) (hR : 0 < R) (ht : 0 < t) (htb : t ≤ b)
    (hC : 0 < C) (hQ : 0 < Q)
    (hw : ∀ x ∈ ball p (L*R), |kernel (u x/(t*R)^2)| ≤ C)
    (hb : ∀ x ∈ ball p (L*R), energy D f x ≤ Q*M^2/R^2) :
    MeanBound g.volumeMeasure (ball p (L*R))
      (fun x => |secondError D u f (t*R) x|) (secondCost b L C Q δ * M^2) := by
  let _ := g.volumeMeasure_isLocallyFinite
  have hcont : Continuous (secondError D u f (t*R)) := by
    have he : secondError D u f (t*R) = fun x => (1/2)*fluxError D u f (t*R) 0 x := by
      funext x
      unfold fluxError
      ring
    rw [he]
    exact continuous_const.mul (fluxError_continuous D hu.smooth hf _ _)
  obtain ⟨w,hwm,hw'⟩ := hessian_mean_majorant hu hδ
  have hi := integrable_ball_of_continuous (ν:=g.volumeMeasure) hcont.abs p (L*R)
  have h := (hwm.mul (show 0 ≤ 2*(b*R)^2*C*(Q*M^2/R^2) by positivity)).add
    ((gradient_error_mean hu).mul (show 0 ≤ Q*M^2/R^2 by positivity))
  refine (h.mono measurableSet_ball hi ?_).weaken (le_of_eq ?_)
  · intro x hx
    unfold secondError
    apply (abs_sub _ _).trans
    apply add_le_add
    · rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(t*R)^2)]
      have h' := contraction_error D hu.smooth x (D.gradient f x)
      rw [mul_assoc (2*(b*R)^2*C)]
      refine mul_le_mul ?_ (h'.trans (mul_le_mul (hb x hx) (hw' x)
        (Real.sqrt_nonneg _) (by positivity))) (abs_nonneg _) (by positivity)
      exact mul_le_mul (by gcongr) (hw x hx) (abs_nonneg _) (by positivity)
    · rw [abs_mul,abs_mul,abs_of_nonneg (energy_nonneg D f x),mul_comm]
      apply mul_le_mul (hb x hx) _ (by positivity) (by positivity)
      rw [abs_of_nonneg (weight_bound _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (weight_bound _).2
  · unfold secondCost
    field_simp

theorem flux_error_mean (hu : Sharp K p (L*R) δ u) (hf : ContMDiff Iᵣ I₀ ∞ f)
    (α : ℝ)
    (h₁ : MeanBound g.volumeMeasure (ball p (L*R))
      (fun x => |firstError D u f (t*R) x|) (firstCost a L C Q δ * M^2))
    (h₂ : MeanBound g.volumeMeasure (ball p (L*R))
      (fun x => |secondError D u f (t*R) x|) (secondCost b L C Q δ * M^2)) :
    MeanBound g.volumeMeasure (ball p (L*R))
      (fun x => |fluxError D u f (t*R) α x|) (fluxCost a b L C Q α δ * M^2) := by
  let _ := g.volumeMeasure_isLocallyFinite
  have hi := integrable_ball_of_continuous (ν:=g.volumeMeasure)
    (fluxError_continuous D hu.smooth hf (t*R) α).abs p (L*R)
  have h := (h₂.mul (show (0:ℝ) ≤ 2 by norm_num)).add
    (h₁.mul (show 0 ≤ 2*|α| by positivity))
  refine (h.mono measurableSet_ball hi ?_).weaken (le_of_eq (by unfold fluxCost; ring))
  intro x _
  unfold fluxError
  exact (abs_sub _ _).trans_eq (by simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)])

theorem cost_limit {η : ℝ} (hη : 0 < η) (m : ℕ) (a b L C Q α V : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      firstCost a L C Q δ * (V*L^m) ≤ η ∧ fluxCost a b L C Q α δ * (V*L^m) ≤ η := by
  unfold fluxCost firstCost secondCost
  exact (eventually_small (by fun_prop) (by simp) hη).and
    (eventually_small (by fun_prop) (by simp) hη)

end CheegerColding.RadialFrequency
