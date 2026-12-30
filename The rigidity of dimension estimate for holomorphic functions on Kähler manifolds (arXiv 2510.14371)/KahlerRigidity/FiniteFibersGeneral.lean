import KahlerRigidity.FiniteFibersFlux
import KahlerRigidity.FiniteFibersEnergy
import KahlerRigidity.FiniteFibersStokes

/-!
# Removing the flux for arbitrary polynomial growth on a surface

Integrable Jacobian mass on the support and a logarithmic energy
bound replace the pointwise linear gradient estimate. No finite-volume
assumption on the source of a branch is needed.
-/


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

open Set Filter MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {F : X → Fin n → ℂ}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 (m+1)) y
local notation "TX" => TangentSpace (𝓡 (m+1))
local notation "Iᵣ" => 𝓡 (m+1)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)

open UniformWeight

open Metric

variable [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X]

theorem flux_piola (D : LeviCivitaData g) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p : X)
    (W : (x : X) → TangentSpace (𝓡 (m+1)) x)
    (hz : ∀ {v : X → ℝ}, ContMDiff Iᵣ R ∞ v → HasCompactSupport v →
      Integrable (fun x => mvfderiv Iᵣ v x (W x)) g.volumeMeasure ∧
        (∫ x, mvfderiv Iᵣ v x (W x) ∂g.volumeMeasure) = 0)
    {u : X → ℝ} (hu : ContMDiff Iᵣ R ∞ u)
    (h₁ : Integrable (fun x => mvfderiv Iᵣ u x (W x)) g.volumeMeasure)
    {J Φ : X → ℝ} (hj : Integrable J g.volumeMeasure)
    (hJ : ∀ x, 0 ≤ J x) (hΦ : ∀ x, 0 ≤ Φ x) (hi : Continuous Φ)
    {C : ℝ} (hc' : 0 ≤ C) (he : ∀ k : ℕ,
      (∫ x in ball p (6^(k+1)), Φ x ∂g.volumeMeasure) ≤ C * (k+1) * (6^k)^2)
    (hb : ∀ x, (u x)^2 * g.inner x (W x) (W x) ≤ J x * Φ x) :
    (∫ x, mvfderiv Iᵣ u x (W x) ∂g.volumeMeasure) = 0 := by
  let _ := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  choose η hη hηc hηb hη1 hηs hηg using (fun k : ℕ =>
    D.exists_intrinsic_ball_cutoff hc p (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 6) (n := k)))
  let f (k : ℕ) (x : X) := mvfderiv Iᵣ (fun y => η k y * u y) x (W x)
  have HI (k : ℕ) : Integrable (f k) g.volumeMeasure ∧ (∫ x, f k x ∂g.volumeMeasure) = 0 :=
    hz ((hη k).mul hu) (hηc k).mul_right
  let v (x : X) := mvfderiv Iᵣ u x (W x)
  let f₁ (k : ℕ) (x : X) := η k x * v x
  let f₂ (k : ℕ) (x : X) := f₁ k x - f k x
  have hf (k : ℕ) (x : X) : f₂ k x = -(u x * mvfderiv Iᵣ (η k) x (W x)) := by
    dsimp only [f₂,f₁,v,f]
    rw [mvfderiv_fun_mul ((hη k x).mdifferentiableAt (by simp))
        ((hu x).mdifferentiableAt (by simp))]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  have hb' (k : ℕ) (x : X) : ‖f₁ k x‖ ≤ |v x| := by
    rw [Real.norm_eq_abs,show f₁ k x = η k x * v x from rfl,abs_mul,abs_of_nonneg (hηb k x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hηb k x).2
  have hi₁ (k : ℕ) : Integrable (f₁ k) g.volumeMeasure :=
    h₁.abs.mono' ((hη k).continuous.aestronglyMeasurable.mul h₁.aestronglyMeasurable)
      (Eventually.of_forall (hb' k))
  have hlim (x : X) : Tendsto (fun k => f₁ k x) atTop (𝓝 (v x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<6)).eventually
      (eventually_ge_atTop ((g.edist p x).toReal))] with k hk
    dsimp only [f₁]
    rw [hη1 k x hk,one_mul]
  have ht := tendsto_integral_of_dominated_convergence (fun x => |v x|)
    (fun k => (hi₁ k).aestronglyMeasurable) h₁.abs (fun k => Eventually.of_forall (hb' k))
    (Eventually.of_forall hlim)
  have ht' : Tendsto (fun k => ∫ x, f₂ k x ∂g.volumeMeasure) atTop (𝓝 (∫ x, v x ∂g.volumeMeasure)) := by
    refine ht.congr' (Eventually.of_forall fun k => ?_)
    dsimp only [f₂]
    rw [integral_sub (hi₁ k) (HI k).1,(HI k).2,sub_zero]
  refine limit_flux_zero p (hj.const_mul (heatCutoffConstant^2))
    (fun x => mul_nonneg (sq_nonneg _) (hJ x)) hΦ
    (fun k => (hi.continuousOn.integrableOn_compact (isCompact_closedBall p _)).mono_set
      ball_subset_closedBall) hc' he f₂ (fun k => (hi₁ k).sub (HI k).1) ht' ?_ ?_
  · intro k x hx
    rw [hf]
    by_cases h : x ∈ ball p (6^k)
    · have heq : η k =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds h] with y hy
        exact hη1 k y (by rw [← hd,dist_comm]; exact (mem_ball.mp hy).le)
      rw [Poincare.mvfderiv_eq_of_eventuallyEq heq,mvfderiv_const]
      simp
    have hz' : x ∉ tsupport (η k) := by
      intro h'
      have hx' : (g.edist p x).toReal ≤ 5*6^k := hηs k h'
      exact hx ⟨mem_ball.mpr (by rw [dist_comm,hd,pow_succ]; linarith [show 0 < (6:ℝ)^k by positivity]),h⟩
    rw [← D.inner_gradient,D.gradient_eq_zero_of_notMem_tsupport hz',map_zero]
    simp
  · intro k x
    rw [hf,neg_sq,mul_pow]
    have hw : 0 ≤ g.inner x (W x) (W x) := by
      by_cases h : W x = 0
      · simp [h]
      exact (g.pos x _ h).le
    have hC := heatCutoffConstant_pos
    have hg : g.tangentNorm x (D.gradient (η k) x) ≤ heatCutoffConstant / 6^k :=
      Real.sqrt_le_iff.mpr ⟨by positivity,hηg k x⟩
    have hd' := (D.abs_mvfderiv_le_gradient_norm (η k) x (W x)).trans
      (mul_le_mul_of_nonneg_right hg (show 0 ≤ g.tangentNorm x (W x) from Real.sqrt_nonneg _))
    have hd'' := pow_le_pow_left₀ (abs_nonneg _) hd' 2
    rw [sq_abs,mul_pow,RiemannianMetric.tangentNorm,Real.sq_sqrt hw] at hd''
    refine (mul_le_mul_of_nonneg_left hd'' (sq_nonneg _)).trans ?_
    calc
      _ = (heatCutoffConstant / 6^k)^2 * ((u x)^2 * g.inner x (W x) (W x)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hb x) (sq_nonneg _)).trans_eq (by
        rw [div_pow]; ring)

variable {H : X → Fin 2 → ℂ}

theorem arbitrary_growth_stokes {p : X} {d : ℕ} (hdim : m+1 = 2*2) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hr : ∀ z v, 0 ≤ D.ricci z v v)
    (hf : HolomorphicTuple K H) (he : ∀ j, HasGrowth p d (fun x => H x j))
    (i : Fin 2 ⊕ Fin 2) (j : Fin 2) (hij : Sum.elim id id i ≠ j)
    {s : Set X} (hs : MeasurableSet s)
    (hJ : IntegrableOn (surfaceJac K H) s g.volumeMeasure)
    {u : X → ℝ} (hu : ContMDiff Iᵣ R ∞ u) (hsub : Function.support u ⊆ s)
    {M : ℝ} (hM : ∀ x, |u x * projectiveDenom H j x| ≤ M)
    (hdu : Integrable (fun x => mvfderiv Iᵣ u x (pairCofactor D H i j x)) g.volumeMeasure) :
    (∫ x, mvfderiv Iᵣ u x (pairCofactor D H i j x) ∂g.volumeMeasure) = 0 := by
  obtain ⟨C,hC,h⟩ := projective_geometric_mass K hdim hc hd hr hf j (he j)
  refine flux_piola D hc hd p _ (fun hv ht => pair_piola K hf i j hv ht) hu hdu
    ((hJ.integrable_indicator hs).const_mul (M^2)) (fun x => mul_nonneg (sq_nonneg _)
      (indicator_nonneg (fun y _ => surfaceJac_nonneg K H y) _))
    (projectiveDensity_nonneg D H j) (projectiveDensity_continuous K hf j) hC h ?_
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    let a := frame D H (Sum.inl j) x
    have ha : 0 ≤ g.inner x a a := by
      by_cases h' : a = 0
      · simp [h']
      exact (g.pos x _ h').le
    have hw := pair_norm_surface K hf i j hij x
    have hw' : 0 ≤ g.inner x (pairCofactor D H i j x) (pairCofactor D H i j x) := by
      by_cases h' : pairCofactor D H i j x = 0
      · simp [h']
      exact (g.pos x _ h').le
    have hw₀ := congrArg (fun t : ℝ => t^2) hw
    dsimp only [RiemannianMetric.tangentNorm] at hw₀
    rw [Real.sq_sqrt hw',mul_pow,Real.sq_sqrt (surfaceJac_nonneg K H x),Real.sq_sqrt ha] at hw₀
    rw [hw₀,projectiveDensity,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos (projectiveDenom_pos _ _ _))]
    have hle := pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
    rw [sq_abs,mul_pow] at hle
    have hpos := surfaceJac_nonneg K H x
    linear_combination (surfaceJac K H x * g.inner x a a) * hle
  · have hz : u x = 0 := by
      by_contra hn
      exact hx (hsub hn)
    rw [indicator_of_notMem hx,hz]
    simp


end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
