import CriticalMT.Definitions
import KEBall.CegrellSmoothApproximation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Extension of the critical inequality to the finite-energy class

The quadratic collars and their smooth approximations follow
`KEBall.MoserTrudinger.finiteEnergyFunctional_le_of_smooth_bound`. The
approximating energies may exceed one. We rescale continuously in the
energy before applying Fatou's lemma at each approximation step.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
open scoped ContDiff ENNReal Topology

namespace CriticalMT

variable {n : ℕ}

/-- A continuous choice of rescaling at all finite energy values. In particular
it is exactly one on the closed unit energy sublevel, including energy zero. -/
private noncomputable def scale (e : ℝ≥0∞) : ℝ := (max 1 e.toReal)⁻¹

private theorem scale_pos (e : ℝ≥0∞) : 0 < scale e :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

private theorem scale_eq_one {e : ℝ≥0∞} (he : e ≤ 1) : scale e = 1 := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top he
  rw [ENNReal.toReal_one] at h
  rw [scale, max_eq_left h, inv_one]

private theorem scale_energy_le (n : ℕ) {e : ℝ≥0∞} (he : e < ⊤) :
    ENNReal.ofReal (scale e ^ (n + 1)) * e ≤ 1 := by
  have hle : scale e ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  calc
    _ ≤ ENNReal.ofReal (scale e) * e :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (pow_le_of_le_one (scale_pos e).le hle (Nat.succ_ne_zero n))) _
    _ = ENNReal.ofReal (scale e * e.toReal) := by
      rw [ENNReal.ofReal_mul (scale_pos e).le, ENNReal.ofReal_toReal he.ne]
    _ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [scale, inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), mul_one]
      exact le_max_right _ _

private theorem scale_tendsto {e : ℝ≥0∞} (he : e < ⊤) :
    Tendsto (fun t => (scale t : EReal)) (𝓝 e) (𝓝 (scale e : EReal)) := by
  have h : Tendsto scale (𝓝 e) (𝓝 (scale e)) :=
    (tendsto_const_nhds.max (ENNReal.tendsto_toReal he.ne)).inv₀
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  exact (continuous_coe_real_ereal.tendsto _).comp h

private noncomputable def integrand (n : ℕ) (v : EReal) : ℝ≥0∞ :=
  EReal.exp (((n : ℝ) : EReal) * (((-v).toENNReal ^ (((n : ℝ)+1) / n) : ℝ≥0∞) : EReal))

private theorem continuous_integrand (n : ℕ) : Continuous (integrand n) := by
  let f (v : EReal) := (((-v).toENNReal ^ (((n : ℝ)+1) / n) : ℝ≥0∞) : EReal)
  have hf : Continuous f := continuous_coe_ennreal_ereal.comp
    (ENNReal.continuous_rpow_const.comp (EReal.continuous_toENNReal.comp continuous_neg))
  apply continuous_iff_continuousAt.mpr
  intro v
  exact (ENNReal.continuous_exp.tendsto _).comp
    (EReal.Tendsto.const_mul (hf.tendsto v)
      (Or.inl (EReal.coe_ne_bot (n : ℝ))) (Or.inl (EReal.coe_ne_top (n : ℝ))))

private theorem scaled_tendsto {e : ℝ≥0∞} (he : e < ⊤) {p : ℕ → EReal} {v : EReal}
    {e' : ℕ → ℝ≥0∞} (hE : Tendsto e' atTop (𝓝 e)) (hp : Tendsto p atTop (𝓝 v)) :
    Tendsto (fun j => (scale (e' j) : EReal) * p j) atTop (𝓝 ((scale e : EReal) * v)) :=
  have hne : (scale e : EReal) ≠ 0 := EReal.coe_ne_zero.mpr (scale_pos e).ne'
  EReal.Tendsto.mul ((scale_tendsto he).comp hE) hp (Or.inl hne) (Or.inl hne)
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))

private noncomputable def scaledIntegral {n : ℕ} (e : ℝ≥0∞) (u : ComplexModel n → EReal) : ℝ≥0∞ :=
  criticalIntegral (n : ℝ) (fun x => (scale e : EReal) * u x)

private theorem scaledIntegral_eq {e : ℝ≥0∞} (he : e ≤ 1) (u : ComplexModel n → EReal) :
    scaledIntegral e u = criticalIntegral (n : ℝ) u := by
  simp only [scaledIntegral, scale_eq_one he, EReal.coe_one, one_mul]

/-- Fatou's lemma with a varying energy normalization. Neither boundedness
of the limiting weight nor a uniform higher-exponential estimate is needed. -/
private theorem scaledIntegral_le_of_limits {C : ℝ} {p : ℕ → ComplexModel n → ℝ}
    (hp : ∀ j, IsE0 (complexUnitBall n) (p j)) {u : ComplexModel n → EReal}
    {e : ℝ≥0∞} (he : e < ⊤)
    (hE : Tendsto (fun j => boundedEnergy (hp j)) atTop (𝓝 e))
    (hlim : ∀ x ∈ complexUnitBall n, Tendsto (fun j => (p j x : EReal)) atTop (𝓝 (u x)))
    (h : ∀ j, scaledIntegral (boundedEnergy (hp j)) (fun x => (p j x : EReal)) ≤
      ENNReal.ofReal C) :
    scaledIntegral e u ≤ ENNReal.ofReal C := by
  let f (j : ℕ) (x : E n) :=
    integrand n ((scale (boundedEnergy (hp j)) : EReal) * (p j (complexCoordinates n x) : EReal))
  have hMaps : MapsTo (complexCoordinates n) (unitBall n)
      (complexUnitBall n : Set (ComplexModel n)) :=
    fun x hx => by simpa only [← mem_preimage, preimage_complexUnitBall] using hx
  have hf (j : ℕ) : AEMeasurable (f j) ((volume0 n).restrict (unitBall n)) := by
    apply aemeasurable_restrict_of_measurable_subtype isOpen_ball.measurableSet
    let q := (hp j).const_mul (scale_pos (boundedEnergy (hp j)))
    have hUpper := q.isE1.1.upperSemicontinuousOn.comp
      (complexCoordinates n).continuous.continuousOn hMaps
    have hMeas : Measurable (fun x : ↥(unitBall n) =>
        ((scale (boundedEnergy (hp j)) * p j (complexCoordinates n x) : ℝ) : EReal)) :=
      (upperSemicontinuousOn_iff_restrict.mpr hUpper).measurable
    simp only [EReal.coe_mul] at hMeas
    exact (continuous_integrand n).measurable.comp hMeas
  calc
    scaledIntegral e u =
        ∫⁻ x in unitBall n, liminf (fun j => f j x) atTop ∂volume0 n := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume0 n)
        (show MeasurableSet (unitBall n) from isOpen_ball.measurableSet)] with x hx
      exact ((continuous_integrand n).tendsto _ |>.comp
        (scaled_tendsto he hE (hlim _ (hMaps hx)))).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ x in unitBall n, f j x ∂volume0 n) atTop := lintegral_liminf_le' hf
    _ ≤ ENNReal.ofReal C := liminf_le_of_frequently_le' (.of_forall h)

/-- A bound for all smooth zero-boundary potentials of energy at most one
holds with the same constant on the full closed unit sublevel in E₁. -/
theorem criticalIntegral_le_of_smooth_bound (hn : 0 < n) {C : ℝ}
    (hSmooth : ∀ {q : ComplexModel n → ℝ} (hq : IsE0 (complexUnitBall n) q),
      ContDiff ℝ ∞ q → boundedEnergy hq ≤ 1 →
      criticalIntegral (n : ℝ) (fun x => (q x : EReal)) ≤ ENNReal.ofReal C)
    {u : ComplexModel n → EReal} (hu : IsE1 (complexUnitBall n) u)
    (hE : energy hu ≤ 1) :
    criticalIntegral (n : ℝ) u ≤ ENNReal.ofReal C := by
  let B := complexUnitBall n
  have hCollar {w : ComplexModel n → ℝ} (hw : IsE0 B w)
      {c : ℝ} (hc : 0 < c) {K : Set (ComplexModel n)} (hK : IsCompact K) (hKB : K ⊆ B)
      (hEq : EqOn w (fun x => c * ballQuadratic n x) (B \ K))
      (hLower : ∀ x ∈ B, c * ballQuadratic n x ≤ w x) :
      scaledIntegral (boundedEnergy hw) (fun x => (w x : EReal)) ≤ ENNReal.ofReal C := by
    obtain ⟨q, hq, hqC, _, _, hqLim, hqE⟩ :=
      exists_smoothApproximation_of_quadratic_collar hn hw hc hK hKB hEq hLower
    refine scaledIntegral_le_of_limits hq (boundedEnergy_lt_top hw) hqE ?_ ?_
    · exact fun x hx => (continuous_coe_real_ereal.tendsto _).comp (hqLim x hx)
    intro j
    have h := (hq j).const_mul (scale_pos (boundedEnergy (hq j)))
    have hbound : boundedEnergy h ≤ 1 := by
      rw [boundedEnergy_const_mul (hq j) (scale_pos (boundedEnergy (hq j)))]
      exact scale_energy_le n (boundedEnergy_lt_top (hq j))
    simpa only [scaledIntegral, EReal.coe_mul] using
      hSmooth h (contDiff_const.mul (hqC j)) hbound
  have hBounded {w : ComplexModel n → ℝ} (hw : IsE0 B w) :
      scaledIntegral (boundedEnergy hw) (fun x => (w x : EReal)) ≤ ENNReal.ofReal C := by
    let c (k : ℕ) : ℝ := (k : ℝ) + 1
    have hc (k : ℕ) : 0 < c k := by dsimp [c]; positivity
    let b (k : ℕ) (x : ComplexModel n) := c k * ballQuadratic n x
    let hb (k : ℕ) := (ballQuadratic_isE0 n).const_mul (hc k)
    let v (k : ℕ) (x : ComplexModel n) := max (b k x) (w x)
    let hv (k : ℕ) : IsE0 B (v k) := (hb k).of_ge hn
      (locallyBoundedPsh_max (hb k).locallyBoundedPsh hw.locallyBoundedPsh)
      (fun x hx => max_le ((hb k).nonpositive_unitBall hn x hx) (hw.nonpositive_unitBall hn x hx))
      (fun _ _ => le_max_left _ _)
    have hvBound (k : ℕ) :
        scaledIntegral (boundedEnergy (hv k)) (fun x => (v k x : EReal)) ≤ ENNReal.ofReal C := by
      let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
      have hε₀ (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
      have hεAnti : Antitone ε := fun i j hij => one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hij 1)
      have hεLim : Tendsto ε atTop (𝓝 0) :=
        (tendsto_atTop_add_const_right atTop (1 : ℝ)
          (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1
      let p (j : ℕ) (x : ComplexModel n) := max (b k x) (w x + -ε j)
      have hp (j : ℕ) : IsE0 B (p j) ∧
          ∃ K : Set (ComplexModel n), IsCompact K ∧ K ⊆ B ∧ EqOn (b k) (p j) (B \ K) :=
        (hb k).max_shift (isCompact_closure_complexUnitBall n) hw.locallyBoundedPsh
          ((hb k).nonpositive_unitBall hn) (hw.nonpositive_unitBall hn) (hε₀ j)
      let hpE (j : ℕ) := (hp j).1
      refine scaledIntegral_le_of_limits hpE (boundedEnergy_lt_top (hv k))
        (tendsto_energy_max_sub_const hn (hb k) hw hεLim hε₀ hεAnti (hv k) hpE) ?_ ?_
      · intro x _
        have hlim : Tendsto (fun j => p j x) atTop (𝓝 (v k x)) := by
          simpa only [p, v, neg_zero, add_zero] using
            (tendsto_const_nhds (x := b k x)).max ((tendsto_const_nhds (x := w x)).add hεLim.neg)
        exact (continuous_coe_real_ereal.tendsto _).comp hlim
      · intro j
        obtain ⟨K, hK, hKB, he⟩ := (hp j).2
        exact hCollar (hpE j) (hc k) hK hKB (fun x hx => (he hx).symm)
          (fun _ _ => le_max_left _ _)
    let a : E1Approximation B (fun x => (w x : EReal)) := {
      term := v
      term_mem := hv
      antitone := fun x hx i j hij => by
        apply max_le_max_right
        exact mul_le_mul_of_nonpos_right (show c i ≤ c j from
          add_le_add_left (by exact_mod_cast hij) _) (ballQuadratic_neg n hx).le
      pointwise := fun x hx => by
        have hTop : Tendsto c atTop atTop :=
          tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
        have hBot : Tendsto (fun k => b k x) atTop atBot :=
          hTop.atTop_mul_const_of_neg (ballQuadratic_neg n hx)
        apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_atBot.mp hBot) (w x)] with k hk
        change (w x : EReal) = ((max (b k x) (w x) : ℝ) : EReal)
        rw [max_eq_right hk]
      energyBound := (iSup_le (fun k => boundedEnergy_le_of_le hn hw (hv k)
        (fun _ _ => le_max_right _ _))).trans_lt (boundedEnergy_lt_top hw) }
    have hlim := tendsto_boundedEnergy hn hw.isE1 a
    rw [energy_eq_boundedEnergy hn hw] at hlim
    exact scaledIntegral_le_of_limits a.term_mem (boundedEnergy_lt_top hw)
      hlim a.pointwise hvBound
  obtain ⟨p⟩ := hu.2
  rw [← scaledIntegral_eq hE]
  exact scaledIntegral_le_of_limits p.term_mem (energy_lt_top hn hu)
    (tendsto_boundedEnergy hn hu p) p.pointwise (fun j => hBounded (p.term_mem j))

end CriticalMT
