import CriticalMT.WeakVolume
import CriticalMT.Extinction
import CriticalMT.GibbsTail

/-!
# Finite-energy solutions of the mean field equation are bounded

The normalized right-hand side of the equation has the form
c exp(-u) dV with c positive. Only this form is needed for boundedness.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)
noncomputable section
namespace CriticalMT.Weak

variable {n : ℕ} {u : ComplexModel n → EReal} {c : ℝ}

theorem bounded (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u) (hc : 0 < c)
    (he : domainMA hu = rhs u c) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ complexUnitBall n, ((-M : ℝ) : EReal) ≤ u x ∧ u x ≤ 0 := by
  obtain ⟨C,hC,hvol⟩ := tail_bound hn hu hc
  have ht (t : ℝ) : tail hu t = rhsTail u c t := by rw [tail,he,rhsTail]
  obtain ⟨t,ht₀,hz⟩ := tail_extinction hn (H := harmonicConstant n/2)
    hC (fun _ _ => ENNReal.toReal_nonneg) (rhsTail_antitone hn hu hc) (rhsTail_tendsto hn hu hc) (by
      intro t d m ht₀ hd hm h
      rw [← ht] at h
      have hv := hvol (t+2*d) _ (by positivity) (tail_volume hn hu ht₀ hd hm h)
      rwa [show (harmonicConstant n - (n:ℝ)*d/m^(1/(n:ℝ)))/2 =
        harmonicConstant n/2 - ((n:ℝ)/2)*d/m^(1/(n:ℝ)) by ring] at hv)
  exact ⟨t,ht₀,fun x hx => ⟨rhsTail_zero_bound hn hu hc hz ht₀ x hx,
    hu.nonpositive_unitBall hn x hx⟩⟩

theorem real_valued (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u) (hc : 0 < c)
    (he : domainMA hu = rhs u c) :
    (∀ x ∈ complexUnitBall n, ((u x).toReal : EReal) = u x) ∧
    IsLocallyBoundedPshOn (complexUnitBall n) (fun x => (u x).toReal) := by
  obtain ⟨M,hM,hb⟩ := bounded hn hu hc he
  have hval (x) (hx : x ∈ complexUnitBall n) : ((u x).toReal : EReal) = u x :=
    EReal.coe_toReal (hu.1 x hx).ne_top (ne_of_gt ((EReal.bot_lt_coe _).trans_le (hb x hx).1))
  refine ⟨hval,?_,?_⟩
  · intro x hx
    apply (hu.1 x hx).congr
    filter_upwards [(complexUnitBall n).isOpen.mem_nhds hx] with y hy
    exact (hval y hy).symm
  · intro x hx
    refine ⟨_,hx,le_rfl,M,fun y hy => abs_le.mpr ⟨?_,?_⟩⟩
    · rw [← EReal.coe_le_coe_iff,hval y hy]
      exact (hb y hy).1
    rw [← EReal.coe_le_coe_iff,hval y hy]
    exact (hb y hy).2.trans (by exact_mod_cast hM.le)

theorem MA_eq_bounded (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u) (hc : 0 < c)
    (he : domainMA hu = rhs u c) :
    domainMA hu = topMeasure (real_valued hn hu hc he).2 := by
  obtain ⟨p⟩ := hu.2
  have hr := real_valued hn hu hc he
  apply ambientMeasure_eq_of_smooth_test (domainMA_compl hu) (topMeasure_compl hr.2)
    (fun _ => domainMA_finite_on_compact hn (r₀ := 1) (by exact Subset.rfl) hu)
    (fun _ => topMeasure_finite_on_compact hr.2)
  intro φ
  apply tendsto_nhds_unique (tendsto_domainMA hn (r₀ := 1) (by exact Subset.rfl) hu p
    φ.continuous φ.hasCompactSupport φ.tsupport_subset)
  apply tendsto_topMeasure_of_decreasing hr.2 (fun j => (p.term_mem j).locallyBoundedPsh)
    p.antitone _ φ φ.continuous φ.hasCompactSupport φ.tsupport_subset
  intro x hx
  have hbot : u x ≠ ⊥ := by rw [← hr.1 x hx]; exact EReal.coe_ne_bot _
  simpa only [Function.comp_def,EReal.toReal_coe] using
    (EReal.tendsto_toReal (hu.1 x hx).ne_top hbot).comp (p.pointwise x hx)

end CriticalMT.Weak
