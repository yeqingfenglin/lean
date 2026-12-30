import KahlerRigidity.CurveUniformizationPerron

/-!
# A logarithmic pole and a global lower barrier

An isolated zero of a proper holomorphic map supplies a pole in a
single disk. Beyond that disk the correction vanishes. The truncated
logarithm of the map gives a lower barrier on every large sublevel.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Filter Set Metric InnerProductSpace
open scoped Manifold Topology

namespace KahlerRigidity.Liu.Curve

local notation "E₁" => (Fin 1 → ℂ)
local notation "I₁" => 𝓘(ℂ,E₁)
local notation "Iℂ" => 𝓘(ℂ,ℂ)

variable {X : Type*} [MetricSpace X] [ChartedSpace E₁ X] {u v : X → ℝ} {x : X}
    {p : X} {f : X → ℂ} {R : ℝ}

theorem harmonic_log_norm [IsManifold I₁ 1 X] (hf : MDifferentiable I₁ Iℂ f)
    (hx : f x ≠ 0) : HarmonicGerm (fun y => Real.log ‖f y‖) x := by
  let c := centered x
  apply c.of_center
  have ha : AnalyticAt ℂ (f ∘ c.e.symm) 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [c.e.open_target.mem_nhds c.target_zero] with z hz
    exact ((hf _).comp z (c.inv z hz)).differentiableAt
  exact ha.harmonicAt_log_norm (by simp [c.symm_zero,hx])

structure LogPole (f : X → ℂ) (p : X) where
  hol : MDifferentiable I₁ Iℂ f
  proper : IsProperMap f
  zero : f p = 0
  s : ℝ
  pos : 0 < s
  l : X → ℝ
  nonpos : ∀ x, l x ≤ 0
  cont : ∀ x, x ≠ p → ContinuousAt l x
  local_eq : ∀ᶠ y in 𝓝 p, ‖f y‖ < s ∧ (y ≠ p →
    f y ≠ 0 ∧ l y = Real.log ‖f y‖ - Real.log s)
  outer : ∀ y, s ≤ ‖f y‖ → l y = 0
  support : ∀ y, y ≠ p → LowerGerm ((fun z => Real.log (max ‖f z‖ s)) + l) y

variable [IsManifold I₁ 1 X]

theorem logPole_exists [ProperSpace X] (hf : MDifferentiable I₁ Iℂ f)
    (hp : IsProperMap f) (hz : f p = 0) (hfin : {x | f x = 0}.Finite) :
    Nonempty (LogPole f p) := by
  classical
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hfin.sdiff (t:={p})).isClosed.isOpen_compl.mem_nhds
      (show p ∈ ({x | f x = 0} \ {p})ᶜ from fun h => h.2 rfl))
  have hn (z : X) (hb : z ∈ closedBall p r) (hz : z ≠ p) : f z ≠ 0 :=
    fun h => hball hb ⟨h,hz⟩
  have hc := hf.continuous.norm
  obtain ⟨s,hs,hmin⟩ : ∃ s : ℝ, 0 < s ∧ ∀ y ∈ sphere p r, s < ‖f y‖ := by
    by_cases he : (sphere p r).Nonempty
    · obtain ⟨z,hz,h⟩ := (isCompact_sphere p r).exists_isMinOn he hc.continuousOn
      have ht := norm_pos_iff.mpr (hn z (sphere_subset_closedBall hz)
        (fun h => by simp [h,hr.ne] at hz))
      exact ⟨_,half_pos ht,fun y hy => (half_lt_self ht).trans_le (h hy)⟩
    exact ⟨1,one_pos,fun y hy => (he ⟨y,hy⟩).elim⟩
  let u := fun z => Real.log (max ‖f z‖ s)
  have hc' : Continuous u :=
    (hc.sup continuous_const).log fun z => (hs.trans_le (le_max_right ‖f z‖ s)).ne'
  let l := fun z => if dist z p < r ∧ z ≠ p then Real.log ‖f z‖ - u z else 0
  have hout (z : X) (ht : s ≤ ‖f z‖) : l z = 0 := by simp [l,u,max_eq_left ht]
  have hoff (z : X) (ht : r ≤ dist z p) : ∀ᶠ y in 𝓝 z, l y = 0 := by
    rcases ht.eq_or_lt with h|h
    · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds
        (hmin z (mem_sphere.mpr h.symm))] with y hy
      exact hout y (le_of_lt hy)
    filter_upwards [(isOpen_lt continuous_const (continuous_id.dist (continuous_const (y:=p)))).mem_nhds h] with y hy
    exact if_neg (fun h => (not_lt.mpr (le_of_lt hy)) h.1)
  refine ⟨⟨hf,hp,hz,s,hs,l,?_,?_,?_,hout,?_⟩⟩
  · intro z
    unfold l
    split_ifs with h
    · exact sub_nonpos.mpr (Real.log_le_log
        (norm_pos_iff.mpr (hn z (ball_subset_closedBall h.1) h.2)) (le_max_left _ _))
    exact le_rfl
  · intro z he
    by_cases h : dist z p < r
    · refine (((hc.continuousAt.log (norm_ne_zero_iff.mpr (hn z
        (ball_subset_closedBall h) he))).sub hc'.continuousAt)).congr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr h), isOpen_ne_fun continuous_id continuous_const |>.mem_nhds he] with y hy he'
      exact (if_pos (And.intro (mem_ball.mp hy) (show y ≠ p from he'))).symm
    exact continuousAt_const.congr ((hoff z (not_lt.mp h)).mono (fun _ h => h.symm))
  · filter_upwards [ball_mem_nhds p hr,(isOpen_lt hc continuous_const).mem_nhds
      (show ‖f p‖ < s by simpa [hz])] with y hy hy'
    exact ⟨hy',fun he => ⟨hn y (ball_subset_closedBall hy) he,by
      simp [l,u,mem_ball.mp hy,he,max_eq_right (le_of_lt hy')]⟩⟩
  · intro z he
    by_cases h : dist z p < r
    · refine (harmonic_log_norm hf (hn z (ball_subset_closedBall h) he)).lower.congr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr h), isOpen_ne_fun continuous_id continuous_const |>.mem_nhds he] with y hy he'
      change u y + l y = _
      simp [l,mem_ball.mp hy,show y ≠ p from he']
    have hlow : LowerGerm u z := by
      rcases le_total ‖f z‖ s with hh|hh
      · refine (HarmonicGerm.const (Real.log s)).lower.support (by simp [u,max_eq_right hh]) ?_
        exact Eventually.of_forall fun _ => Real.log_le_log hs (le_max_right _ _)
      have ht := hs.trans_le hh
      refine (harmonic_log_norm hf (norm_pos_iff.mp ht)).lower.support (by
        simp [u,max_eq_left hh]) ?_
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds ht] with y hy
      exact Real.log_le_log hy (le_max_left _ _)
    refine hlow.congr ?_
    filter_upwards [hoff z (not_lt.mp h)] with y hy
    exact (congrArg (u y + ·) hy).trans (add_zero _)

namespace LogPole

variable (P : LogPole f p)

open Classical in
def weight (P : LogPole f p) (x : X) : X → ℝ := if x = p then 0 else P.l

omit [IsManifold I₁ 1 X] in
@[simp] theorem weight_p : P.weight p = 0 := if_pos rfl

omit [IsManifold I₁ 1 X] in
theorem weight_of_ne (hx : x ≠ p) : P.weight x = P.l := if_neg hx

omit [IsManifold I₁ 1 X] in
theorem small (A : ℝ) : ∀ᶠ y in 𝓝 p, y ≠ p → P.l y < A := by
  have ht := Real.exp_pos (A + Real.log P.s)
  filter_upwards [P.local_eq,(isOpen_lt P.hol.continuous.norm continuous_const).mem_nhds
    (show ‖f p‖ < Real.exp (A + Real.log P.s) by simpa [P.zero] using ht)] with y hy h hne
  rw [(hy.2 hne).2,sub_lt_iff_lt_add]
  exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr (hy.2 hne).1)).mpr h

theorem compatible (Ω : Set X) : CompatibleWeights Ω P.weight := by
  intro x _
  by_cases hx : x = p
  · subst x
    rw [weight_p]
    filter_upwards [P.local_eq.eventually_nhds] with y hy
    refine ⟨continuousAt_const,?_⟩
    by_cases h : y = p
    · rw [h,weight_p,sub_self]
      exact HarmonicGerm.const 0
    rw [P.weight_of_ne h]
    refine (HarmonicGerm.const 0 |>.sub
      ((harmonic_log_norm P.hol (hy.self_of_nhds.2 h).1).sub (HarmonicGerm.const (Real.log P.s)))).congr ?_
    filter_upwards [hy,isOpen_compl_singleton.mem_nhds (show y ∈ ({p} : Set X)ᶜ from h)] with z hz hne
    exact congrArg (0 - ·) (hz.2 hne).2
  rw [P.weight_of_ne hx]
  filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({p} : Set X)ᶜ from hx)] with z hz
  rw [P.weight_of_ne hz,sub_self]
  exact ⟨P.cont z hz,HarmonicGerm.const 0⟩

def sublevel (f : X → ℂ) (R : ℝ) := {x | ‖f x‖ ≤ R}
def inside (f : X → ℂ) (R : ℝ) := {x | ‖f x‖ < R}
def barrier (P : LogPole f p) (R : ℝ) (y : X) := Real.log (max ‖f y‖ P.s) - Real.log R
def green (P : LogPole f p) (R : ℝ) := envelope (sublevel f R) (inside f R) P.weight

omit [IsManifold I₁ 1 X] in
theorem compact (P : LogPole f p) (R : ℝ) : IsCompact (sublevel f R) := by
  rw [show sublevel f R = f ⁻¹' closedBall 0 R by ext; simp [sublevel]]
  exact P.proper.isCompact_preimage (isCompact_closedBall _ _)

omit [IsManifold I₁ 1 X] in
theorem opened (P : LogPole f p) (R : ℝ) : IsOpen (inside f R) :=
  isOpen_lt P.hol.continuous.norm continuous_const

omit [IsManifold I₁ 1 X] [MetricSpace X] [ChartedSpace E₁ X] in
theorem subset : inside f R ⊆ sublevel f R := fun x h => show ‖f x‖ ≤ R from le_of_lt h

omit [IsManifold I₁ 1 X] in
theorem barrier_lower (hR : P.s < R) :
    PerronLower (sublevel f R) (inside f R) P.weight (P.barrier R) := by
  refine ⟨((P.hol.continuous.norm.sup continuous_const).log
    (fun z => (P.pos.trans_le (le_max_right ‖f z‖ P.s)).ne') |>.sub continuous_const).continuousOn,
    fun z hz h => ?_,fun z _ => ?_⟩
  · have he := le_antisymm (show ‖f z‖ ≤ R from hz) (not_lt.mp h)
    simp [barrier,he,max_eq_left hR.le]
  by_cases he : z = p
  · subst z
    rw [weight_p,add_zero]
    refine (HarmonicGerm.const (Real.log P.s - Real.log R)).lower.congr ?_
    filter_upwards [P.local_eq] with y hy
    simp [barrier,max_eq_right hy.1.le]
  rw [P.weight_of_ne he]
  refine ((P.support z he).sub (HarmonicGerm.const (Real.log R))).congr ?_
  filter_upwards with y
  simp only [Pi.add_apply,Pi.sub_apply,barrier]
  ring

end LogPole

end KahlerRigidity.Liu.Curve
