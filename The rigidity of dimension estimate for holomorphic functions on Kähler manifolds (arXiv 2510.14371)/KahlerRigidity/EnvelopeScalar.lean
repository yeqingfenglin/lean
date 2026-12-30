import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

/-!
# Compact localization of the logarithmic sup-convolution

The positive kernel avoids evaluating the logarithm at zeros. Its
logarithm has an explicit upper bound with a negative quadratic term,
so all maximizing points near a fixed basepoint lie in one compact
positive level set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Filter Set Metric Real
open scoped Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure.Envelope

variable {X : Type*} [MetricSpace X] {p : X} {k : ℕ} {C : ℝ} {u : X → ℝ}


def kernel (u : X → ℝ) (x y : X) : ℝ := u y * exp (-(dist x y)^2)

def peak (u : X → ℝ) (x : X) : ℝ := sSup (range (kernel u x))

def value (u : X → ℝ) (x : X) : ℝ := log (peak u x)

lemma log_kernel (x : X) {y : X} (hy : 0 < u y) :
    log (kernel u x y) = log (u y) - (dist x y)^2 := by
  rw [kernel,log_mul hy.ne' (exp_pos _).ne',log_exp,sub_eq_add_neg]

lemma log_upper (hg : ∀ z, u z ≤ C * (1 + dist p z)^k)
    (x : X) {y : X} (hy : 0 < u y) :
    log (kernel u x y) + (dist x y)^2/2 ≤
      log (|C| + 1) + (k:ℝ)^2/2 + (k:ℝ)*log (1+dist p x) := by
  have ht : 1+dist p y ≤ (1+dist p x)*(1+dist x y) := by
    linarith only [dist_triangle p x y,
      mul_nonneg (dist_nonneg (x:=p) (y:=x)) (dist_nonneg (x:=x) (y:=y))]
  have h : u y ≤ (|C|+1) * ((1+dist p x)*(1+dist x y))^k :=
    (hg y).trans (mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
      (pow_le_pow_left₀ (by positivity) ht _) (by positivity) (by positivity))
  have hh := log_le_log hy h
  rw [log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by positivity)] at hh
  have he : log (1+dist x y) ≤ dist x y := by
    simpa using log_le_sub_one_of_pos (by positivity : 0 < 1+dist x y)
  rw [log_kernel x hy]
  linarith only [hh,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) k),
    sq_nonneg ((k:ℝ)-dist x y)]

lemma kernel_le (hn : ∀ x, 0 ≤ u x) (x y : X) : kernel u x y ≤ u y := by
  apply mul_le_of_le_one_right (hn y)
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

theorem localization [ProperSpace X] (hu : Continuous u) (hn : ∀ x, 0 ≤ u x)
    (hp : ∃ x, 0 < u x) (hg : ∀ z, u z ≤ C * (1 + dist p z)^k) (x : X) :
    ∃ S : Set X, IsCompact S ∧ S.Nonempty ∧ (∀ y ∈ S, 0 < u y) ∧
      ∀ᶠ z in 𝓝 x, ∀ y, y ∉ S → ∃ a ∈ S, kernel u z y < kernel u z a := by
  obtain ⟨a,ha⟩ := hp
  let c := kernel u x a / 2
  have hk : 0 < kernel u x a := mul_pos ha (exp_pos _)
  have hc : 0 < c := half_pos hk
  let B := log (|C|+1) + (k:ℝ)^2/2 + (k:ℝ)*log (2+dist p x)
  let S := closedBall x (2*(B-log c)+2) ∩ {y | c ≤ u y}
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hu)
  have hmem {z y : X} (hz : dist x z < 1) (h : c ≤ kernel u z y) : y ∈ S := by
    have hl := h.trans (kernel_le hn z y)
    have h' := log_upper hg z (hc.trans_le hl)
    have hlog := log_le_log (by positivity : 0 < 1 + dist p z)
      (show 1+dist p z ≤ 2+dist p x by linarith [dist_triangle p x z])
    refine ⟨mem_closedBall.mpr ?_,hl⟩
    rw [dist_comm]
    unfold B
    linarith only [hz,h',log_le_log hc h,
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) k),
      dist_triangle x z y,sq_nonneg (dist z y - 1),dist_nonneg (x:=z) (y:=y)]
  have haS : a ∈ S := hmem (by simp : dist x x < 1) (half_lt_self hk).le
  refine ⟨S,hs,⟨a,haS⟩,fun y hy => hc.trans_le hy.2,?_⟩
  have ht : Continuous (fun z => kernel u z a) := by unfold kernel; fun_prop
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := x) zero_lt_one),
    (ht.continuousAt (x := x)).eventually (lt_mem_nhds (half_lt_self hk))] with z hz hza y hy
  have hz' : dist x z < 1 := by rw [dist_comm]; exact hz
  exact ⟨a,haS,(lt_of_not_ge (fun h => hy (hmem hz' h))).trans hza⟩


lemma peak_on (hu : Continuous u) {S : Set X} (hc : IsCompact S) (hne : S.Nonempty)
    {z : X} (hl : ∀ y, y ∉ S → ∃ a ∈ S, kernel u z y < kernel u z a) :
    peak u z = sSup (kernel u z '' S) ∧
      (∀ y, kernel u z y ≤ peak u z) ∧ ∃ y ∈ S, kernel u z y = peak u z := by
  have hcont : Continuous (kernel u z) := by unfold kernel; fun_prop
  obtain ⟨y,hy,he,hm⟩ := hc.exists_sSup_image_eq_and_ge hne hcont.continuousOn
  have hall (a : X) : kernel u z a ≤ kernel u z y := by
    by_cases ha : a ∈ S
    · exact hm a ha
    obtain ⟨b,hb,hlt⟩ := hl a ha
    exact hlt.le.trans (hm b hb)
  have hp : peak u z = kernel u z y := by
    apply le_antisymm
    · exact csSup_le ⟨_,mem_range_self y⟩ (by rintro _ ⟨a,rfl⟩; exact hall a)
    · exact le_csSup ⟨kernel u z y,by rintro _ ⟨a,rfl⟩; exact hall a⟩ (mem_range_self _)
  rw [hp]
  exact ⟨he.symm,hall,y,hy,rfl⟩

variable [ProperSpace X]

theorem peak_properties (hu : Continuous u) (hn : ∀ x, 0 ≤ u x)
    (hp : ∃ x, 0 < u x) (hg : ∀ z, u z ≤ C * (1 + dist p z)^k) (x : X) :
    0 < peak u x ∧ (∀ y, kernel u x y ≤ peak u x) ∧
      ∃ y, 0 < u y ∧ kernel u x y = peak u x := by
  obtain ⟨S,hc,hne,hs,h⟩ := localization hu hn hp hg x
  obtain ⟨-,hm,y,hy,he⟩ := peak_on hu hc hne h.self_of_nhds
  exact ⟨(mul_pos (hs _ hy) (exp_pos _)).trans_eq he,hm,y,hs _ hy,he⟩

theorem value_continuous (hu : Continuous u) (hn : ∀ x, 0 ≤ u x)
    (hp : ∃ x, 0 < u x) (hg : ∀ z, u z ≤ C * (1 + dist p z)^k) :
    Continuous (value u) := by
  have hcont : Continuous (Function.uncurry (kernel u)) := by
    unfold Function.uncurry kernel
    fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨S,hc,hne,-,h⟩ := localization hu hn hp hg x
  have hpeak : ContinuousAt (peak u) x := by
    refine (hc.continuous_sSup (f:=kernel u) hcont).continuousAt.congr ?_
    exact h.mono fun _ hz => (peak_on hu hc hne hz).1.symm
  exact hpeak.log (peak_properties hu hn hp hg x).1.ne'

theorem value_lower (hu : Continuous u) (hn : ∀ x, 0 ≤ u x)
    (hp : ∃ x, 0 < u x) (hg : ∀ z, u z ≤ C * (1 + dist p z)^k)
    (x : X) {y : X} (hy : 0 < u y) :
    log (u y) - (dist x y)^2 ≤ value u x := by
  rw [← log_kernel x hy]
  exact log_le_log (mul_pos hy (exp_pos _)) ((peak_properties hu hn hp hg x).2.1 y)

theorem value_upper (hu : Continuous u) (hn : ∀ x, 0 ≤ u x)
    (hp : ∃ x, 0 < u x) (hg : ∀ z, u z ≤ C * (1 + dist p z)^k) (x : X) :
    value u x ≤ log (|C|+1) + (k:ℝ)^2/2 + (k:ℝ)*log (1+dist p x) := by
  obtain ⟨y,hy,he⟩ := (peak_properties hu hn hp hg x).2.2
  rw [value,← he]
  exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 2))).trans (log_upper hg x hy)

end KahlerRigidity.Liu.ParallelComplexStructure.Envelope
