import PDEWeak.DoData
import PDEWeak.DoComparison
import PDEWeak.DoLimit
import PDEWeak.Smoothing

/-!
# The approximation argument for Do's Theorem 0.1 on the ball

The smooth-data problem below includes positive-time regularity up to the
sphere for each individual solution. It makes no assertion of uniform
derivative bounds as the data vary. At a positive time, it suffices to
estimate a tail of the approximations on a smaller closed cylinder.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Filter Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff NNReal Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian IsLocallyBoundedPshOn)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {v : ComplexModel n → ℝ} {b : ℝ}

/-- Closed time slab, including the spatial boundary. -/
def doSlab (n : ℕ) (a : ℝ) : Set (ℝ × ComplexModel n) :=
  Icc a (1/2 : ℝ) ×ˢ closedBall (0 : ComplexModel n) 1

/-- Smooth compatible solvability as in Do, Section 2.1, together with
individual positive-time boundary regularity. Only spatially constant
lateral data are needed. This remains a separate analytic input. -/
def SmoothCompatibleExistence (n : ℕ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ (w : ComplexModel n → ℝ) (φ : ℝ → ℝ), DoData b w φ →
    ∃ U : ℝ → ComplexModel n → ℝ, DoFlow b U ∧
      (∀ a ∈ Ioo 0 (1/2 : ℝ), ContDiffOn ℝ ∞ (Function.uncurry U) (doSlab n a)) ∧
      EqOn (U 0) w (closedBall (0 : ComplexModel n) 1) ∧
      ∀ t ∈ Icc 0 (1/2 : ℝ), ∀ x ∈ sphere (0 : ComplexModel n) 1, U t x = φ t

/-- A solution on the half-open cylinder. The smoothness is joint in
space and time, including at the sphere for positive times. -/
structure DoSolution (b : ℝ) (v : ComplexModel n → ℝ) (V : ℝ → ComplexModel n → ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry V) (doSlab n 0)
  initial : EqOn (V 0) v (closedBall (0 : ComplexModel n) 1)
  boundary : ∀ t ∈ Icc 0 (1/2 : ℝ), EqOn (V t) 0 (sphere (0 : ComplexModel n) 1)
  smooth : ContDiffOn ℝ ∞ (Function.uncurry V)
    (Ioo 0 (1/2 : ℝ) ×ˢ closedBall (0 : ComplexModel n) 1)
  equation : ∀ t ∈ Ioo 0 (1/2 : ℝ), ∀ x ∈ ball (0 : ComplexModel n) 1,
    (complexHessian (V t) x).PosDef ∧ ∃ d, HasDerivAt (fun r => V r x) d t ∧
      (complexHessian (V t) x).det.re = ((1-t)^n*b) * Real.exp d

/-- Retain the information about a sequence of smooth solutions that is
available before any positive-time derivative estimates. -/
structure DoApproximation (b : ℝ) (v : ComplexModel n → ℝ)
    (U : ℕ → ℝ → ComplexModel n → ℝ) (V : ℝ → ComplexModel n → ℝ) : Prop where
  flow : ∀ j, DoFlow b (U j)
  smooth : ∀ j, ∀ a ∈ Ioo 0 (1/2 : ℝ), ContDiffOn ℝ ∞ (Function.uncurry (U j)) (doSlab n a)
  lateral : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
    ∀ t ∈ Icc δ (1/2 : ℝ), EqOn (U j t) 0 (sphere (0 : ComplexModel n) 1)
  uniform : TendstoUniformlyOn (fun j => Function.uncurry (U j)) (Function.uncurry V)
    atTop (doSlab n 0)
  initial : EqOn (V 0) v (closedBall (0 : ComplexModel n) 1)
  boundary : ∀ t ∈ Icc 0 (1/2 : ℝ), EqOn (V t) 0 (sphere (0 : ComplexModel n) 1)

theorem do_approximation (hn : 0 < n) (solve : SmoothCompatibleExistence n)
    (hv : Continuous v) (hp : IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) v)
    (hz : EqOn v 0 (sphere (0 : ComplexModel n) 1)) (hb : 0 < b) :
    ∃ U V, DoApproximation b v U V := by
  obtain ⟨w,φ,hw,hi,hφ,hoff⟩ := do_compatible_data hn hv hp hz hb
  choose U hf hs hwU hl using fun j => solve b hb (w j) (φ j) (hw j)
  have hi' : TendstoUniformlyOn (fun j => U j 0) v atTop (closedBall (0 : ComplexModel n) 1) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hi ε hε] with j hj x hx
    rw [hwU j hx]
    exact hj x hx
  obtain ⟨V,hc,hV,hbV⟩ := do_uniform_limit hn hb hf hi' hl hφ
  refine ⟨U,V,hf,hs,?_,hc,hV,hbV⟩
  intro δ hδ
  filter_upwards [hoff δ hδ] with j hj t ht x hx
  exact (hl j t ⟨hδ.le.trans ht.1,ht.2⟩ x hx).trans (hj ht.1)

variable {U : ℕ → ℝ → ComplexModel n → ℝ} {V : ℝ → ComplexModel n → ℝ}

theorem DoApproximation.continuous (h : DoApproximation b v U V) :
    ContinuousOn (Function.uncurry V) (doSlab n 0) :=
  h.uniform.continuousOn (Eventually.of_forall fun j => (h.flow j).continuous).frequently

/-- The amplitude bound follows from contraction and compactness. -/
theorem DoApproximation.bounded (h : DoApproximation b v U V) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc 0 (1/2 : ℝ),
      ∀ x ∈ closedBall (0 : ComplexModel n) 1, |U j t x| ≤ M := by
  have hk : IsCompact (doSlab n 0) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn h.continuous
  refine ⟨|R|+1,by positivity,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.uniform 1 one_pos] with j hj t ht x hx
  have h₁ : |V t x - U j t x| < 1 := by
    simpa only [Function.uncurry_apply_pair, Real.dist_eq] using hj (t,x) ⟨ht,hx⟩
  have h₂ : |V t x| ≤ R := hR (t,x) ⟨ht,hx⟩
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h₂).1,(abs_le.mp h₂).2,
    (abs_lt.mp h₁).1,(abs_lt.mp h₁).2,le_abs_self R]

/-- The estimates need only hold along a tail depending on the slab.
The sequence may have unbounded derivatives near the initial corner. -/
theorem DoApproximation.solution (h : DoApproximation b v U V) (hb : 0 < b)
    (bounds : ∀ a ∈ Ioo 0 (1/2 : ℝ), ∃ N : ℕ,
      DerivativeBounds (fun j => Function.uncurry (U (j+N))) (doSlab n a)) :
    DoSolution b v V := by
  have localResult (a : ℝ) (ha : a ∈ Ioo 0 (1/2 : ℝ)) :
      ContDiffOn ℝ ∞ (Function.uncurry V) (doSlab n a) ∧
      ∀ t ∈ Ioo a (1/2 : ℝ), ∀ x ∈ ball (0 : ComplexModel n) 1,
        (complexHessian (V t) x).PosDef ∧ ∃ d, HasDerivAt (fun r => V r x) d t ∧
          (complexHessian (V t) x).det.re = ((1-t)^n*b) * Real.exp d := by
    obtain ⟨N,hN⟩ := bounds a ha
    have hk : IsCompact (doSlab n a) := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hc : Convex ℝ (doSlab n a) := (convex_Icc _ _).prod (convex_closedBall _ _)
    have hmem (t : ℝ) (ht : t ∈ Ioo a (1/2 : ℝ)) (x : ComplexModel n)
        (hx : x ∈ ball 0 1) : doSlab n a ∈ 𝓝 (t,x) :=
      prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) (closedBall_mem_nhds_of_mem hx)
    obtain ⟨r,hr⟩ := exists_between ha.2
    have hi : (interior (doSlab n a)).Nonempty := ⟨(r,0),mem_interior_iff_mem_nhds.mpr
      (hmem r hr 0 (mem_ball_self one_pos))⟩
    have hl := (h.uniform.mono (show doSlab n a ⊆ doSlab n 0 from
      fun _ hp => ⟨⟨ha.1.le.trans hp.1.1,hp.1.2⟩,hp.2⟩)).seq_tendstoUniformlyOn
      (fun j => j+N) (tendsto_atTop_mono (fun j => Nat.le_add_right j N) tendsto_id)
    have hs := fun j : ℕ => h.smooth (j+N) a ha
    refine ⟨do_smooth_limit hk hc hi hs hN hl,?_⟩
    intro t ht x hx
    exact do_equation_limit (U := fun j => U (j+N)) (V := V) hk hc (hmem t ht x hx)
      (mul_pos (pow_pos (by linarith [ht.2]) n) hb) hs hN hl
      (fun j => (h.flow (j+N)).equation t ⟨ha.1.trans ht.1,ht.2.le⟩ x hx)
  refine ⟨h.continuous,h.initial,h.boundary,?_,?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    rintro ⟨t,x⟩ ⟨ht,_⟩
    obtain ⟨a,ha,hat⟩ := exists_between ht.1
    refine ⟨Ioi a ×ˢ (univ : Set (ComplexModel n)),isOpen_Ioi.prod isOpen_univ,
      ⟨hat,mem_univ _⟩,(localResult a ⟨ha,hat.trans ht.2⟩).1.mono ?_⟩
    exact fun _ hy => ⟨⟨le_of_lt hy.2.1,hy.1.1.2.le⟩,hy.1.2⟩
  · intro t ht
    obtain ⟨a,ha,hat⟩ := exists_between ht.1
    exact (localResult a ⟨ha,hat.trans ht.2⟩).2 t ⟨hat,ht.2⟩

/-- Restrict strictly inside the existence interval to retain two-sided
time derivatives at the chosen terminal slice. -/
theorem DoSolution.slice (h : DoSolution b v V) {t : ℝ} (ht : t ∈ Ioo 0 (1/2 : ℝ)) :
    ContDiffOn ℝ ∞ (V t) (closedBall (0 : ComplexModel n) 1) :=
  h.smooth.comp (f := fun x => (t,x)) (by fun_prop) (fun _ hx => ⟨ht,hx⟩)

theorem shortTimeSmoothing_of_do
    (hex : ∀ (w : ComplexModel n → ℝ), Continuous w →
      IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) w →
      EqOn w 0 (sphere (0 : ComplexModel n) 1) →
      ∀ c : ℝ, 0 < c → ∃ W, DoSolution c w W) :
    ShortTimeSmoothing n := by
  intro w hw hp hz c hc
  obtain ⟨W,h⟩ := hex w hw hp hz c hc
  refine ⟨1/4,W,by norm_num,by norm_num,h.continuous.mono ?_,h.initial,
    fun t ht => h.boundary t ⟨ht.1,by linarith [ht.2]⟩,?_,h.slice (by norm_num)⟩
  · exact fun _ hy => ⟨⟨hy.1.1,hy.1.2.trans (by norm_num)⟩,hy.2⟩
  · intro t ht x hx
    have ht' : t ∈ Ioo 0 (1/2 : ℝ) := ⟨ht.1,by linarith [ht.2]⟩
    exact ⟨((h.slice ht').contDiffAt (closedBall_mem_nhds_of_mem hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),h.equation t ht' x hx⟩

end PDEWeak
