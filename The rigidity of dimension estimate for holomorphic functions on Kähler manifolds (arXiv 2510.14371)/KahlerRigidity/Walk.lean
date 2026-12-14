import KahlerRigidity.PathMetric

/-!
# Piecewise C¹ distance for the example in §5

A walk is a finite concatenation of oriented C¹ arcs. A reversed arc has
the same length, and concatenation adds lengths. Taking the infimum over
these walks gives the Riemannian path distance. All comparison estimates
are uniform over the number of pieces.
-/

noncomputable section
namespace KahlerRigidity.ExampleMetric

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {lam : ℝ} {x y z : ℂ × E} {l : ℝ}

/-- The endpoints and length of a piecewise C¹ curve. Reversal and
concatenation allow arbitrary finite subdivisions of the interval. -/
inductive Walk (lam : ℝ) : (ℂ × E) → (ℂ × E) → ℝ → Prop
  | arc (u : ℝ → ℂ) (v : ℝ → E) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
      Walk lam (u 0,v 0) (u 1,v 1) (length lam u v)
  | reverse {x y : ℂ × E} {l : ℝ} (P : Walk lam x y l) : Walk lam y x l
  | join {x y z : ℂ × E} {l m : ℝ} (P : Walk lam x y l) (Q : Walk lam y z m) : Walk lam x z (l+m)

theorem Walk.nonneg (h : Walk lam x y l) : 0 ≤ l := by
  induction h with
  | arc => exact length_nonneg ..
  | reverse _ ih => exact ih
  | join _ _ ih jh => exact add_nonneg ih jh

theorem density_antitone (hu : lam < 1) {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    density lam R ≤ density lam r :=
  Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_right (pow_le_pow_left₀ hr h 2) _) (by linarith)

theorem density_le_one (hu : lam < 1) {r : ℝ} (hr : 0 ≤ r) : density lam r ≤ 1 := by
  simpa [density] using density_antitone hu le_rfl hr

private theorem straight_arc (lam : ℝ) (x y : ℂ × E) : ∃ l, Walk lam x y l := by
  let u := fun t : ℝ => x.1 + t • (y.1 - x.1)
  let v := fun t : ℝ => x.2 + t • (y.2 - x.2)
  have hu : ContDiff ℝ 1 u := by unfold u; fun_prop
  have hv : ContDiff ℝ 1 v := by unfold v; fun_prop
  refine ⟨length lam u v, ?_⟩
  simpa [u,v] using Walk.arc (lam := lam) u v hu hv

/-- Infimum over all piecewise C¹ paths. -/
def pathDist (lam : ℝ) (x y : ℂ × E) := sInf {l : ℝ | Walk lam x y l}

theorem Walk.dist_le (h : Walk lam x y l) : pathDist lam x y ≤ l :=
  csInf_le (show BddBelow {r : ℝ | Walk lam x y r} from ⟨0, fun _ h => Walk.nonneg h⟩) h

theorem le_pathDist {r : ℝ} (h : ∀ l, Walk lam x y l → r ≤ l) : r ≤ pathDist lam x y :=
  le_csInf (straight_arc ..) h

theorem pathDist_nonneg (lam : ℝ) (x y : ℂ × E) : 0 ≤ pathDist lam x y :=
  le_pathDist (fun _ h => h.nonneg)

theorem pathDist_comm (lam : ℝ) (x y : ℂ × E) : pathDist lam x y = pathDist lam y x :=
  le_antisymm (le_pathDist fun _ h => h.reverse.dist_le)
    (le_pathDist fun _ h => h.reverse.dist_le)

theorem pathDist_triangle (lam : ℝ) (x y z : ℂ × E) :
    pathDist lam x z ≤ pathDist lam x y + pathDist lam y z := by
  rw [← sub_le_iff_le_add]
  apply le_pathDist
  intro l h
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  apply le_pathDist
  intro m k
  rw [sub_le_iff_le_add,add_comm]
  exact (h.join k).dist_le

theorem pathDist_le_single (lam : ℝ) (z : ℂ) (w : E) :
    pathDist lam (0 : ℂ × E) (z,w) ≤ distance lam z w := by
  apply le_csInf ⟨_, straight_mem lam z w⟩
  rintro _ ⟨u,v,hu,hv,hu₀,rfl,hv₀,rfl,rfl⟩
  have h := Walk.arc (lam := lam) u v hu hv
  rw [hu₀,hv₀] at h
  exact h.dist_le

theorem pathDist_upper (hupp : lam < 1) (x y : ℂ × E) :
    pathDist lam x y ≤ 2 * dist x y := by
  let u := fun t : ℝ => x.1 + t • (y.1 - x.1)
  let v := fun t : ℝ => x.2 + t • (y.2 - x.2)
  have hu : ContDiff ℝ 1 u := by unfold u; fun_prop
  have hv : ContDiff ℝ 1 v := by unfold v; fun_prop
  have h : Walk lam x y (length lam u v) := by
    simpa [u,v] using Walk.arc (lam := lam) u v hu hv
  refine h.dist_le.trans ?_
  have hbound (t : ℝ) : speed lam u v t ≤ 2 * dist x y := by
    have hd₁ : deriv u t = y.1 - x.1 := by
      simpa [u] using (((hasDerivAt_id' t).smul_const (y.1-x.1)).const_add x.1).deriv
    have hd₂ : deriv v t = y.2 - x.2 := by
      simpa [v] using (((hasDerivAt_id' t).smul_const (y.2-x.2)).const_add x.2).deriv
    unfold speed
    rw [hd₁,hd₂]
    have hs₁ : density lam ‖u t‖ * ‖y.1-x.1‖ ≤ dist x y := by
      refine (mul_le_of_le_one_left (norm_nonneg _) (density_le_one hupp (norm_nonneg _))).trans ?_
      rw [← dist_eq_norm, dist_comm]
      exact le_max_left ..
    have hs₂ : ‖y.2-x.2‖ ≤ dist x y := by
      rw [← dist_eq_norm, dist_comm]
      exact le_max_right ..
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have ha := pow_le_pow_left₀ (mul_nonneg (density_pos _ _).le (norm_nonneg _)) hs₁ 2
    have hb := pow_le_pow_left₀ (norm_nonneg _) hs₂ 2
    nlinarith [sq_nonneg (dist x y)]
  refine (intervalIntegral.integral_mono_on zero_le_one
    ((speed_continuous lam hu hv).intervalIntegrable _ _)
    (intervalIntegrable_const (c := 2 * dist x y)) (fun t _ => hbound t)).trans_eq ?_
  simp

theorem pathDist_self (hu : lam < 1) (x : ℂ × E) : pathDist lam x x = 0 :=
  le_antisymm (by simpa using pathDist_upper hu x x) (pathDist_nonneg ..)

private lemma arc_reach [CompleteSpace E] {v : ℝ → E} (hv : ContDiff ℝ 1 v)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ‖v t - v s‖ ≤ ∫ r in (0:ℝ)..1, ‖deriv v r‖ := by
  have h := intervalIntegral.norm_integral_le_integral_norm (f := deriv v) (μ := volume) hst
  rw [intervalIntegral.integral_deriv_eq_sub (fun r _ => hv.differentiable one_ne_zero r)
      (hv.continuous_deriv_one.intervalIntegrable _ _)] at h
  exact h.trans (intervalIntegral.integral_mono_interval hs hst ht
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (hv.continuous_deriv_one.norm.intervalIntegrable _ _))

theorem Walk.tail [CompleteSpace E] (h : Walk lam x y l) : ‖y.2 - x.2‖ ≤ l := by
  induction h with
  | arc u v hu hv =>
    refine (arc_reach hv le_rfl zero_le_one le_rfl).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      (hv.continuous_deriv_one.norm.intervalIntegrable _ _)
      ((speed_continuous lam hu hv).intervalIntegrable _ _) (fun t _ => ?_)
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  | reverse _ ih => rw [norm_sub_rev]; exact ih
  | join _ _ ih jh =>
    rw [add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add jh ih)

/-- M is the Euclidean length of the projection to the first line. It
simultaneously bounds displacement and controls the conformal density along
the entire path, regardless of which endpoint is used. -/
theorem Walk.head (hupp : lam < 1) (h : Walk lam x y l) :
    ∃ M : ℝ, ‖y.1 - x.1‖ ≤ M ∧
      ∀ R : ℝ, ‖x.1‖ + M ≤ R ∨ ‖y.1‖ + M ≤ R → density lam R * M ≤ l := by
  induction h with
  | arc u v hu hv =>
    let M := ∫ r in (0:ℝ)..1, ‖deriv u r‖
    refine ⟨M,arc_reach hu le_rfl zero_le_one le_rfl,fun R hR => ?_⟩
    unfold M
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul hu.continuous_deriv_one.norm).intervalIntegrable _ _)
      ((speed_continuous lam hu hv).intervalIntegrable _ _) (fun t ht => ?_)
    have hh : ‖u t‖ ≤ R := by
      rcases hR with hR|hR
      · have hb : ‖u t - u 0‖ ≤ M := arc_reach hu le_rfl ht.1 ht.2
        change ‖u 0‖ + M ≤ R at hR
        linarith [norm_sub_norm_le (u t) (u 0)]
      · have hb : ‖u 1 - u t‖ ≤ M := arc_reach hu ht.1 ht.2 le_rfl
        rw [norm_sub_rev] at hb
        change ‖u 1‖ + M ≤ R at hR
        linarith [norm_sub_norm_le (u t) (u 1)]
    refine (mul_le_mul_of_nonneg_right (density_antitone hupp (norm_nonneg _) hh)
      (norm_nonneg _)).trans ?_
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  | reverse _ ih =>
    obtain ⟨M,hM,hb⟩ := ih
    exact ⟨M,by rw [norm_sub_rev]; exact hM,fun R hR => hb R hR.symm⟩
  | @join x y z l m _ _ ih jh =>
    obtain ⟨M,hM,hb⟩ := ih
    obtain ⟨N,hN,hc⟩ := jh
    refine ⟨M+N, ?_, fun R hR => ?_⟩
    · rw [add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add hN hM)
    rw [mul_add]
    have hM₀ := (norm_nonneg _).trans hM
    have hN₀ := (norm_nonneg _).trans hN
    rcases hR with hR|hR
    · exact add_le_add (hb R (.inl (by linarith)))
        (hc R (.inl (by linarith [norm_sub_norm_le y.1 x.1])))
    · rw [norm_sub_rev] at hN
      exact add_le_add (hb R (.inr (by linarith [norm_sub_norm_le y.1 z.1])))
        (hc R (.inr (by linarith)))

end KahlerRigidity.ExampleMetric
