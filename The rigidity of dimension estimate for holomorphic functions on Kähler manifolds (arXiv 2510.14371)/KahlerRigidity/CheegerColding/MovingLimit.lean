import KahlerRigidity.CheegerColding.Tangent

/-!
# Iterated limits at infinity

For each fixed accuracy the center is allowed to move by a bounded number
of radii. The bound can grow as the tolerance decreases. This property
passes to arbitrary tangents at arbitrary points, so a finite sequence
of splittings can precede the final diagonal choice of a collapsed model.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter MeasureTheory Metric
open scoped Topology

variable {X Z Y : Type*} [MetricSpace X] [MetricSpace Z] [MetricSpace Y]
  {p : X} {o q : Z} {y : Y} {n : ℕ}

/-- Arbitrarily large approximate models with controlled drift at each precision. -/
def MovingLimit (p : X) (y : Y) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ,
    ∃ (r : ℝ) (f : Y → X), 0 < r ∧ L < r ∧
      dist p (f y) ≤ C * r ∧ BallApprox y f r R ε

theorem AtInfinity.moving (h : AtInfinity p o) : MovingLimit p o := by
  intro R hR ε hε
  refine ⟨1,zero_lt_one,fun L => ?_⟩
  obtain ⟨r,f,hr,hl,hp,hf⟩ := h R hR ε hε L
  exact ⟨r,f,hr,hl,by simpa [hp] using hr.le,hf⟩

theorem MovingLimit.isometry (h : MovingLimit p o) (E : Z ≃ᵢ Y) (he : E o = y) :
    MovingLimit p y := by
  subst y
  intro R hR ε hε
  obtain ⟨C,hC,ha⟩ := h R hR ε hε
  refine ⟨C,hC,fun L => ?_⟩
  obtain ⟨r,f,hr,hL,hp,hf⟩ := ha L
  refine ⟨r,f ∘ E.symm,hr,hL,by simpa using hp,?_,?_⟩
  · intro a b ha hb
    have h₁ : dist (E.symm a) o ≤ R := by rw [← E.dist_eq, E.apply_symm_apply]; exact ha
    have h₂ : dist (E.symm b) o ≤ R := by rw [← E.dist_eq, E.apply_symm_apply]; exact hb
    simpa only [Function.comp_apply,E.symm.dist_eq] using hf.distortion _ _ h₁ h₂
  · intro x hx
    simp only [Function.comp_apply, IsometryEquiv.symm_apply_apply] at hx ⊢
    obtain ⟨a,h₁,h₂⟩ := hf.dense x hx
    exact ⟨E a,by rw [E.dist_eq]; exact h₁,by simpa using h₂⟩

theorem MovingLimit.tangent (h : MovingLimit p o) (ht : TangentAt q y) :
    MovingLimit p y := by
  intro R hR ε hε
  let δ := ε/3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨s,g,hs,_,_,hg⟩ := ht (R+3*δ) (by positivity) δ hd 1 zero_lt_one
  obtain ⟨C,hC,hlarge⟩ := h (dist (g y) o + (R+4*δ)*s) (by positivity)
    (δ*s) (by positivity)
  refine ⟨(C + (dist (g y) o + δ*s))/s,by positivity,fun L => ?_⟩
  obtain ⟨r,f,hr,hL,hp,hf⟩ := hlarge (L/s)
  refine ⟨r*s, f ∘ g, mul_pos hr hs, (div_lt_iff₀ hs).mp hL, ?_,
    (BallApprox.comp hr hs hR hd hf hg).mono le_rfl (by unfold δ; linarith)⟩
  have hu := (abs_le.mp (hf.distortion (g y) o
    (le_add_of_nonneg_right (by positivity)) (by simp; positivity))).2
  rw [Function.comp_apply, mul_comm r s,← mul_assoc,div_mul_cancel₀ _ hs.ne',add_mul]
  refine (dist_triangle p (f o) _).trans (add_le_add hp ?_)
  rw [dist_comm]
  exact (div_le_iff₀ hr).mp (by linarith only [hu])

theorem MovingLimit.blowDown (h : MovingLimit p y) : Nonempty (BlowDown X y) := by
  have step (i : ℕ) : ∃ (r : ℝ) (f : Y → X), 0 < r ∧ (i : ℝ) < r ∧
      BallApprox y f r (i+1) (1 / ((i : ℝ)+1)) := by
    obtain ⟨_,_,ha⟩ := h (i+1) (by positivity) (1 / ((i : ℝ)+1)) (by positivity)
    obtain ⟨r,f,hr,hl,_,hf⟩ := ha i
    exact ⟨r,f,hr,hl,hf⟩
  choose r f hr hi ha using step
  exact ⟨BlowDown.ofApproximations r f hr hi ha⟩

variable [MeasurableSpace X] {μ : Measure X}

theorem MovingLimit.collapsed (h : MovingLimit p y)
    (bg : BishopGromov μ n p) (hf : ∀ r : ℝ, 0 < r → μ (ball p r) ≠ ⊤)
    (hneg : ¬MaximalVolumeGrowth μ n) :
    ∃ D : BlowDown X y, Tendsto (fun i => volumeRatio μ n (D.center i) (D.scale i))
      atTop (𝓝 0) := by
  have step (i : ℕ) : ∃ (r : ℝ) (f : Y → X), 0 < r ∧ (i : ℝ) < r ∧
      BallApprox y f r (i+1) (1 / ((i : ℝ)+1)) ∧ volumeRatio μ n (f y) r < 1/((i : ℝ)+1) := by
    obtain ⟨C,_,ha⟩ := h (i+1) (by positivity) (1 / ((i : ℝ)+1)) (by positivity)
    obtain ⟨B,hB⟩ := eventually_atTop.mp (eventually_volumeRatio_lt_moving bg hf hneg C
      (1 / ((i : ℝ)+1)) (by positivity))
    obtain ⟨r,f,hr,hl,hp,hh⟩ := ha (max i B)
    exact ⟨r,f,hr,(max_lt_iff.mp hl).1,hh,hB r (max_lt_iff.mp hl).2.le _ hp⟩
  choose r f hr hi ha hsmall using step
  refine ⟨BlowDown.ofApproximations r f hr hi ha, ?_⟩
  exact squeeze_zero (fun i => volumeRatio_nonneg μ n (f i y) (hr i))
    (fun i => (hsmall i).le) tendsto_one_div_add_atTop_nhds_zero_nat

end KahlerRigidity.CheegerColding
