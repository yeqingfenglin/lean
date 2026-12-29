import Applications.KahlerFamilies

/-!
# The limiting subspace and squares in Section 4

Pass from the common family to its whole complex span. Every member and
its square are represented by the same sequence of charts and by the same
source functions before and after squaring.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

open MvPolynomial

namespace KahlerRigidity.CheegerColding.HolomorphicLimitFamily

variable {j n d : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [ChartedSpace (Fin n → ℂ) X] {p : X} {B : BlowDown X (0 : Flat j)}
    (F : HolomorphicLimitFamily B n p d)

local notation "Poly" => MvPolynomial (Fin j) ℂ

/-- The real-coordinate polynomial space obtained from the full growth space. -/
def space : Submodule ℂ Poly := Submodule.span ℂ (Set.range F.polynomial)

theorem finrank_space : Module.finrank ℂ F.space = Module.finrank ℂ (O n p d) := by
  simpa only [space,Fintype.card_fin] using finrank_span_eq_card F.independent

theorem degree_le {P : Poly} (hP : P ∈ F.space) : P.totalDegree ≤ d := by
  have h : F.space ≤ restrictTotalDegree _ ℂ d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact (mem_restrictTotalDegree ..).mpr (F.degree a)
  exact (mem_restrictTotalDegree ..).mp (h hP)

private theorem extend_mean (T : Poly →ₗ[ℂ] Poly)
    (h : ∀ a, BallMeanValue (fun z => realEval z (T (F.polynomial a))))
    {P : Poly} (hP : P ∈ F.space) : BallMeanValue (fun z => realEval z (T P)) := by
  change P ∈ Submodule.span ℂ (Set.range F.polynomial) at hP
  induction hP using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨a,rfl⟩ := hx
    exact h a
  | zero =>
    simp only [map_zero]
    exact ⟨continuous_const,by simp⟩
  | add P Q _ _ hp hq =>
    simpa only [map_add,Pi.sub_def,neg_one_mul,sub_neg_eq_add] using hp.sub (hq.const_mul (-1))
  | smul c P _ hp =>
    simpa only [map_smul,smul_eq_mul] using hp.const_mul c

theorem mean_of_mem {P : Poly} (hP : P ∈ F.space) :
    BallMeanValue (fun z => realEval z P) :=
  F.extend_mean LinearMap.id F.mean hP

theorem mean_of_mul {P Q : Poly} (hP : P ∈ F.space) (hQ : Q ∈ F.space) :
    BallMeanValue (fun z => realEval z (P * Q)) := by
  refine F.extend_mean (LinearMap.mul ℂ Poly P) (fun a => ?_) hQ
  change BallMeanValue (fun z => realEval z (P * F.polynomial a))
  rw [mul_comm]
  exact F.extend_mean (LinearMap.mul ℂ Poly (F.polynomial a)) (F.product_mean a) hP

/-- Linear combinations need no further extraction. -/
theorem approximated {P : Poly} (hP : P ∈ F.space) :
    ∃ f : ℕ → X → ℂ, (∀ i, f i ∈ O n p d) ∧
      TendstoLocallyUniformly (fun i z => f i (B.sample (F.index i) z))
        (fun z => realEval z P) atTop := by
  change P ∈ Submodule.span ℂ (Set.range F.polynomial) at hP
  induction hP using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨_,F.original a,F.converges a⟩
  | zero =>
    refine ⟨0,fun _ => (O n p d).zero_mem,?_⟩
    simp only [Pi.zero_apply,map_zero]
    exact (tendsto_const_nhds.tendstoUniformly_const).tendstoLocallyUniformly
  | add P Q _ _ h₁ h₂ =>
    obtain ⟨f,hf,ha⟩ := h₁
    obtain ⟨g,hg,hb⟩ := h₂
    refine ⟨f+g,fun i => (O n p d).add_mem (hf i) (hg i),?_⟩
    simpa only [map_add,Pi.add_def] using ha.add hb
  | smul c P _ h₁ =>
    obtain ⟨f,hf,ha⟩ := h₁
    refine ⟨c • f,fun i => (O n p d).smul_mem c (hf i),?_⟩
    have h : TendstoLocallyUniformly (fun _ : ℕ => fun _ : Flat j => c) (fun _ => c) atTop :=
      tendsto_const_nhds.tendstoUniformly_const.tendstoLocallyUniformly
    simpa only [map_smul,Pi.smul_def,smul_eq_mul,Pi.mul_def] using
      h.mul₀ ha continuous_const (continuous_realEval P)

/-- The square is of order 2d. It has the mean value property on the
same Euclidean space as the original polynomial. -/
theorem square_limit {P : Poly} (hP : P ∈ F.space) :
    BallMeanValue (fun z => realEval z P) ∧ BallMeanValue (fun z => realEval z (P^2)) ∧
    ∃ f : ℕ → X → ℂ, (∀ i, f i ∈ O n p d) ∧ (∀ i, (f i)^2 ∈ O n p (2*d)) ∧
      TendstoLocallyUniformly (fun i z => f i (B.sample (F.index i) z))
        (fun z => realEval z P) atTop ∧
      TendstoLocallyUniformly (fun i z => (f i (B.sample (F.index i) z))^2)
        (fun z => realEval z (P^2)) atTop := by
  obtain ⟨f,hf,ha⟩ := F.approximated hP
  refine ⟨F.mean_of_mem hP,by rw [pow_two]; exact F.mean_of_mul hP hP,
    f,hf,fun i => by rw [pow_two]; exact growth_mul (hf i) (hf i),ha,?_⟩
  simpa only [pow_two,map_mul,Pi.mul_def] using
    ha.mul₀ ha (continuous_realEval P) (continuous_realEval P)

end KahlerRigidity.CheegerColding.HolomorphicLimitFamily
