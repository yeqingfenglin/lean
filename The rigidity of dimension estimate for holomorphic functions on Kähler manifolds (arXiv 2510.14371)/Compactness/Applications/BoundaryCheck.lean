import KahlerRigidity
import Applications.AttainedDimensions
import Applications.SharpThresholds

/-!
Boundary tests for the formulation of the paper. All examples are
proved inside Lean using the same geometric definitions as the main theorems.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

open PoincareMT MeasureTheory KahlerRigidity KahlerRigidity.PaperMixed
open scoped Manifold ContDiff Bundle ENNReal
namespace KahlerRigidity.PaperSupplement

/-- A complete simply connected Kähler curve that does not split off a line.
We use the actual nonflat example of Proposition 5.1 at order one. -/
theorem nonsplitting_curve :
    ∃ Y : KahlerFactor.{0} 1, ¬ Nonempty (Y.Split 0) := by
  obtain ⟨X,mX,hX,hNC,ar,hr,ac,hi,g,D,K,ha,hc,hd,hb,_,⟨e,he,he'⟩,H⟩ :=
    ExampleMetric.ProductGeometry.sharpness (m:=1) (d:=1) le_rfl le_rfl
  let u : X ≃ₜ (Fin 1 → ℂ) := Homeomorph.mk e he.continuous he'.continuous
  let _ : ContractibleSpace X := u.contractibleSpace
  let p := Classical.choice (inferInstance : Nonempty X)
  let Y : KahlerFactor.{0} 1 := {
    X := X, p := p, g := g, D := D, K := K, compatible := ha,
    complete := hc, intrinsic := hd, nonnegative := hb }
  refine ⟨Y,?_⟩
  rintro ⟨T⟩
  exact (H p).2 (((KahlerFactor.Decomposition.initial Y).advance T).flat)

/-- A nonzero constant has both order and degree zero, even on this
curve. Hence interpreting "non-trivial" as only "nonzero" in Theorem 2.5
would make the statement false. -/
theorem constant_counterexample :
    ∃ (Y : KahlerFactor.{0} 1) (f : holomorphicAlgebra 1 (X:=Y.X)),
      (∀ x, f.val x = 1) ∧ f ≠ 0 ∧ (exponents Y.p f.val).Nonempty ∧
      (covariantOrder Y.D Y.p f.val : ℝ) = sInf (exponents Y.p f.val) ∧
      sInf (exponents Y.p f.val) = 0 ∧ ¬ Nonempty (Y.Split 0) := by
  obtain ⟨Y,hY⟩ := nonsplitting_curve
  let f : holomorphicAlgebra 1 (X:=Y.X) := 1
  have h1 (x : Y.X) : f.val x = 1 := rfl
  have hn : f ≠ 0 := by
    intro he
    exact one_ne_zero (α:=ℂ) (congrArg (fun F : holomorphicAlgebra 1 (X:=Y.X) =>
      F.val Y.p) he)
  have h0 : (0 : ℝ) ∈ exponents Y.p f.val := by
    refine ⟨le_rfl,1,zero_le_one,fun x => ?_⟩
    simp [h1]
  have hleast : IsLeast (exponents Y.p f.val) 0 := ⟨h0,fun _ ht => ht.1⟩
  have hmax := (Y.K.theorem_2_4_covariant Y.compatible rfl Y.complete Y.intrinsic
    Y.nonnegative Y.p 1).1 f hn ⟨0,h0⟩
  refine ⟨Y,f,h1,hn,⟨0,h0⟩,le_antisymm hmax.2 ?_,hleast.csInf_eq,hY⟩
  rw [hleast.csInf_eq]
  exact Nat.cast_nonneg _

/-- The paper allows q = 0 before Lemma 2.9. At p = 1 and d = 2
the mixed space has dimension three, but the displayed subtraction
would give two. -/
theorem no_real_variables :
    Module.finrank ℂ (mixedSpace 1 0 2) = 3 ∧
    Module.finrank ℂ (mixedSpace 1 0 2) ≠
      (1+0+2).choose (1+0) - (1+0+2-2).choose (1+0) := by
  rw [full_space (.inl rfl)]
  decide

/-- The estimate of Remark 2.11(i) cannot hold at d = 0 in two
real dimensions, for any constant C. -/
theorem positive_order_needed (C : ℝ) :
    ¬ (Module.finrank ℂ (harmonicSpace 2 0) : ℝ) ≤ C * (0 : ℝ)^(2-1:ℕ) := by
  have h : Module.finrank ℂ (harmonicSpace 2 0) = 1 := by
    rw [remark_2_10 (by decide)]
    decide
  rw [h]
  norm_num

/-- For q = 0 and p = 1 one cannot bound the dimension uniformly by
C times d to the power zero, even when d is positive. -/
theorem real_variable_needed (C : ℝ) :
    ∃ d : ℕ, 0 < d ∧ C * (d : ℝ)^(1+0-1:ℕ) <
      (Module.finrank ℂ (mixedSpace 1 0 d) : ℝ) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (max C 0)
  refine ⟨d,Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hd),?_⟩
  rw [full_space (.inl rfl),show 1+0+d=d+1 by omega,Nat.choose_succ_self_right]
  have h := lt_of_le_of_lt (le_max_left _ _) hd
  norm_num
  linarith

/-- At n=d=2 the two maximal dimensions are 6 and 4, and the largest
collapsed example has dimension 3. This checks the threshold in the
introduction on both sides of the strict inequality. -/
theorem sharp_test :
    IsGreatest (attainedDimensions 2 2) 6 ∧
    IsGreatest (attainedDimensions 2 2 \ {6}) 4 ∧
    ¬ ForcesFlat 2 2 4 ∧ ForcesFlat 2 2 5 ∧
    ¬ ForcesMaximalVolume 2 2 3 ∧ ForcesMaximalVolume 2 2 4 ∧
    ¬ ForcesBiholomorphism 2 2 3 ∧ ForcesBiholomorphism 2 2 4 := by
  have h : 1 ≤ 2 := by decide
  obtain ⟨h₁,h₂⟩ := largest_and_second_largest h h
  refine ⟨h₁,h₂,?_⟩
  simp only [forcesFlat_iff h h,forcesMaximalVolume_iff h,forcesBiholomorphism_iff h]
  decide

/-- The maximum and the threshold in Remark 4.2 differ by one. -/
theorem liu_maximum_test :
    IsGreatest (candidateDimensions 2 2) 5 ∧ liuThreshold 2 2 = 6 := by
  refine ⟨candidate_maximum (by decide) 2,?_⟩
  rw [liuThreshold_eq (by decide)]
  decide

end KahlerRigidity.PaperSupplement
