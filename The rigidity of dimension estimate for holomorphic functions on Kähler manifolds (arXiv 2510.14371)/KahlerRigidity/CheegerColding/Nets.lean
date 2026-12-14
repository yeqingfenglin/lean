import KahlerRigidity.CheegerColding.Packing

/-!
# Uniform finite nets in rescaled balls

The cardinality depends only on the ambient dimension and the ratio of
the radius to the prescribed mesh. No pre-existing compactness of closed
balls is required.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open MeasureTheory Metric

variable {X : Type*} [MetricSpace X]

/-- If no net with `N` entries exists, a greedy choice produces `N`
separated points. Unused entries are filled with the latest point. -/
theorem separated_of_no_net {N : ℕ} (p : X) {R δ r : ℝ} (hR : 0 < R)
    (h : ¬∃ z : Fin N → X, (∀ a, dist (z a) p / r ≤ R) ∧
      ∀ x, dist x p / r ≤ R → ∃ a, dist x (z a) / r ≤ δ) :
    ∃ z : Fin N → X, (∀ a, dist (z a) p / r ≤ R) ∧
      ∀ i j, i ≠ j → δ < dist (z i) (z j) / r := by
  push Not at h
  have aux (m : ℕ) : ∃ z : Fin N → X, (∀ a, dist (z a) p / r ≤ R) ∧
      ∀ i j : Fin N, i.val < m → j.val < m → i ≠ j → δ < dist (z i) (z j) / r := by
    induction m with
    | zero => exact ⟨fun _ => p, by simp [hR.le], fun _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      obtain ⟨z, hz, hsep⟩ := ih
      obtain ⟨x, hx, hfar⟩ := h z hz
      refine ⟨fun a => if a.val < m then z a else x, ?_, ?_⟩
      · intro a
        dsimp only
        split
        · exact hz a
        · exact hx
      · intro i j hi hj hij
        dsimp only
        split
        · rename_i hi'
          split
          · rename_i hj'
            exact hsep i j hi' hj' hij
          · rw [dist_comm]
            exact hfar i
        · rename_i hi'
          split
          · exact hfar j
          · exact (hij (Fin.ext (by omega))).elim
  obtain ⟨z, hz, hsep⟩ := aux N
  exact ⟨z, hz, fun i j => hsep i j i.isLt j.isLt⟩

/-- One number of samples works at all dilation scales. -/
theorem uniform_nets [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {n : ℕ} (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (p : X) (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) (hd : δ ≤ R) :
    ∃ N : ℕ, ∀ r : ℝ, 0 < r → ∃ z : Fin N → X, (∀ a, dist (z a) p / r ≤ R) ∧
      ∀ x, dist x p / r ≤ R → ∃ a, dist x (z a) / r ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((6 * R / δ)^(2*n))
  refine ⟨N, fun r hr => ?_⟩
  by_contra h
  obtain ⟨z, hz, hsep⟩ := separated_of_no_net p hR h
  have hsmall : 0 < δ*r/2 := by positivity
  have hle : δ*r/2 ≤ R*r :=
    (half_le_self (mul_pos hδ hr).le).trans (mul_le_mul_of_nonneg_right hd hr.le)
  have hpack := packing_bound bg hf hpos p z hsmall hle
    (fun i => (div_le_iff₀ hr).mp (hz i)) (fun i j hij => by
      rw [add_halves]
      exact ((lt_div_iff₀ hr).mp (hsep i j hij)).le)
  rw [Fintype.card_fin, show 3 * (R*r) / (δ*r/2) = 6 * R / δ by field_simp; ring] at hpack
  exact hN.not_ge hpack

end KahlerRigidity.CheegerColding
