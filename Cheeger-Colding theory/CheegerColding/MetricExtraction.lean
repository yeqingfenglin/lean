import CheegerColding.MetricExtractionApprox

/-!
# Pointed Gromov precompactness

Uniform bounds on the cardinalities of finite nets, at each fixed
radius and mesh, suffice to extract a pointed limit on a proper space.
The sources may vary, live in an arbitrary universe, and need not be
proper. The limit lives in the smallest universe.
-/

noncomputable section
set_option autoImplicit false

namespace CheegerColding

open Filter Metric MetricExtraction
open scoped Topology

universe u

/-- Gromov precompactness for a sequence of pointed metric spaces with
uniform covering bounds on bounded balls. -/
theorem exists_pointed_limit_of_nets {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    {p : ∀ i, X i}
    (h : ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ N : ℕ, ∀ i, ∃ S : Finset (X i),
      S.card ≤ N ∧ (∀ z ∈ S, dist z (p i) ≤ R) ∧
        ∀ x ∈ closedBall (p i) R, ∃ z ∈ S, dist x z ≤ ε) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (o : Y), StrictMono φ ∧
      ProperSpace Y ∧ Nonempty (PointedLimit o (fun i => X (φ i)) (fun i => p (φ i))) := by
  let R (j : ℕ) := (j : ℝ) + 1
  have hR (j : ℕ) : 0 < R j := by unfold R; positivity
  have hup : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun j => 1 / R j) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose N hN using fun j => h (R j) (1/R j) (hR j) (one_div_pos.mpr (hR j))
  have hex (j i : ℕ) : ∃ b : Fin (N j) → X i,
      (∀ a, dist (b a) (p i) ≤ R j) ∧
      ∀ x, dist x (p i) ≤ R j → ∃ a, dist x (b a) ≤ 1/R j := by
    obtain ⟨S, hS, hb, hc⟩ := hN j i
    exact label_net (hR j) hS hb hc
  choose b hb he using hex
  let I := Option (Σ j : ℕ, Fin (N j))
  let v (i : ℕ) (a : I) := a.elim (p i) (fun x => b x.1 i x.2)
  have hv (a : I) : ∃ C : ℝ, ∀ i, dist (v i a) (p i) ≤ C := by
    rcases a with _ | ⟨j, a⟩
    · exact ⟨0, fun i => by simp [v]⟩
    · exact ⟨R j, fun i => hb j i a⟩
  obtain ⟨Y, m, complete, w, hw, φ, hφ, hlim⟩ := matrix_model p v hv
  have hcover (B δ : ℝ) (hd : 0 < δ) : ∃ (K : ℕ) (e : Fin K → I),
      ∀ i (x : X (φ i)), dist x (v (φ i) none) ≤ B →
        ∃ a, dist x (v (φ i) (e a)) ≤ δ := by
    obtain ⟨j, hj, hj'⟩ := ((hup.eventually (eventually_ge_atTop B)).and
      (hzero.eventually (gt_mem_nhds hd))).exists
    refine ⟨N j, fun a => some ⟨j, a⟩, fun i x hx => ?_⟩
    obtain ⟨a, ha⟩ := he j (φ i) x (hx.trans hj)
    exact ⟨a, ha.trans hj'.le⟩
  refine ⟨φ, Y, m, w none, hφ, ?_, ?_⟩
  · exact MetricExtraction.proper (X := fun i => X (φ i)) (u := fun i => v (φ i))
      (o := none) hw hlim hcover
  · exact pointed_limit (eventually_approx (X := fun i => X (φ i)) (fun i => v (φ i))
      w none hw hlim hcover)

end CheegerColding
