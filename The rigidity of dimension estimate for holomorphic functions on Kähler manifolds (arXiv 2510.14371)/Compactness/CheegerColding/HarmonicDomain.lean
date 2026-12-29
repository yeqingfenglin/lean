/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Manifold/SmoothDomain/{Compact,FromEmbedding,Exhaustion}.lean.
The cutoff is restricted to a prescribed open set and a point outside
that set ensures nonempty boundary, including on compact manifolds.
-/
import CheegerColding.HarmonicDomainBall
import PoincareLib.Geometry.Manifold.SmoothDomain.Exhaustion

/-! # Smooth domains between concentric intrinsic balls -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CheegerColding

open Metric Set PoincareMT Poincare.Manifold
open scoped Manifold ContDiff

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]

private theorem domain_of_component {K : Set X}
    [ChartedSpace (EuclideanHalfSpace (m+1)) K] [IsManifold (𝓡∂ (m+1)) ∞ K]
    (hK : IsCompact K) (hconn : IsConnected K) (hproper : K ≠ univ)
    (hemb : _root_.Manifold.IsSmoothEmbedding (𝓡∂ (m+1)) (𝓡 (m+1)) ∞
      (Subtype.val : K → X)) :
    Nonempty (SmoothDomain (m+1) (interior K)) := by
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hconn
  have himage := image_interior_of_isSmoothEmbedding hemb
  have hcl : closure (interior K) = K := by
    rw [← himage, hK.isClosed.isClosedEmbedding_subtypeVal.closure_image_eq,
      (dense_manifoldInterior (I := 𝓡∂ (m+1)) (M := K)).closure_eq, image_univ,
      Subtype.range_val]
  have hi : IsConnected (interior K) := by
    rw [← himage]
    exact (isPathConnected_manifoldInterior (I := 𝓡∂ (m+1)) (M := K)).isConnected.image
      _ continuous_subtype_val.continuousOn
  have hb : ((𝓡∂ (m+1)).boundary K).Nonempty := by
    by_contra h
    have hinner : (𝓡∂ (m+1)).interior K = univ := by
      rw [← compl_empty_iff, ModelWithCorners.compl_interior]
      exact not_nonempty_iff_eq_empty.mp h
    have hiK : interior K = K := by
      simpa only [hinner, image_univ, Subtype.range_val] using himage.symm
    have hopen : IsOpen K := hiK ▸ isOpen_interior
    exact hproper ((show IsClopen K from ⟨hK.isClosed, hopen⟩).eq_univ hconn.nonempty)
  have ho : IsOpen (interior K) := isOpen_interior
  generalize hΩ : interior K = Ω at *
  cases hcl
  exact ⟨⟨ho, hi, hK, inferInstance, inferInstance, hemb, himage, hb⟩⟩

variable [ProperSpace X]

/-- A connected compact set has a smooth neighborhood with closure in
any prescribed proper open neighborhood. -/
theorem exists_smooth_domain_between {C U : Set X} (hC : IsCompact C)
    (hconn : IsConnected C) (hU : IsOpen U) (hCU : C ⊆ U) (hproper : U ≠ univ) :
    ∃ Ω : Set X, Nonempty (SmoothDomain (m+1) Ω) ∧ C ⊆ Ω ∧ closure Ω ⊆ U := by
  obtain ⟨f, hf, _, _, _, _, hlevels⟩ :=
    exists_compact_smooth_cutoff (I := 𝓡 (m+1)) hC hU hCU
  obtain ⟨c, hc, hreg⟩ := exists_regular_value_in_interval_of_smooth hf
    (I := Ioo (0 : ℝ) 1) isOpen_Ioo ⟨1/2, by norm_num, by norm_num⟩
  obtain ⟨hK, hCK, hKU, _⟩ := hlevels c hc
  obtain ⟨K, CS, _, _, heq, _, hman, hemb⟩ :=
    exists_regular_superlevel_smooth_embedding (n := m) (by simp) hf c hreg
  rw [← heq] at hK hCK hKU
  let := CS
  let := hman
  obtain ⟨V, VS, hVK, hV, hcV, hCV, hmV, heV⟩ :=
    exists_connected_smooth_component hK hemb hconn hCK
  let := VS
  let := hmV
  have hVU := hVK.trans hKU
  have hne : V ≠ univ := fun h => hproper (eq_univ_of_univ_subset (h ▸ hVU))
  exact ⟨interior V, domain_of_component hV hcV hne heV, hCV,
    (closure_minimal interior_subset hV.isClosed).trans hVU⟩

/-- A smooth domain containing the closed half-ball and compactly
contained in the full ball. A distant pole witnesses proper containment. -/
theorem exists_harmonic_domain {g : RiemannianMetric (m+1) X} (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {o p : X} {R : ℝ}
    (hR : 0 < R) (hp : R < dist p o) :
    ∃ Ω : Set X, Nonempty (SmoothDomain (m+1) Ω) ∧
      closedBall o (R/2) ⊆ Ω ∧ closure Ω ⊆ ball o R := by
  refine exists_smooth_domain_between (isCompact_closedBall _ _)
    (intrinsic_closedBall_connected hc hd o (half_pos hR).le) isOpen_ball
    (closedBall_subset_ball (half_lt_self hR)) ?_
  intro h
  have hmem : p ∈ ball o R := h.symm ▸ mem_univ p
  exact (not_lt.mpr hp.le) (mem_ball.mp hmem)

end CheegerColding
