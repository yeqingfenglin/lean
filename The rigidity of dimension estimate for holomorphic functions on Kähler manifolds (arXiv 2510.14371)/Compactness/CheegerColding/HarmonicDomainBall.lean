import PoincareLib.Geometry.Riemannian.Comparison.Laplacian.Branch.Complete
import PoincareLib.Geometry.Riemannian.Coordinates.Continuation.Speed

/-! # Connectedness of intrinsic closed balls by minimizing geodesics -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CheegerColding

open Metric Set PoincareMT
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X}

/-- The minimizing segment from the center to any point of a closed ball
is a connected subset of the ball. -/
theorem intrinsic_closedBall_connected (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (o : X) {r : ℝ} (hr : 0 ≤ r) :
    IsConnected (closedBall o r) := by
  refine ⟨⟨o, mem_closedBall_self hr⟩, isPreconnected_of_forall o ?_⟩
  intro y hy
  obtain ⟨ε, hε, γ, hgeo, h0, h1, hmin⟩ :=
    g.exists_minimizing_geodesic_of_metricComplete hc o y
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1+ε) := by
    intro t ht
    exact ⟨(neg_neg_of_pos hε).trans_le ht.1, ht.2.trans_lt (lt_add_of_pos_right _ hε)⟩
  refine ⟨γ '' Icc (0 : ℝ) 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩, isPreconnected_Icc.image γ
      (hgeo.contMDiffOn.continuousOn.mono hI)⟩
  rintro _ ⟨t, ht, rfl⟩
  have h := hmin 0 ⟨le_rfl, zero_le_one⟩ t ht
  rw [h0, zero_sub, abs_neg, abs_of_nonneg ht.1] at h
  rw [mem_closedBall, dist_comm, hd, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1,
    ← hd, dist_comm o y]
  exact (mul_le_of_le_one_left dist_nonneg ht.2).trans (mem_closedBall.mp hy)

end CheegerColding
