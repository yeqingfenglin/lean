import CheegerColding.ProductApprox
import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Gromov–Hausdorff bounds for the metric product approximation

A correspondence of distortion δ can be used directly to glue the two
spaces. Both projections of the correspondence are onto, so their images
in the common metric space are within δ/2 up to any positive slack.
-/

noncomputable section
set_option autoImplicit false

namespace CheegerColding

open Set Metric GromovHausdorff

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The correspondence upper bound, with no loss from choosing a
single-valued approximation. -/
theorem ghDist_le_of_correspondence [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] {C : X → Y → Prop} {δ : ℝ}
    (hl : ∀ x, ∃ y, C x y) (hr : ∀ y, ∃ x, C x y)
    (hd : ∀ {x x' y y'}, C x y → C x' y' → |dist x x' - dist y y'| ≤ δ) :
    ghDist X Y ≤ δ/2 := by
  let Z := {z : X × Y // C z.1 z.2}
  let l : Z → X := fun z => z.val.1
  let r : Z → Y := fun z => z.val.2
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨y₀,h₀⟩ := hl x₀
  let : Nonempty Z := ⟨⟨(x₀,y₀),h₀⟩⟩
  have hδ := (abs_nonneg _).trans (hd h₀ h₀)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hbound (z w : Z) : |dist (l z) (l w) - dist (r z) (r w)| ≤ 2*(δ/2+ε) :=
    (hd z.property w.property).trans (by linarith)
  let : MetricSpace (X ⊕ Y) := glueMetricApprox l r (δ/2+ε) (by positivity) hbound
  let L := @Sum.inl X Y
  let U := @Sum.inr X Y
  have hL : Isometry L := Isometry.of_dist_eq fun _ _ => rfl
  have hU : Isometry U := Isometry.of_dist_eq fun _ _ => rfl
  refine (ghDist_le_hausdorffDist hL hU).trans (hausdorffDist_le_of_mem_dist
    (by positivity) ?_ ?_)
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := hl x
    exact ⟨U y,mem_range_self _,(glueDist_glued_points l r (δ/2+ε) ⟨(x,y),hy⟩).le⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨x,hx⟩ := hr y
    refine ⟨L x,mem_range_self _,?_⟩
    rw [dist_comm]
    exact (glueDist_glued_points l r (δ/2+ε) ⟨(x,y),hx⟩).le

/-- Closed-ball version of the correspondence estimate. -/
theorem BallCorrespondence.ghDist_le {p : X} {q : Y} {R δ : ℝ}
    [CompactSpace (closedBall p R)] [CompactSpace (closedBall q R)]
    [Nonempty (closedBall p R)] [Nonempty (closedBall q R)]
    {C : X → Y → Prop} (h : BallCorrespondence p q R δ C) :
    ghDist (closedBall p R) (closedBall q R) ≤ δ/2 := by
  refine ghDist_le_of_correspondence (C := fun x y => C x.val y.val) ?_ ?_
    (fun hx hy => h.distortion hx hy)
  · intro x
    obtain ⟨y,hy,he⟩ := h.left x.val x.property
    exact ⟨⟨y,hy⟩,he⟩
  · intro y
    obtain ⟨x,hx,he⟩ := h.right y.val y.property
    exact ⟨⟨x,hx⟩,he⟩

/-- The Euclidean product of two proper spaces is proper. -/
theorem proper_product [ProperSpace X] [ProperSpace Y] :
    ProperSpace (WithLp 2 (X × Y)) := by
  constructor
  intro p R
  have h := ((isCompact_closedBall p.fst R).prod (isCompact_closedBall p.snd R)).image
    (WithLp.prod_continuous_toLp 2 X Y)
  refine h.of_isClosed_subset isClosed_closedBall fun x hx => ?_
  exact ⟨x.ofLp,⟨(WithLp.dist_fst_le x p).trans hx,(WithLp.dist_snd_le x p).trans hx⟩,rfl⟩

/-- The actual Gromov–Hausdorff distance of the closed metric balls is at
most half the distortion bound in the pointed comparison. -/
theorem product_ghDist_le [ProperSpace X] {b : X → ℝ} {p : X} {R ε : ℝ}
    (hb : LipschitzWith 1 b) (hp : b p = 0) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (ht : HasApproxTranslations b p R ε) :
    letI : CompactSpace (ZeroSlab b p R ε) := compact_zeroSlab hb p R ε
    letI : ProperSpace (WithLp 2 (ℝ × ZeroSlab b p R ε)) := proper_product
    letI : Nonempty (closedBall p R) := (nonempty_closedBall.mpr hR).to_subtype
    letI : Nonempty (closedBall (slabOrigin hp hR hε) R) :=
      (nonempty_closedBall.mpr hR).to_subtype
    ghDist (closedBall p R) (closedBall (slabOrigin hp hR hε) R) ≤ productError R ε / 2 := by
  let : CompactSpace (ZeroSlab b p R ε) := compact_zeroSlab hb p R ε
  let : ProperSpace (WithLp 2 (ℝ × ZeroSlab b p R ε)) := proper_product
  let : Nonempty (closedBall p R) := (nonempty_closedBall.mpr hR).to_subtype
  let : Nonempty (closedBall (slabOrigin hp hR hε) R) :=
    (nonempty_closedBall.mpr hR).to_subtype
  obtain ⟨_,h,_⟩ := product_approximation hb hp hR hε ht
  exact h.ghDist_le

end CheegerColding
