import CheegerColding.BusemannLine
import CheegerColding.ProductApprox
import CheegerColding.Excess

/-!
# From two calibrated directions to approximate translations

The geodesic towards each endpoint gives the correct shift in one
direction. The error when exchanging the two heights is the oscillation
of the excess on the larger ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {X : Type*} [MetricSpace X] {a b o : X} {R ε η : ℝ}

theorem HasSegments.move_towards (hs : HasSegments X)
    (ha : 2*R ≤ dist a o) {x : X} (hx : x ∈ closedBall o R)
    {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    ∃ u ∈ closedBall o (2*R), dist x u = t ∧
      (dist o a - dist u a) - (dist o a - dist x a) = dist x u := by
  obtain ⟨σ,h₀,h₁,hσ⟩ := hs.unit_speed x a
  have ht' : t ≤ dist x a := by
    linarith only [htR,ha,dist_triangle a x o,dist_comm a x,mem_closedBall.mp hx]
  have hxt := hσ 0 ⟨le_rfl,dist_nonneg⟩ t ⟨ht,ht'⟩
  have hta := hσ (dist x a) ⟨dist_nonneg,le_rfl⟩ t ⟨ht,ht'⟩
  rw [h₀,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht] at hxt
  rw [h₁,dist_comm a,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht')] at hta
  refine ⟨σ t, mem_closedBall.mpr ?_,hxt,by linarith only [hta,hxt]⟩
  linarith only [hxt,htR,mem_closedBall.mp hx,dist_triangle (σ t) x o,dist_comm (σ t) x]

private theorem reverse_shift_error {d₁ d₂ t A B : ℝ} (h : |A+B| ≤ η) (ht : |t| ≤ R)
    (hη : 2*R*η ≤ ε/2) (hd : |d₁ - (d₂ + 2*(-t)*B + (-t)^2)| ≤ ε/2) :
    |d₁ - (d₂ + 2*t*A + t^2)| ≤ ε := by
  have hR := (abs_nonneg _).trans ht
  have h₁ : |t*(A+B)| ≤ R*η := by
    rw [abs_mul]; exact mul_le_mul ht h (abs_nonneg _) hR
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hd,abs_le.mp h₁,hη]

/-- The metric part of almost splitting uses only the two calibrated
triangle estimates and a uniform excess bound. -/
theorem translations_of_calibrated_triangles (hs : HasSegments X) (hR : 0 < R) (hε : 0 < ε)
    (hη : η ≤ ε) (hη' : 2*R*η ≤ ε/2)
    (ha : 2*R ≤ dist a o) (hb : 2*R ≤ dist b o)
    (he : ∀ x ∈ closedBall o (2*R), excess a b x < η)
    (h : ∀ p ∈ ({a,b} : Set X),
        let B := fun z => dist o p - dist z p
        ∀ x ∈ closedBall o (2*R), ∀ z ∈ closedBall o (2*R), B z - B x = dist x z →
        ∀ y ∈ closedBall o (2*R),
          |dist y z ^ 2 - (dist y x ^ 2 + 2*dist x z*(B x-B y) + dist x z ^ 2)| ≤ ε/2) :
    HasApproxTranslations (fun z => dist o a - dist z a) o R ε := by
  intro x hx t ht
  have hx' := closedBall_subset_closedBall (show R ≤ 2*R by linarith) hx
  by_cases ht' : 0 ≤ t
  · obtain ⟨u,hu,htu,hcal⟩ := hs.move_towards ha hx ht' ((le_abs_self _).trans ht)
    refine ⟨u,?_,?_⟩
    · rw [show (dist o a-dist u a) - (dist o a-dist x a+t) = 0 by linarith only [hcal,htu],
        abs_zero]
      exact hε.le
    · intro y hy
      have hh := h a (by simp) x hx' u hu hcal y hy
      rw [dist_comm y u,dist_comm y x,htu] at hh
      exact hh.trans (by linarith)
  · obtain ⟨u,hu,htu,hcal⟩ := hs.move_towards hb hx (neg_nonneg.mpr (le_of_not_ge ht'))
      ((neg_le_abs _).trans ht)
    have hopp (y : X) (hy : y ∈ closedBall o (2*R)) :
        |((dist o a-dist x a)-(dist o a-dist y a)) +
          ((dist o b-dist x b)-(dist o b-dist y b))| ≤ η := by
      have h₀ : |excess a b y - excess a b x| ≤ η := by
        rw [abs_le]
        constructor <;> linarith only [he y hy, he x hx',excess_nonneg a b x,excess_nonneg a b y]
      unfold excess at h₀
      rw [dist_comm a y,dist_comm b y,dist_comm a x,dist_comm b x] at h₀
      convert h₀ using 2
      ring
    refine ⟨u,?_,?_⟩
    · rw [abs_le]
      constructor <;> linarith only [abs_le.mp (hopp u hu),htu,hcal,hη]
    · intro y hy
      have hh := h b (by simp) x hx' u hu hcal y hy
      rw [dist_comm y u,dist_comm y x,htu] at hh
      exact reverse_shift_error (hopp y hy) ht hη' hh

end CheegerColding
