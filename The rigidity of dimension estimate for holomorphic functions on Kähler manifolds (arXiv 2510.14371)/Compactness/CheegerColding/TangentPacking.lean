import CheegerColding.Packing
import CheegerColding.Rescaling

/-! # Uniform packing on every rescaling of a Ricci limit -/

noncomputable section
set_option autoImplicit false
open Filter Metric Set
open scoped Topology
namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {o : Y} {m : ℕ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
  {k : ℕ → ℝ} (L : PointedLimit o X p)
include L

/-- Transfer a finite packing using distortion on a single larger
ball. The center may be any point of the limit. -/
theorem PointedLimit.packing_bound (M : ∀ i, RicciModel m (k i) (X i))
    {K : ℝ} (hk : ∀ i, k i ≤ K) (z : Y) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (S : Finset Y) (hs : ∀ x ∈ S, dist x z ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε < dist x y) :
    (S.card : ℝ) ≤ growthConstant (m+1) K (3*(2*R)) (min (2*R) (ε/2/2)) := by
  classical
  have hd := L.distortion (R + dist z o) (by positivity) (min R (ε/2)) (by positivity)
  obtain ⟨i,hi⟩ := hd.exists
  have hmem (x : Y) (hx : x ∈ S) : x ∈ closedBall o (R + dist z o) :=
    mem_closedBall.mpr ((dist_triangle x z o).trans (add_le_add (hs x hx) le_rfl))
  have hs' : ∀ x ∈ S.image (L.sample i), dist x (L.sample i z) ≤ 2*R := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have h := hi y (hmem y hy) z (mem_closedBall.mpr (by linarith))
    linarith only [hs y hy,(abs_le.mp h).2,min_le_left R (ε/2)]
  have hsep' (x : Y) (hx : x ∈ S) (y : Y) (hy : y ∈ S) (hne : x ≠ y) :
      ε/2 < dist (L.sample i x) (L.sample i y) := by
    have h := hi x (hmem x hx) y (hmem y hy)
    linarith only [hsep x hx y hy hne,(abs_le.mp h).1,min_le_right R (ε/2)]
  have hinj : InjOn (L.sample i) (↑S : Set Y) := by
    intro x hx y hy he
    by_contra hne
    exact dist_pos.mp ((half_pos hε).trans (hsep' x hx y hy hne)) he
  have h := (M i).packing_bound (L.sample i z) (by positivity) (half_pos hε)
    (S.image (L.sample i)) hs' (by
      intro x hx y hy hne
      obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hy
      exact hsep' x' hx' y' hy' (fun h => hne (congrArg _ h)))
  rw [Finset.card_image_of_injOn hinj] at h
  refine h.trans ?_
  unfold growthConstant
  have := hk i
  gcongr

/-- All scales in (0,1] have a common bound, with no regularity needed
for the sequence of centers. -/
theorem PointedLimit.moving_rescaling_nets (M : ∀ i, RicciModel m (k i) (X i))
    {K : ℝ} (hk : ∀ i, k i ≤ K) (z : ℕ → Y) (r : ℕ → Set.Ioi (0:ℝ)) (hr : ∀ i, (r i).val ≤ 1)
    (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i, ∃ S : Finset (Rescaling Y (r i)), S.card ≤ N ∧
      (∀ x ∈ S, dist x ⟨z i⟩ ≤ R) ∧ ∀ x ∈ closedBall (⟨z i⟩ : Rescaling Y (r i)) R,
        ∃ y ∈ S, dist x y ≤ ε := by
  classical
  let C := growthConstant (m+1) K (3*(2*R)) (min (2*R) (ε/2/2))
  refine ⟨⌈C⌉₊,fun i => net_of_packing (⟨z i⟩ : Rescaling Y (r i)) hε _ ?_⟩
  intro S hs hsep
  let d := (r i).val
  have hd : 0 < d := (r i).property
  have hinj : Function.Injective (@Rescaling.val Y (r i)) := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact congrArg Rescaling.mk h
  have h := L.packing_bound M hk (z i) (R := R*d) (ε := ε*d) (by positivity) (by positivity)
    (S.image Rescaling.val) (by
      intro x hx
      obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
      exact (div_le_iff₀ hd).mp (hs x' hx')) (by
      intro x hx y hy hne
      obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hy
      exact (lt_div_iff₀ hd).mp (hsep x' hx' y' hy' (fun h => hne (congrArg _ h))))
  rw [Finset.card_image_of_injective _ hinj] at h
  apply (Nat.cast_le (α := ℝ)).mp
  refine h.trans (le_trans ?_ (Nat.le_ceil C))
  have he : min (2*(R*d)) (ε*d/2/2) / (3*(2*(R*d))) =
      min (2*R) (ε/2/2) / (3*(2*R)) := by
    rw [show 2*(R*d) = (2*R)*d by ring,show ε*d/2/2 = (ε/2/2)*d by ring,
      ← min_mul_of_nonneg _ _ hd.le, ← mul_assoc, mul_div_mul_right _ _ hd.ne']
  unfold C growthConstant
  rw [he]
  have hK : 0 ≤ K := (M 0).nonneg.trans (hk 0)
  have hle : R*d ≤ R := mul_le_of_le_one_right hR.le (hr i)
  gcongr

/-- All scales in (0,1] have a common bound, with no regularity needed
at the center. -/
theorem PointedLimit.rescaling_nets (M : ∀ i, RicciModel m (k i) (X i))
    {K : ℝ} (hk : ∀ i, k i ≤ K) (z : Y) (r : ℕ → Set.Ioi (0:ℝ)) (hr : ∀ i, (r i).val ≤ 1)
    (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i, ∃ S : Finset (Rescaling Y (r i)), S.card ≤ N ∧
      (∀ x ∈ S, dist x ⟨z⟩ ≤ R) ∧ ∀ x ∈ closedBall (⟨z⟩ : Rescaling Y (r i)) R,
        ∃ y ∈ S, dist x y ≤ ε := by
  exact L.moving_rescaling_nets M hk (fun _ => z) r hr R ε hR hε

end CheegerColding