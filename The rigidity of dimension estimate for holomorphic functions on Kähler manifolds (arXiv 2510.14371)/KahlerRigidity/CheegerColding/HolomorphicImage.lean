import KahlerRigidity.CheegerColding.HolomorphicImageCritical
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Covering a target ball by a holomorphic map

Start inside a regular sheet and move a segment to any proposed missed
point. An arbitrarily small translation avoids every critical value on
the closure of the regular locus. Compactness prevents a lift from being
lost at infinity and the boundary condition excludes escape through the
source sphere. Thus the translated segment stays inside the image.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter Module TopologicalSpace
open scoped Topology ENNReal Manifold

namespace KahlerRigidity.CheegerColding

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {f : X → (Fin n → ℂ)}
local notation "E" => Fin n → ℂ

open HolomorphicImage

/-- A holomorphic map in equal dimensions covers an open convex target
if the boundary of a compact source misses it and one regular sheet meets it. -/
theorem holomorphic_image_convex [SecondCountableTopology X]
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) f)
    {K : Set X} (hK : IsCompact K) {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    (hb : ∀ x ∈ K, f x ∈ U → x ∈ interior K)
    (hr : ∃ x ∈ K, f x ∈ U ∧ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x).IsInvertible) :
    U ⊆ f '' interior K := by
  obtain ⟨x, hx, ha, hreg⟩ := hr
  let a := f x
  let P := closure (regular f)
  let V := f '' (K ∩ P)
  have hV : IsClosed V := ((hK.inter_right isClosed_closure).image hf.continuous).isClosed
  have hop (y : X) (hy : y ∈ K) (hyU : f y ∈ U) (hyr : y ∈ regular f) :
      f y ∈ interior V :=
    mem_interior_iff_mem_nhds.mpr (HolomorphicImage.image_mem_nhds hf hyr
      (inter_mem (mem_interior_iff_mem_nhds.mp (hb y hy hyU))
        (mem_of_superset ((regular_open hf).mem_nhds hyr) subset_closure)))
  have ha' : a ∈ interior V := hop x hx ha hreg
  intro b hbu
  suffices h : b ∈ V by
    obtain ⟨y,hy,rfl⟩ := h
    exact ⟨y, hb y hy.1 hbu, rfl⟩
  by_contra hbV
  let v := b - a
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => hbV (h.symm ▸ interior_subset ha'))
  have hdim : 0 < finrank ℝ E := finrank_pos_iff_exists_ne_zero.mpr ⟨v,hv⟩
  have hdense : Dense (sweep f (P \ regular f) v)ᶜ :=
    dense_compl_of_dimH_lt_finrank ((sweep_critical hf v).trans_lt
      (Nat.cast_lt.mpr (by omega)))
  have htrans : ∀ᶠ w in 𝓝 a, w ∈ U ∧ w ∈ interior V ∧ w + v ∈ U ∧ w + v ∉ V := by
    have he : a + v = b := by unfold v; abel
    have ht : Tendsto (fun w => w + v) (𝓝 a) (𝓝 b) := by
      rw [← he]
      exact (continuous_id.add continuous_const).continuousAt
    exact (ho.eventually_mem ha).and ((isOpen_interior.eventually_mem ha').and
      (ht.eventually ((ho.eventually_mem hbu).and (hV.isOpen_compl.eventually_mem hbV))))
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.mp (hdense a) _ htrans
  let γ : ℝ → E := fun t => w + t • v
  let S := γ '' Icc (0 : ℝ) 1
  have hseg : IsPreconnected S :=
    isPreconnected_Icc.image γ (show Continuous γ by unfold γ; fun_prop).continuousOn
  have hγ₀ : γ 0 = w := by simp [γ]
  have hγ₁ : γ 1 = w + v := by simp [γ]
  have hsu : S ⊆ U := by
    rintro _ ⟨t,ht,rfl⟩
    have h := hc hw.1 hw.2.2.1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simpa only [smul_add, sub_smul, one_smul, ← add_assoc, sub_add_cancel] using h
  have hstay : S ⊆ interior V := by
    refine hseg.subset_of_closure_inter_subset isOpen_interior
      ⟨w, ⟨0,left_mem_Icc.mpr zero_le_one,hγ₀⟩,hw.2.1⟩ ?_
    rintro z ⟨hz, hzS⟩
    obtain ⟨y,hy,rfl⟩ := (closure_minimal interior_subset hV) hz
    refine hop y hy.1 (hsu hzS) ?_
    by_contra hn
    obtain ⟨t,_,he⟩ := hzS
    apply hw'
    refine ⟨y, ⟨hy.2, hn⟩, -t, ?_⟩
    rw [← he, neg_smul]
    unfold γ
    abel
  exact hw.2.2.2 (interior_subset (hstay ⟨1,right_mem_Icc.mpr zero_le_one,hγ₁⟩))

/-- If the sphere maps outside a target ball and an interior regular
point maps into it, the open source ball covers the entire target ball. -/
theorem holomorphic_image_ball [ProperSpace X]
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) f)
    {p : X} {a : E} {R r : ℝ}
    (hboundary : ∀ x ∈ sphere p R, f x ∉ ball a r)
    (hreg : ∃ x ∈ ball p R, f x ∈ ball a r ∧ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x).IsInvertible) :
    ball a r ⊆ f '' ball p R := by
  have hin (x : X) (hx : x ∈ closedBall p R) (hfx : f x ∈ ball a r) : x ∈ ball p R :=
    mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hx)
      fun he => hboundary x (mem_sphere.mpr he) hfx)
  obtain ⟨x,hx,hy,hj⟩ := hreg
  have h := holomorphic_image_convex hf (isCompact_closedBall p R) isOpen_ball
    (convex_ball a r) (fun y hy hfy => interior_maximal ball_subset_closedBall
      isOpen_ball (hin y hy hfy)) ⟨x,ball_subset_closedBall hx,hy,hj⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := h hz
  exact ⟨y, hin y (interior_subset hy) hz, rfl⟩

end KahlerRigidity.CheegerColding

