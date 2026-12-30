import Applications.ConeFrameEstimate
import Applications.ConeFrameOrthogonal

/-!
# Increasing the rank by a radial coordinate

Suppose nearby coordinate values nearly equal their values at the
original center. At all intermediate radii around this second point
the normalized potential gives a further almost orthonormal coordinate.
The constants are uniform in the number of existing coordinates.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {q x : X} {R δ ε s a c : ℝ} {u : X → ℝ} {b : Fin k → X → ℝ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "E" => EuclideanSpace ℝ (Fin (m+1))



variable [ConnectedSpace X]

theorem Frame.extend_radial (h : Frame D q R δ b) (hu : Sharp K q R δ u)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hr : ∀ x v, 0 ≤ D.ricci x v v)
    (hR : 0 < R) (hc' : 0 < c) (hca : c ≤ a) (ha : a ≤ 1/100)
    (hε : 400*((m:ℝ)+2)*a ≤ ε)
    (hp : 0 < δ) (hδ : δ ≤ a^2) (hL : δ * frameCost m c ≤ a)
    {t : ℝ} (ht : 0 < t) (hdt : 16*δ ≤ t^2)
    (hta : (2:ℝ)^(m+1) * t * (frameCost m c)^2 ≤ a)
    (hx' : R/10 ≤ dist q x) (hx : dist q x ≤ R/4)
    (hi : ∀ i, |b i x - b i q| ≤ δ*R) (hs : c*R ≤ s) (hs' : s ≤ a*R) :
    Frame D x s ε (Fin.snoc b (fun y => (dist q x)⁻¹ * u y)) := by
  have h₁ := hc'.trans_le hca
  have h₂ : 0 < s := (mul_pos hc' hR).trans_le hs
  have h₃ : s ≤ R := hs'.trans (mul_le_of_le_one_left hR.le (by linarith))
  have h₄ : 200*a ≤ ε := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h₁.le]
  have h₅ : 0 < dist q x := by linarith
  have h₆ : a ≤ 1/12 := by linarith
  have hsub : ball x s ⊆ ball q R := ball_subset_ball' (by
    rw [dist_comm]
    nlinarith)
  have hv := frame_volume D hc hd hr hR hc' hx hs h₃
  have hh := h.restrict hp.le h₂ h₃ hsub hv (frameCost_pos m hc').le
    (hL.trans (show a ≤ ε by linarith))
  apply hh.snoc (f := fun y => (dist q x)⁻¹ * u y) (contMDiff_const.mul hu.smooth) _
    (radial_hessian_mean K hu hc hd hR hx' h₂ hs' h₁ h₆ hp.le hε hv hL hsub)
    (radial_square_mean K hu hc hd hR hx' hx h₂ hs' h₁ h₆ hp.le h₄ hv hL hsub)
  · intro i
    have hrad := h.radial_mean K hu hc hd hr hR hc' hca h₆ hδ ht hdt hta hx hs hs' i (hi i)
    have hmul := hrad.mul (inv_nonneg.mpr h₅.le)
    have hw : (dist q x)⁻¹ * (12*a*R) ≤ ε := by
      rw [inv_mul_le_iff₀ h₅]
      linarith only [mul_le_mul_of_nonneg_right hx' h₁.le,
        mul_le_mul_of_nonneg_left h₄ h₅.le,mul_pos h₁ hR]
    simpa only [gradient_scalar_mul,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr h₅),
      radialAction] using hmul.weaken hw
  · intro y hy
    let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
    rw [gradient_scalar_mul]
    change ‖(dist q x)⁻¹ • D.gradient u y‖ ≤ 2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h₅),inv_mul_le_iff₀ h₅]
    apply (hu.grad_le K hR h₁ hδ (hsub hy)).trans
    have he := dist_triangle q x y
    rw [dist_comm x y] at he
    nlinarith [mem_ball.mp hy]

/-- Uniform rank increase, with the two choices of scale separated. -/
theorem frame_step (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/12 ∧ ∀ c : ℝ, 0 < c → c ≤ a →
      ∃ δ : ℝ, 0 < δ ∧
      ∀ {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [ConnectedSpace Y]
        [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) Y] [IsManifold (𝓡 (m+1)) ∞ Y]
        {g : RiemannianMetric (m+1) Y} {D : LeviCivitaData g} {K : ParallelComplexStructure D}
        {q x : Y} {R s : ℝ} {u : Y → ℝ} {k : ℕ} {b : Fin k → Y → ℝ},
        MetricComplete g → (∀ y z, dist y z = (g.edist y z).toReal) →
        (∀ y v, 0 ≤ D.ricci y v v) → 0 < R → Sharp K q R δ u → Frame D q R δ b →
        R/10 ≤ dist q x → dist q x ≤ R/4 → (∀ i, |b i x - b i q| ≤ δ*R) →
        c*R ≤ s → s ≤ a*R →
        Frame D x s ε (Fin.snoc b (fun y => (dist q x)⁻¹ * u y)) := by
  let a := min (1/100 : ℝ) (ε/(400*((m:ℝ)+2)))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/100 := min_le_left _ _
  have hε' : 400*((m:ℝ)+2)*a ≤ ε := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  refine ⟨a,ha,by linarith,fun c hc hca => ?_⟩
  have hL := frameCost_pos m hc
  let t := a / (2^(m+1) * (frameCost m c)^2)
  have ht : 0 < t := by unfold t; positivity
  have hta : (2:ℝ)^(m+1) * t * (frameCost m c)^2 ≤ a := by
    unfold t
    exact le_of_eq (by field_simp)
  let δ := min (a^2) (min (a / frameCost m c) (t^2/16))
  have hp : 0 < δ := by unfold δ; positivity
  have hδ : δ ≤ a^2 := min_le_left _ _
  have hδL : δ * frameCost m c ≤ a := (le_div_iff₀ hL).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδt : 16*δ ≤ t^2 := by
    have h : δ ≤ t^2/16 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨δ,hp,?_⟩
  intro Y _ _ _ _ _ _ g D K q x R s u k b hg hd hr hR hu h hx' hx hi hs hs'
  exact h.extend_radial K hu hg hd hr hR hc hca ha' hε' hp hδ hδL ht hδt hta hx' hx hi hs hs'

end CheegerColding.ConePotential
