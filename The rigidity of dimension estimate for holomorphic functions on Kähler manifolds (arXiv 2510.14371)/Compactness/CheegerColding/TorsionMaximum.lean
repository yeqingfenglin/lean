import CheegerColding.HarmonicHeight

/-!
# Elementary bounds on the Dirichlet torsion function

The barrier from an exterior pole bounds the solution independently
of injectivity radius, volume and boundary geometry.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {Ω : Set X} {w : X → ℝ}

omit [ConnectedSpace X] in
theorem bound_of_positive_lower_support (D : LeviCivitaData g)
    (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω)) {u : X → ℝ} {C : ℝ}
    (hu : Continuous u) (hb : ∀ y ∈ frontier Ω, u y ≤ C)
    (hs : ∀ y ∈ Ω, ∃ F : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ F ∧
      F y = u y ∧ (∀ᶠ x in 𝓝 y, F x ≤ u x) ∧ 0 < D.laplacian F y) :
    ∀ y ∈ closure Ω, u y ≤ C := by
  intro x hx
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn ⟨x,hx⟩ hu.continuousOn
  apply (hmax hx).trans
  apply hb
  rw [frontier,hΩ.interior_eq]
  refine ⟨hy,fun hy' => ?_⟩
  obtain ⟨F,hF,he,hl,hp⟩ := hs y hy'
  have hlocal : IsLocalMax F y := by
    filter_upwards [hΩ.mem_nhds hy',hl] with z hz hz'
    rw [he]
    exact hz'.trans (hmax (subset_closure hz))
  exact hp.not_ge (D.laplacian_nonpos_of_isLocalMax hF hlocal)

omit [ConnectedSpace X] in
theorem torsion_nonneg (D : LeviCivitaData g)
    (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hw : Continuous w) (hs : ContMDiffOn (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ w Ω)
    (hl : ∀ y ∈ Ω, D.laplacian w y = -((m:ℝ)+1))
    (hz : ∀ y ∉ Ω, w y = 0) : ∀ x, 0 ≤ w x := by
  intro x
  by_cases hx : x ∈ Ω
  · suffices -1 * w x ≤ 0 by linarith
    apply bound_of_positive_lower_support D hΩ hc (u := fun y => (-1:ℝ)*w y)
      (continuous_const.mul hw) _ _ x (subset_closure hx)
    · intro y hy
      rw [frontier,hΩ.interior_eq] at hy
      rw [hz y hy.2,mul_zero]
    · intro y hy
      obtain ⟨F,hF,he⟩ := Poincare.Manifold.exists_contMDiff_eq_near hΩ hs hy
      refine ⟨fun z => (-1:ℝ)*F z,contMDiff_const.mul hF,by simp only [he.self_of_nhds],
        he.mono fun z h => by simp only [h,le_refl],?_⟩
      rw [D.laplacian_const_mul,D.laplacian_eq_of_eventuallyEq he,hl y hy]
      linarith only [Nat.cast_nonneg (α := ℝ) m]
  · rw [hz x hx]

def torsionBound (m : ℕ) (R : ℝ) :=
  ((m:ℝ)+2)*R^2 * Real.exp (4*((m:ℝ)+m*R+2))

theorem torsionBound_pos (m : ℕ) {R : ℝ} (hR : 0 < R) : 0 < torsionBound m R := by
  unfold torsionBound
  positivity

theorem torsion_barrier (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    {o p : X} {R : ℝ} (hR : 0 < R) (hp : 3*R ≤ dist p o) :
    ∃ b : X → ℝ, Continuous b ∧
      (∀ y, 0 ≤ b y ∧ b y ≤ torsionBound m R) ∧
      ∀ x ∈ ball o R, ∃ B : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ B ∧
        B x = b x ∧ (∀ᶠ y in 𝓝 x, B y ≤ b y) ∧ (m:ℝ)+2 ≤ D.laplacian B x := by
  apply exists_height_barrier D hm hc hd hk hRic hR hp (by positivity)
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk'
    (Nat.cast_nonneg m)) hR.le
  linarith only [h]

end CheegerColding
