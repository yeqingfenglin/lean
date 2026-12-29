import CheegerColding.VolumeCone
import CheegerColding.RadialSurjection
import CheegerColding.ThroughRay
import CheegerColding.TangentSplitting

/-!
# Rays through every nonvertex point and splitting on further blow-ups

All assertions start with the lower Ricci bound and a lower volume
bound at a single marked point. The first tangent is arbitrary.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

universe u
variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o z : Y}
    {T : Type*} [MetricSpace T] [ProperSpace T] {v : T}
    (L : PointedLimit o X p) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    {a : ℝ} (ha : 0 < a) (hnc : ∀ᶠ i in atTop, a ≤ (M i).volume.real (ball (p i) 1))

include L M hk ha hnc

theorem TangentAt.noncollapsed_volume [MeasurableSpace T] [BorelSpace T] (A : TangentAt z v) :
    ∃ (ν : Measure T) (c : ℝ), 0 < c ∧ c ≤ euclideanUnitBallVolume (m+1) ∧
      ν.Regular ∧ ν.IsOpenPosMeasure ∧ CompactRadialComparison (m+1) 0 ν ∧
      RelativeVolumeComparison ν (fun r => r^(m+1)) ∧
      (∀ y : T, ∀ r : ℝ, 0 < r → ν.real (ball y r) ≤ euclideanUnitBallVolume (m+1) * r^(m+1)) ∧
      ∀ R : ℝ, 0 < R → ν.real (ball v R) = c * R^(m+1) := by
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  obtain ⟨φ,μ,hφ,⟨H⟩,hreg,hcomp,h₁,_,hu⟩ := L.raw_volume M hk
  let _ := hreg
  let _ := (h₁ _ ha hnc).2
  obtain ⟨θ,hθ,_,ht,_⟩ := hcomp.density (by omega) z (fun r hr => (hu z r hr).1)
  obtain ⟨ν,hν,hp,hr,hb,hupper,hball⟩ :=
    A.volume_cone (fun i => M (φ i)) (fun i => hk _) H hθ.1 ht
  have he := euclideanUnitBallVolume_pos (m+1)
  refine ⟨ν,θ * euclideanUnitBallVolume (m+1),mul_pos hθ.1 he,
    mul_le_of_le_one_left he.le hθ.2,hν,hp,hr,hb,hupper,?_⟩
  intro R hR
  rw [hball R hR,mul_assoc]

theorem TangentAt.noncollapsed_extension (A : TangentAt z v) {x : T} (hx : x ≠ v)
    {D : ℝ} (hD : dist x v ≤ D) :
    ∃ b : T, dist v b = D ∧ dist v x + dist x b = D := by
  let _ : MeasurableSpace T := borel T
  let _ : BorelSpace T := ⟨rfl⟩
  obtain ⟨ν,_,_,_,hreg,hpos,hrad,_,_,hvol⟩ := A.noncollapsed_volume L M hk ha hnc
  let _ := hreg
  let _ := hpos
  exact hrad.extend_to hvol hx hD

theorem TangentAt.noncollapsed_ray (A : TangentAt z v) {x : T} (hx : x ≠ v) :
    ∃ γ : ℝ → T, γ 0 = v ∧ γ (dist v x) = x ∧
      ∀ s t, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = dist s t := by
  have hs := L.hasSegments (fun i => (M i).hasSegments)
  have hs' := A.limit.hasSegments (fun _ => Rescaling.hasSegments hs _)
  exact hs'.ray_through (fun _ hD => A.noncollapsed_extension L M hk ha hnc hx hD)

theorem TangentAt.iterated_splitting (hm : 0 < m) (A : TangentAt z v)
    {x : T} (hx : x ≠ v) {S : Type*} [MetricSpace S] [ProperSpace S] {w : S}
    (B : TangentAt x w) :
    ∃ γ : ℝ → S, Isometry γ ∧ γ 0 = w ∧
      ∃ e : S ≃ᵢ WithLp 2 (ℝ × ZeroLevel (busemann γ)),
        (∀ y, (e y).fst = busemann γ y) ∧
        ∀ u : ZeroLevel (busemann γ), e u.val = WithLp.toLp 2 (0,u) := by
  obtain ⟨b,hb,he⟩ := A.noncollapsed_extension L M hk ha hnc hx (lt_add_one (dist x v)).le
  have hbx : b ≠ x := by
    rintro rfl
    rw [dist_comm] at hb
    exact (lt_add_one _).ne hb
  obtain ⟨Z,d,q,κ,N,hκ,⟨P⟩⟩ :=
    L.smooth_blowup M hk (fun _ => z) A.scale A.vanishes A.limit
  obtain ⟨C,hC⟩ := hκ.bddAbove_range
  exact B.splitting_of_between P hm N (K := C) (fun i => hC (mem_range_self i))
    hx.symm hbx (he.trans hb.symm)

end CheegerColding
