import CheegerColding.HalfSpace
import CheegerColding.SingularSet
import CheegerColding.MetricTangentCone

/-!
# Codimension-one reduction

An exceptional point outside the next lower stratum supplies a
smooth sequence whose pointed limit is the closed Euclidean
half-space, marked at a boundary point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

universe u

open PoincareMT RiemannianMetric

variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
  {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o z : Y}

theorem PointedLimit.half_space_of_exception (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    {a : ℝ} (ha : 0 < a) (hnc : ∀ᶠ i in atTop, a ≤ (M i).volume.real (ball (p i) 1))
    (hz : z ∈ singularSet (m+1) Y) (hex : z ∉ stratum (m-1) Y) :
    ∃ (Z : ℕ → Type u) (_ : ∀ i, MetricSpace (Z i)) (q : ∀ i, Z i)
      (κ : ℕ → ℝ) (_ : ∀ i, RicciModel m (κ i) (Z i)),
      Tendsto κ atTop (𝓝 0) ∧ Nonempty (PointedLimit
        (WithLp.toLp 2 (0,0) : HalfSpace m) Z q) := by
  rw [L.singular_eq_stratum hm M hk] at hz
  change ¬∀ (T : Type) [MetricSpace T] [ProperSpace T] (v : T),
    TangentAt z v → ¬SplitsEuclidean (m-1+1) T at hex
  rw [Nat.sub_add_cancel hm] at hex
  push Not at hex
  obtain ⟨T,d,hT,v,A,h⟩ := hex
  have hs : SplitsLines T := by
    intro γ hγ
    obtain ⟨e,he,_⟩ := A.splitting L hm M hk hγ
    exact ⟨e,he⟩
  have hn : ¬HasFlat (m+1) v := fun he => hz T v A ((hs.splitsEuclidean_iff v).mpr he)
  have hc := A.radial_cone L M hk ha hnc hm
  have ht := A.limit.hasSegments (fun _ =>
    Rescaling.hasSegments (L.hasSegments fun i => (M i).hasSegments) _)
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  obtain ⟨φ,μ,hφ,⟨H⟩,hreg,hcomp,h₁,_,hu⟩ := L.raw_volume M hk
  let _ := hreg
  let _ := (h₁ _ ha hnc).2
  obtain ⟨θ,hθ,_,hlim,_⟩ := hcomp.density (by omega) z (fun r hr => (hu z r hr).1)
  have hd := A.dimension_of_density (fun i => M (φ i)) (fun i => hk _) H hθ.1 hlim
    isOpen_univ ⟨v,mem_univ _⟩
  obtain ⟨e,he⟩ := hc.half_space ht hd hn h
  obtain ⟨Z,dZ,q,κ,N,hκ,⟨P⟩⟩ := L.smooth_blowup M hk (fun _ => z) A.scale A.vanishes A.limit
  exact ⟨Z,dZ,q,κ,N,hκ,⟨P.relabel e.symm (e.symm_apply_eq.mpr he.symm)⟩⟩

end CheegerColding