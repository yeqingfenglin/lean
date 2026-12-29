import CheegerColding.PointedDiagonal
import CheegerColding.ScaledRicci
import CheegerColding.TangentExistence
import CheegerColding.Splitting

/-!
# Blow-ups of Ricci limits and splitting of tangents

The original sequence only has a uniform Ricci lower bound. A second
diagonal construction realizes every pointed blow-up as a new limit with
Ricci lower bounds tending to zero. This also works at varying centers.
No volume normalization, lower volume bound or cone hypothesis enters.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

universe u
variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
  {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
  {Y : Type*} [MetricSpace Y] {o z : Y} (L : PointedLimit o X p)
  {T : Type*} [MetricSpace T] {v : T}

include L

theorem PointedLimit.smooth_blowup (M : ∀ i, RicciModel m (k i) (X i))
    (hk : ∀ i, k i ≤ K) (z : ℕ → Y) (r : ℕ → Ioi (0:ℝ))
    (hr : Tendsto (fun i => (r i).val) atTop (𝓝 0))
    (A : PointedLimit v (fun i => Rescaling Y (r i)) (fun i => ⟨z i⟩)) :
    ∃ (Z : ℕ → Type u) (_ : ∀ i, MetricSpace (Z i)) (q : ∀ i, Z i)
      (κ : ℕ → ℝ) (_ : ∀ i, RicciModel m (κ i) (Z i)),
      Tendsto κ atTop (𝓝 0) ∧ Nonempty (PointedLimit v Z q) := by
  choose Z dZ N e he using fun i j => (M j).exists_rescaling (r i)
  let _ : ∀ i j, MetricSpace (Z i j) := dZ
  let q (i j : ℕ) := e i j (L.sample j (z i))
  let B (i : ℕ) : PointedLimit (⟨z i⟩ : Rescaling Y (r i)) (Z i) (q i) :=
    (L.recenter (z i)).scaleEquiv (r i) (e i) (he i)
  obtain ⟨n,_,hn⟩ := A.diagonal B (fun i => eventually_ge_atTop i)
  refine ⟨(fun i => Z i (n i)),fun i => dZ i (n i),fun i => q i (n i),
    fun i => k (n i)*(r i).val,fun i => N i (n i),?_,hn⟩
  have hupper : Tendsto (fun i => K*(r i).val) atTop (𝓝 0) := by
    simpa using hr.const_mul K
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun i => (N i (n i)).nonneg) (fun i => mul_le_mul_of_nonneg_right (hk _) (r i).property.le)

/-- Every line in any proper tangent splits off the real line, even
when curvature of the original approximating sequence was bounded
below by a fixed negative constant. -/
theorem TangentAt.splitting [ProperSpace T] (H : TangentAt z v) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    {γ : ℝ → T} (hγ : Isometry γ) :
    ∃ e : T ≃ᵢ WithLp 2 (ℝ × ZeroLevel (busemann γ)),
      (∀ y, (e y).fst = busemann γ y) ∧
      ∀ w : ZeroLevel (busemann γ), e w.val = WithLp.toLp 2 (0,w) := by
  obtain ⟨Z,d,q,κ,N,hκ,⟨B⟩⟩ :=
    L.smooth_blowup M hk (fun _ => z) H.scale H.vanishes H.limit
  exact B.splitting hm N hκ hγ

/-- At a strictly interior point of a minimizing segment, every proper
tangent splits with the vertex on the distinguished line. -/
theorem TangentAt.splitting_of_between [ProperSpace Y] [ProperSpace T] (H : TangentAt z v)
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    {a b : Y} (ha : a ≠ z) (hb : b ≠ z) (hz : dist a z + dist z b = dist a b) :
    ∃ γ : ℝ → T, Isometry γ ∧ γ 0 = v ∧
      ∃ e : T ≃ᵢ WithLp 2 (ℝ × ZeroLevel (busemann γ)),
        (∀ y, (e y).fst = busemann γ y) ∧
        ∀ w : ZeroLevel (busemann γ), e w.val = WithLp.toLp 2 (0,w) := by
  obtain ⟨γ,hγ,hv⟩ := H.line_of_between (L.hasSegments (fun i => (M i).hasSegments)) ha hb hz
  exact ⟨γ,hγ,hv,H.splitting L hm M hk hγ⟩

end CheegerColding
