import CheegerColding.TangentPacking
import CheegerColding.MetricExtraction
import CheegerColding.TangentLine

/-! # Existence of proper metric tangents at every point of a Ricci limit -/

noncomputable section
set_option autoImplicit false
open Metric Filter Set
open scoped Topology
namespace CheegerColding

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
  {m : ℕ} {k : ℕ → ℝ} {Y : Type*} [MetricSpace Y] {o : Y}
  (L : PointedLimit o X p)
include L

/-- Every sequence of scales in (0,1] tending to zero has a convergent
subsequence at every point. The conclusion concerns metric blow-ups only. -/
theorem PointedLimit.tangent_subsequence (M : ∀ i, RicciModel m (k i) (X i))
    {K : ℝ} (hk : ∀ i, k i ≤ K) (z : Y) (r : ℕ → Set.Ioi (0:ℝ))
    (hr : ∀ i, (r i).val ≤ 1) (hr₀ : Tendsto (fun i => (r i).val) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (T : Type) (_ : MetricSpace T) (v : T), StrictMono φ ∧
      ProperSpace T ∧ ∃ H : TangentAt z v, H.scale = r ∘ φ := by
  obtain ⟨φ,T,d,v,hφ,hT,⟨H⟩⟩ := exists_pointed_limit_of_nets (L.rescaling_nets M hk z r hr)
  exact ⟨φ,T,d,v,hφ,hT,⟨r ∘ φ,hr₀.comp hφ.tendsto_atTop,H⟩,rfl⟩

/-- Existence of a proper geodesic tangent. No noncollapse assumption. -/
theorem PointedLimit.exists_tangent [ProperSpace Y] (M : ∀ i, RicciModel m (k i) (X i))
    {K : ℝ} (hk : ∀ i, k i ≤ K) (z : Y) :
    ∃ (T : Type) (_ : MetricSpace T) (v : T), ProperSpace T ∧ HasSegments T ∧
      Nonempty (TangentAt z v) := by
  let r : ℕ → Set.Ioi (0:ℝ) := fun j => ⟨1/((j:ℝ)+1),show 0 < 1/((j:ℝ)+1) by positivity⟩
  have hr (i : ℕ) : (r i).val ≤ 1 :=
    (div_le_one (by positivity : 0 < (i:ℝ)+1)).mpr (by simp)
  obtain ⟨φ,T,d,v,_,hT,H,_⟩ := L.tangent_subsequence M hk z r hr
    tendsto_one_div_add_atTop_nhds_zero_nat
  let _ : ProperSpace T := hT
  have hs := L.hasSegments (fun i => (M i).hasSegments)
  exact ⟨T,d,v,hT,H.limit.hasSegments (fun _ => Rescaling.hasSegments hs _),⟨H⟩⟩

end CheegerColding
