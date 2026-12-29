import CheegerColding.FrameDirections

/-!
# A distance frame of rank j forces j Euclidean factors in every tangent
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y T : Type*} [MetricSpace Y] [MetricSpace T] [ProperSpace T]
  {z : Y} {v : T} {ε η : ℝ} {j : ℕ} {F : DistanceFrame j Y}

theorem frame_tolerance (j : ℕ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ (j:ℝ)*(j*(2*ε)) ≤ η := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ((ht.const_mul 2).const_mul (j:ℝ)).const_mul (j:ℝ)
  simp only [mul_zero] at hh
  obtain ⟨t,h,h'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hh.eventually (gt_mem_nhds hη))).exists
  exact ⟨t,h,h'.le⟩

theorem frame_gram_error {k : ℕ} {d : Fin (j+1) → EuclideanSpace ℝ (Fin k)}
    (h : ∀ a b, |inner ℝ (d a) (d b) - (if a = b then 1 else 0)| ≤ 2*ε) :
    gramError d ≤ ((j+1:ℕ):ℝ)*(((j+1:ℕ):ℝ)*(2*ε)) := by
  unfold gramError
  calc
    _ ≤ ∑ _b : Fin (j+1), ∑ _a : Fin (j+1), 2*ε :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => h a b
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem DistanceFrame.Accurate.flat_rank (hF : F.Accurate ε z)
    (A : TangentAt z v) (hs : HasSegments Y) (ht : SplitsLines T)
    (hε : 0 ≤ ε) (hsmall : (j:ℝ)*(j*(2*ε)) ≤ 1/2)
    {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → T}
    (hf : Isometry f) (h₀ : f 0 = v) (hn : ¬HasFlat (k+1) v) : j ≤ k := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    obtain ⟨d,hd,he,_⟩ := hF.directions A (Ultrafilter.of_le atTop) hs ht hf h₀
      (fun _ hγ hγ₀ => ht.line_in_maximal_flat hf (h₀.symm ▸ hn) hγ hγ₀) hε
    have hh := (gram_independent ((frame_gram_error he).trans hsmall)
      (fun i => (hd i).le)).fintype_card_le_finrank
    rwa [Fintype.card_fin,finrank_euclideanSpace_fin] at hh

theorem DistanceFrame.Accurate.splitting (hF : F.Accurate ε z)
    (A : TangentAt z v) (hs : HasSegments Y) (ht : SplitsLines T)
    (hε : 0 ≤ ε) (hsmall : (j:ℝ)*(j*(2*ε)) ≤ 1/2) (hn : ¬SplitsEuclidean (j+1) T) :
    SplitsEuclidean j T := by
  obtain ⟨k,hk,⟨f,hf,h₀⟩,hk'⟩ := maximal_flat_of_bound (o := v) (k := j)
    (fun h => hn ((ht.splitsEuclidean_iff v).mpr h))
  have he := le_antisymm hk (hF.flat_rank A hs ht hε hsmall hf h₀ hk')
  subst k
  exact (ht.splitsEuclidean_iff v).mpr ⟨f,hf,h₀⟩

end CheegerColding
