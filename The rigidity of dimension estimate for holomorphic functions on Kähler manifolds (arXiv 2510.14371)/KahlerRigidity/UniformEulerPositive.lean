import KahlerRigidity.UniformEulerLayer

/-!
# Positivity on a finite growth space

An eigenvector modulo constants has a nonzero component of positive
top degree. Projection on that degree transfers the eigenvalue to the
diagonal block. A uniform bound for the projections at large radius
then forces the eigenvalue into the open right half-plane.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open PoincareMT Set Metric Filter Real
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.UniformEuler

open CheegerColding Liu Liu.GrowthApproximation UniformDerivation

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}
  {L : Module.End ℂ (X → ℂ)}

theorem tiny (s : Finset ℝ) (v : ℝ → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, 0 < v a → ε < v a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨ε,hε,h⟩ := ih
    by_cases ha : 0 < v a
    · refine ⟨min ε (v a/2),by positivity,fun b hb h₀ => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      exact lt_of_le_of_lt (min_le_left _ _) (h b hb h₀)
    refine ⟨ε,hε,fun b hb h₀ => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact (ha h₀).elim
    exact h b hb h₀

variable [ProperSpace X]

theorem positive_of_near (S : GrowthSplitting A p d)
    (ht : ThreeCircle p A) (hc : ∀ f ∈ A, Continuous f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ R : ℝ in atTop,
      ∀ L ∈ filtered A p d,
      (∀ α ∈ S.degrees, 0 < α → ∀ f ∈ S.space α,
        maxModulus p (L f - (α:ℂ) • f) R ≤ ε * maxModulus p f R) →
      Positive A p d L := by
  obtain ⟨C,hC,hu⟩ := S.proj_bound ht hc
  obtain ⟨ε,hε,he⟩ := tiny S.degrees (fun a => a/C)
  refine ⟨ε,hε,?_⟩
  filter_upwards [hu,eventually_gt_atTop (0:ℝ)] with R hproj hR
  intro L hL h μ f hf hn hm
  obtain ⟨a,ha,ha₀,hg,hne,htop⟩ := top_term S hf hn
  let g := proj S a f
  have hg' := S.le a ha hg
  have hg₀ := maxModulus_pos ht hg'.1 (hc _ hg'.1) hne hR
  obtain ⟨c,hm⟩ := hm
  have hm' : L f = μ • f + fun _ => c := funext hm
  have hc₀ : proj S a (fun _ => c) = 0 := by
    rw [proj_space S ha S.zero_mem ((S.zero_space _).mpr (fun _ => rfl)),if_neg ha₀.ne']
  have hp : proj S a (L g - (a:ℂ) • g) = (μ - (a:ℂ)) • g := by
    have hgg : proj S a g = g := (proj_space S ha ha hg).trans (if_pos rfl)
    rw [map_sub,map_smul,hgg,sub_smul]
    change proj S a (L (proj S a f)) - _ = _
    rw [←htop L hL,hm',map_add,map_smul,hc₀,add_zero]
  have hd := (growthSpace A p d).sub_mem (maps hL g hg')
    ((growthSpace A p d).smul_mem (a:ℂ) hg')
  have hs := hproj ⟨_,hd⟩ _ ha
  rw [←proj_eq,hp,modulus_smul p (hc _ hg'.1) hR] at hs
  have ht' := hs.trans (mul_le_mul_of_nonneg_left (h a ha ha₀ g hg) hC.le)
  rw [←mul_assoc] at ht'
  have hnorm : ‖μ - (a:ℂ)‖ ≤ C * ε := le_of_mul_le_mul_right ht' hg₀
  have ha' : C * ε < a := (mul_comm _ _).trans_lt
    ((lt_div_iff₀ hC).mp (he _ ha (div_pos ha₀ hC)))
  have hh := Complex.abs_re_le_norm (μ - (a:ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at hh
  linarith [(abs_lt.mp (hh.trans_lt (hnorm.trans_lt ha'))).1]

end KahlerRigidity.UniformEuler
