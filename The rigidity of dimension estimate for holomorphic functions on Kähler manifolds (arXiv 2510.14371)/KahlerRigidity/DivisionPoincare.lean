import KahlerRigidity.DivisionPoincareKernel
import PoincareLib.Geometry.Riemannian.Heat.Dirichlet.Compactness.Basic

/-!
# Poincaré inequality on precompact domains

A counterexample sequence of unit energy norm with gradient energy tending
to zero is compact in L² by Rellich. It is then Cauchy in the full energy
norm and its limit contradicts the triviality of the gradient kernel.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 940000

open PoincareMT PoincareMT.LeviCivitaData.Dirichlet UniformSpace
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace NNReal

namespace KahlerRigidity.Liu.ParallelComplexStructure.Division

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)


lemma energy_split (u : H1Zero D Ω) :
    ‖u‖ ^ 2 = gradientEnergy D Ω u u + ‖toL2 D Ω u‖ ^ 2 := by
  rw [gradientEnergy_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  ring

lemma energy_cauchySeq (u : ℕ → H1Zero D Ω)
    (he : Tendsto (fun j => gradientEnergy D Ω (u j) (u j)) atTop (𝓝 0))
    (h : CauchySeq (fun j => toL2 D Ω (u j))) : CauchySeq u := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds
    (by positivity : 0 < ε^2 / 8)))
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp h (ε/2) (by positivity)
  refine ⟨max N M,fun i hi j hj => ?_⟩
  obtain ⟨hi,hi'⟩ := max_le_iff.mp hi
  obtain ⟨hj,hj'⟩ := max_le_iff.mp hj
  have hd := hM i hi' j hj'
  rw [dist_eq_norm] at hd ⊢
  have hle : gradientEnergy D Ω (u i-u j) (u i-u j) ≤
      2 * gradientEnergy D Ω (u i) (u i) + 2 * gradientEnergy D Ω (u j) (u j) := by
    have hp := gradientEnergy_self_nonneg (u i + u j)
    simp only [map_add,add_apply,map_sub,sub_apply] at hp ⊢
    linarith
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  rw [energy_split,map_sub (toL2 D Ω)]
  linarith only [hle,hN i hi,hN j hj,(sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hd,
    sq_pos_of_pos hε]

lemma unit_counterexample (D : LeviCivitaData g) {Ω : Set X} {P : ℝ}
    (hp : 0 ≤ P) (h : ¬ HasTestPoincare D Ω P) :
    ∃ u : H1Zero D Ω, ‖u‖ = 1 ∧ gradientEnergy D Ω u u < 1/(P + 1) := by
  unfold HasTestPoincare at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  let v : H1Zero D Ω := a
  have hv : P * gradientEnergy D Ω v v < ‖toL2 D Ω v‖^2 := by
    simpa only [v,gradientEnergy_coe,toL2_coe] using ha
  have hpv : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro hn
    simp [hn] at hv
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hpv.ne']
  · simp only [map_smul,smul_apply,smul_eq_mul]
    field_simp
    linarith only [hv,energy_split v]

theorem test_poincare [ConnectedSpace X] [NoncompactSpace X]
    (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (ho : IsOpen Ω) (hcΩ : IsCompact (closure Ω)) :
    ∃ P : ℝ, 0 ≤ P ∧ HasTestPoincare D Ω P := by
  by_contra! hn
  choose u hu he using fun j : ℕ => unit_counterexample D
    (by positivity : (0:ℝ) ≤ j) (hn _ (by positivity))
  have hlim : Tendsto (fun j => gradientEnergy D Ω (u j) (u j)) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun j => gradientEnergy_self_nonneg (u j))
      (fun j => (he j).le)
  obtain ⟨v,σ,hσ,hv⟩ := exists_subseq_tendsto_toL2 D Ω hm ho hcΩ u (C := 1) fun j => (hu j).le
  have helim := hlim.comp hσ.tendsto_atTop
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete
    (energy_cauchySeq (fun j => u (σ j)) helim hv.cauchySeq)
  have hew : gradientEnergy D Ω w w = 0 := tendsto_nhds_unique
    ((show Continuous (fun z => gradientEnergy D Ω z z) by fun_prop).continuousAt.tendsto.comp hw)
    helim
  have hnw : ‖w‖ = 1 := tendsto_nhds_unique hw.norm
    (by simp only [hu]; exact tendsto_const_nhds)
  rw [energy_kernel hm hc ho hcΩ hew,norm_zero] at hnw
  exact zero_ne_one hnw

end KahlerRigidity.Liu.ParallelComplexStructure.Division
