import PDEWeak.LiLiZhang
import PDEWeak.LLZNorm

/-!
# Interior estimates with the full Hölder norms

The PDE is given by the local Bedford–Taylor relation or by equality
with the canonical measure. Almost everywhere measurability and
continuity of the density follow from the stated data. The estimates
are uniform over domains, functions and sets with a fixed lower bound
on their distance to the boundary.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric Set TopologicalSpace MeasureTheory InteriorCMA
open scoped NNReal ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocalBedfordTaylorMeasure)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {α β m U M δ : ℝ}
local notation "X" => ComplexModel n

theorem InteriorData.of_full_norm {Ω : Opens X} {u f : X → ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hU : 0 ≤ U) (hM : 0 ≤ M) (hm : 0 < m)
    (he : IsLocalBedfordTaylorMeasure Ω u (determinantMeasure Ω f))
    (hu : ContDiffOn ℝ 1 u Ω) (hsize : c1HolderNorm u Ω α ≤ ENNReal.ofReal U)
    (hf : c0HolderNorm f Ω β ≤ ENNReal.ofReal M)
    (hfloor : ∀ z ∈ Ω, m ≤ f z) :
    InteriorData Ω u f α β U m M M (U+U) := by
  have h0 : supNormOn u Ω ≤ ENNReal.ofReal U :=
    (le_add_right (le_add_right le_rfl)).trans hsize
  have h1 : supNormOn (fderiv ℝ u) Ω ≤ ENNReal.ofReal U :=
    (le_add_right (le_add_left le_rfl)).trans hsize
  have h2 : holderSeminormOn (fderiv ℝ u) Ω α ≤ ENNReal.ofReal U :=
    (le_add_left le_rfl).trans hsize
  have h3 : supNormOn f Ω ≤ ENNReal.ofReal M := (le_add_right le_rfl).trans hf
  have h4 : holderSeminormOn f Ω β ≤ ENNReal.ofReal M := (le_add_left le_rfl).trans hf
  have hc := (holderSeminormOn_le_iff_holderOnWith.mp h4).continuousOn
    (Real.toNNReal_pos.mpr hβ)
  refine ⟨⟨?_,hc.aemeasurable Ω.isOpen.measurableSet,he⟩,?_,⟨?_,?_⟩,?_,?_⟩
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact hm.le.trans (hfloor z hz)
  · intro z hz
    simpa only [Real.norm_eq_abs] using add_le_add ((supNormOn_le_iff hU).mp h0 z hz)
      ((supNormOn_le_iff hU).mp h1 z hz)
  · intro z hz
    exact (hu.contDiffAt (Ω.isOpen.mem_nhds hz)).differentiableAt one_ne_zero
  · exact (holderSeminormOn_le_iff hα hU).mp h2
  · intro z hz
    exact ⟨hfloor z hz,(le_abs_self (f z)).trans (by
      simpa only [Real.norm_eq_abs] using (supNormOn_le_iff hM).mp h3 z hz)⟩
  · intro x hx y hy
    rw [abs_sub_comm]
    simpa only [Real.norm_eq_abs] using (holderSeminormOn_le_iff hβ.le hM).mp h4 x hx y hy

/-- Convert a componentwise interior estimate into the full norm formulation. -/
theorem DomainEstimate.full_norm (h : DomainEstimate n α β)
    (hα : 0 ≤ α) (hβ : 0 < β) (hU : 0 ≤ U) (hM : 0 ≤ M) (hm : 0 < m) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens X) (s : Set X), (∀ p ∈ s, ball p δ ⊆ Ω) →
      ∀ u f : X → ℝ, IsLocalBedfordTaylorMeasure Ω u (determinantMeasure Ω f) →
      ContDiffOn ℝ 1 u Ω → c1HolderNorm u Ω α ≤ ENNReal.ofReal U →
      c0HolderNorm f Ω β ≤ ENNReal.ofReal M → (∀ z ∈ Ω, m ≤ f z) →
      ContDiffOn ℝ 2 u Ω ∧ c2HolderNorm u s β ≤ ENNReal.ofReal C := by
  obtain ⟨hglob,_,hloc⟩ := h U m M M (U+U) hU hm hM (add_nonneg hU hU)
  obtain ⟨C,hC,hbound⟩ := hloc δ hδ
  refine ⟨4*C,by positivity,?_⟩
  intro Ω s hs u f he hu h1 hf hfloor
  have hd := InteriorData.of_full_norm hα hβ hU hM hm he hu h1 hf hfloor
  exact ⟨hglob Ω u f hd,(hbound Ω s hs u f hd).full_norm hβ.le hC.le⟩

/-- Theorem 1.2 of Li–Li–Zhang, in terms of the two input norms,
the lower density bound and the interior distance. -/
theorem li_li_zhang_full_norm (hn : 0 < n)
    (hα : 0 < α) (hα1 : α < 1)
    (hβ : 1-α/((n:ℝ)*(2+α)-1) < β) (hβ1 : β < 1)
    (hU : 0 ≤ U) (hM : 0 ≤ M) (hm : 0 < m) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens X) (s : Set X), (∀ p ∈ s, ball p δ ⊆ Ω) →
      ∀ u f : X → ℝ, IsLocalBedfordTaylorMeasure Ω u (determinantMeasure Ω f) →
      ContDiffOn ℝ 1 u Ω → c1HolderNorm u Ω β ≤ ENNReal.ofReal U →
      c0HolderNorm f Ω α ≤ ENNReal.ofReal M → (∀ z ∈ Ω, m ≤ f z) →
      ContDiffOn ℝ 2 u Ω ∧ c2HolderNorm u s α ≤ ENNReal.ofReal C := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : α < (n:ℝ)*(2+α)-1 := by nlinarith
  have hβ0 : 0 ≤ β := (sub_nonneg.mpr
    ((div_le_one (hα.trans hd)).mpr hd.le)).trans hβ.le
  exact (li_li_zhang_domain hn hβ hβ1 hα hα1).full_norm hβ0 hα hU hM hm hδ

/-- The full norm on a relatively compact subset. Compact containment
furnishes the margin for the preceding uniform estimate. -/
theorem li_li_zhang_on_compact (hn : 0 < n)
    (hα : 0 < α) (hα1 : α < 1)
    (hβ : 1-α/((n:ℝ)*(2+α)-1) < β) (hβ1 : β < 1)
    (hU : 0 ≤ U) (hM : 0 ≤ M) (hm : 0 < m)
    (Ω : Opens X) (s : Set X) (hc : IsCompact (closure s)) (hs : closure s ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : X → ℝ,
      IsLocalBedfordTaylorMeasure Ω u (determinantMeasure Ω f) →
      ContDiffOn ℝ 1 u Ω → c1HolderNorm u Ω β ≤ ENNReal.ofReal U →
      c0HolderNorm f Ω α ≤ ENNReal.ofReal M → (∀ z ∈ Ω, m ≤ f z) →
      ContDiffOn ℝ 2 u Ω ∧ c2HolderNorm u s α ≤ ENNReal.ofReal C := by
  obtain ⟨δ,hδ,hr⟩ := hc.exists_thickening_subset_open Ω.isOpen hs
  obtain ⟨C,hC,h⟩ := li_li_zhang_full_norm hn hα hα1 hβ hβ1 hU hM hm hδ
  exact ⟨C,hC,h Ω s fun p hp => (ball_subset_thickening (subset_closure hp) δ).trans hr⟩

/-- The estimate of Theorem 1.1 of arXiv:2611.41865 in the paper's
full norm, uniform over all ball centres. The lower bound is on the
infimum of the density on the open ball. -/
theorem interior_c2beta_full_norm (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hU : 0 ≤ U) (hM : 0 ≤ M) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : X) (u f : X → ℝ),
      IsLocalBedfordTaylorMeasure (interiorBall o) u (determinantMeasure (interiorBall o) f) →
      ContDiffOn ℝ 1 u (ball o 2) → c1HolderNorm u (ball o 2) α ≤ ENNReal.ofReal U →
      c0HolderNorm f (ball o 2) β ≤ ENNReal.ofReal M → m ≤ ⨅ z : ball o 2, f z →
      ContDiffOn ℝ 2 u (ball o 1) ∧ c2HolderNorm u (ball o 1) β ≤ ENNReal.ofReal C := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hα0 : 0 ≤ α := (sub_nonneg.mpr
    ((div_le_one (show (0:ℝ) < n by linarith)).mpr hn')).trans hα.le
  obtain ⟨C,hC,h⟩ := (interior_c2beta_domain hn hα hα1 hβ hβ1).full_norm
    hα0 hβ hU hM hm one_pos
  refine ⟨C,hC,?_⟩
  intro o u f he hu h1 hf hi
  have hb : ∀ z ∈ ball o 2, ‖f z‖ ≤ M :=
    (supNormOn_le_iff hM).mp (show supNormOn f (ball o 2) ≤ ENNReal.ofReal M from
      (le_add_right le_rfl).trans hf)
  have hbb : BddBelow (Set.range fun z : ball o 2 => f z) := by
    refine ⟨-M,?_⟩
    rintro _ ⟨z,rfl⟩
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hb z z.property)).1
  have hl : ∀ z ∈ ball o 2, m ≤ f z :=
    fun z hz => hi.trans (ciInf_le hbb (⟨z,hz⟩ : ball o 2))
  have hi' : ∀ p ∈ ball o 1, ball p 1 ⊆ interiorBall o := by
    intro p hp x hx
    exact mem_ball.mpr (by linarith [mem_ball.mp hp,mem_ball.mp hx,dist_triangle x p o])
  obtain ⟨hs,hd⟩ := h (interiorBall o) _ hi' u f he hu h1 hf hl
  exact ⟨hs.mono (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2)),hd⟩

open PshLines KEBall.BedfordTaylor
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)

/-- A continuous PSH potential is eligible for the canonical top measure. -/
theorem locally_bounded_psh {Ω : Opens X} {u : X → ℝ}
    (hu : ContinuousOn u Ω) (hp : PlurisubharmonicOn (fun z => (u z : EReal)) Ω) :
    IsLocallyBoundedPshOn Ω u := by
  refine ⟨hp,?_⟩
  intro z hz
  obtain ⟨r,hr,hi⟩ := (nhds_basis_closedBall (x := z)).mem_iff.mp (Ω.isOpen.mem_nhds hz)
  obtain ⟨M,hM⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn (hu.mono hi)
  refine ⟨⟨ball z r,isOpen_ball⟩,mem_ball_self hr,ball_subset_closedBall.trans hi,M,?_⟩
  intro y hy
  simpa only [Real.norm_eq_abs] using hM y (ball_subset_closedBall hy)

/-- The local weak relation is equivalent to equality with the canonical
Bedford–Taylor measure. The decreasing approximations in its definition
are provided by the measure construction. -/
theorem local_measure_iff_top_measure {Ω : Opens X} {u f : X → ℝ}
    (hp : IsLocallyBoundedPshOn Ω u) :
    IsLocalBedfordTaylorMeasure Ω u (determinantMeasure Ω f) ↔
      topMeasure hp = determinantMeasure Ω f := by
  constructor
  · exact isLocalBedfordTaylorMeasure_unique (isLocalBedfordTaylorMeasure_top hp)
  · intro h
    rw [← h]
    exact isLocalBedfordTaylorMeasure_top hp

/-- The Li–Li–Zhang estimate starting with plurisubharmonicity and
equality of the two measures, with no approximation hypothesis. -/
theorem li_li_zhang_top_measure (hn : 0 < n)
    (hα : 0 < α) (hα1 : α < 1)
    (hβ : 1-α/((n:ℝ)*(2+α)-1) < β) (hβ1 : β < 1)
    (hU : 0 ≤ U) (hM : 0 ≤ M) (hm : 0 < m) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens X) (s : Set X), (∀ p ∈ s, ball p δ ⊆ Ω) →
      ∀ (u f : X → ℝ) (hu : ContDiffOn ℝ 1 u Ω)
        (hp : PlurisubharmonicOn (fun z => (u z : EReal)) Ω),
      topMeasure (locally_bounded_psh hu.continuousOn hp) = determinantMeasure Ω f →
      c1HolderNorm u Ω β ≤ ENNReal.ofReal U → c0HolderNorm f Ω α ≤ ENNReal.ofReal M →
      (∀ z ∈ Ω, m ≤ f z) →
      ContDiffOn ℝ 2 u Ω ∧ c2HolderNorm u s α ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,h⟩ := li_li_zhang_full_norm hn hα hα1 hβ hβ1 hU hM hm hδ
  refine ⟨C,hC,?_⟩
  intro Ω s hs u f hu hp he
  exact h Ω s hs u f ((local_measure_iff_top_measure _).mpr he) hu

/-- Exact conversion between interior balls and the distance to the
frontier of an open domain. The extended distance is infinite for an empty
frontier or an empty subset, so these cases need no separate assumptions. -/
theorem ball_margin_iff_frontier_distance {Ω : Opens X} {s : Set X} (hδ : 0 < δ) :
    (∀ p ∈ s, ball p δ ⊆ Ω) ↔ s ⊆ Ω ∧
      ENNReal.ofReal δ ≤ ⨅ p : s, infEDist (p : X) (frontier (Ω : Set X)) := by
  constructor
  · intro h
    refine ⟨fun p hp => h p hp (mem_ball_self hδ),le_iInf fun p => le_infEDist.mpr ?_⟩
    intro y hy
    rw [Ω.isOpen.frontier_eq] at hy
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff dist_nonneg,dist_comm]
    exact le_of_not_gt (fun hlt => hy.2 (h p p.property (mem_ball.mpr hlt)))
  rintro ⟨hs,hd⟩ p hp y hy
  by_contra h
  have hn : (Ω : Set X) ≠ Set.univ := fun he => h (he.symm ▸ Set.mem_univ y)
  obtain ⟨z,hz,hz'⟩ := exists_mem_frontier_infDist_compl_eq_dist (hs hp) hn
  have hz'' := le_infEDist.mp ((le_iInf_iff.mp hd) (⟨p,hp⟩ : s)) z hz
  change ENNReal.ofReal δ ≤ edist p z at hz''
  rw [edist_dist,ENNReal.ofReal_le_ofReal_iff dist_nonneg,← hz'] at hz''
  have hl : δ ≤ dist p y :=
    hz''.trans (infDist_le_dist_of_mem (show y ∈ (Ω : Set X)ᶜ from h))
  exact (not_lt.mpr hl) (by rw [dist_comm]; exact mem_ball.mp hy)

/-- The full estimate using the distance of the set to the boundary,
with the canonical Bedford–Taylor measure and the original exponents. -/
theorem li_li_zhang_boundary_distance (hn : 0 < n)
    (hα : 0 < α) (hα1 : α < 1)
    (hβ : 1-α/((n:ℝ)*(2+α)-1) < β) (hβ1 : β < 1)
    (hU : 0 ≤ U) (hM : 0 ≤ M) (hm : 0 < m) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens X) (s : Set X), s ⊆ Ω →
      ENNReal.ofReal δ ≤ ⨅ p : s, infEDist (p : X) (frontier (Ω : Set X)) →
      ∀ (u f : X → ℝ) (hu : ContDiffOn ℝ 1 u Ω)
        (hp : PlurisubharmonicOn (fun z => (u z : EReal)) Ω),
      topMeasure (locally_bounded_psh hu.continuousOn hp) = determinantMeasure Ω f →
      c1HolderNorm u Ω β ≤ ENNReal.ofReal U → c0HolderNorm f Ω α ≤ ENNReal.ofReal M →
      (∀ z ∈ Ω, m ≤ f z) →
      ContDiffOn ℝ 2 u Ω ∧ c2HolderNorm u s α ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,h⟩ := li_li_zhang_top_measure hn hα hα1 hβ hβ1 hU hM hm hδ
  exact ⟨C,hC,fun Ω s hs hd => h Ω s ((ball_margin_iff_frontier_distance hδ).mpr ⟨hs,hd⟩)⟩

end PDEWeak
