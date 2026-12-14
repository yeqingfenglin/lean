import KahlerRigidity.LineSplitting
import Mathlib.Topology.Separation.Connected

/-! # The metric quotient and the dimension gap from local isometries -/

noncomputable section
namespace KahlerRigidity

open scoped Manifold Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {n d : ℕ}

/-- A minimizing segment, parametrized on [0,1] and extended continuously
to the real line with the same Lipschitz constant, joins each pair. -/
def HasSegments (X : Type*) [MetricSpace X] :=
  ∀ x y : X, ∃ g : C(ℝ,X), g 0 = x ∧ g 1 = y ∧
    ∀ s t : ℝ, dist (g s) (g t) ≤ dist x y * |s-t|

/-- Radial equality near each point is enough for the covering argument. -/
def LocallyPreservesDistances (π : X → Y) :=
  ∀ x : X, ∀ᶠ y in 𝓝 x, dist (π x) (π y) = dist x y

/-- A local speed bound controls the endpoint distance. A positive excess
would force a maximum away from zero of the penalized distance function.
Moving slightly backwards along the path contradicts maximality. -/
theorem endpoint_estimate (g : C(ℝ,X)) (D : ℝ)
    (h : ∀ t : ℝ, ∀ᶠ s in 𝓝 t, dist (g t) (g s) ≤ D * |t-s|) :
    dist (g 0) (g 1) ≤ D := by
  by_contra! hneg
  obtain ⟨B,hB,hB'⟩ := exists_between hneg
  let u := fun t : ℝ => dist (g 0) (g t) - B*t
  have hu : Continuous u := by unfold u; fun_prop
  obtain ⟨t,ht,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) hu.continuousOn
  have ht₀ : 0 < t := by
    have hh : u 1 ≤ u t := hm ⟨zero_le_one,le_rfl⟩
    refine lt_of_le_of_ne ht.1 ?_
    intro he
    subst t
    simp [u] at hh
    linarith
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp (h t)
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt ht₀ (show t-δ < t by linarith))
  obtain ⟨hs₀,hsδ⟩ := max_lt_iff.mp hs
  have hloc := hδ' (y := s) (by rw [Real.dist_eq,abs_of_neg (by linarith : s-t < 0)]; linarith)
  rw [abs_of_pos (sub_pos.mpr hs')] at hloc
  have hmax : u s ≤ u t := hm ⟨hs₀.le,hs'.le.trans ht.2⟩
  unfold u at hmax
  have htri := dist_triangle (g 0) (g s) (g t)
  rw [dist_comm (g s)] at htri
  nlinarith [mul_pos (sub_pos.mpr hB) (sub_pos.mpr hs')]

/-- The nonexpansion and distance lifting used in the argument for Theorem
1.6 follow from the local isometry and existence of minimizing segments. -/
theorem covering_metric {π : X → Y} (hcov : IsCoveringMap π)
    (hl : LocallyPreservesDistances π) (hX : HasSegments X) (hY : HasSegments Y) :
    (∀ x y, dist (π x) (π y) ≤ dist x y) ∧ RealizesDistances π := by
  have hπ (x y) : dist (π x) (π y) ≤ dist x y := by
    obtain ⟨g,h₀,h₁,hg⟩ := hX x y
    let f : C(ℝ,Y) := ⟨π ∘ g,hcov.continuous.comp g.continuous⟩
    have hb : dist (f 0) (f 1) ≤ dist x y := by
      apply endpoint_estimate
      intro t
      filter_upwards [(g.continuous.tendsto t).eventually (hl (g t))] with s hs
      exact hs.trans_le (hg t s)
    change dist (π (g 0)) (π (g 1)) ≤ _ at hb
    rwa [h₀,h₁] at hb
  refine ⟨hπ,fun x y => ?_⟩
  obtain ⟨g,h₀,h₁,hg⟩ := hY (π x) y
  obtain ⟨f,⟨hf,hfg⟩,_⟩ := hcov.existsUnique_continuousMap_lifts g 0 x h₀.symm
  have he (s : ℝ) : π (f s) = g s := congrFun hfg s
  have h₁' := (he 1).trans h₁
  refine ⟨f 1,h₁',le_antisymm ?_ (by simpa only [h₁'] using hπ x (f 1))⟩
  have hb : dist (f 0) (f 1) ≤ dist (π x) y := by
    apply endpoint_estimate
    intro t
    filter_upwards [(f.continuous.tendsto t).eventually (hl (f t))] with s hs
    rw [← hs,he,he]
    exact hg t s
  rwa [hf] at hb

section Charts

variable [ChartedSpace (Fin n → ℂ) X]

theorem point_of_dimension_zero [PreconnectedSpace X] (hn : n = 0) : Subsingleton X := by
  subst n
  have : DiscreteTopology X := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    let e := chartAt (Fin 0 → ℂ) x
    have hx : x ∈ e.source := mem_chart_source _ _
    have he : e.source = {x} := by
      ext y
      constructor
      · intro hy
        exact e.injOn hy hx (Subsingleton.elim _ _)
      · rintro rfl
        exact hx
    rw [← he]
    exact e.open_source
  exact PreconnectedSpace.trivial_of_discrete

/-- Realize the analytic coordinates by translating an actual manifold
chart. The two hypotheses are local metric control and analyticity in
this chart for the holomorphic function algebra. -/
def centeredCoordinates (p : X)
    (hl : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 p,
      dist (chartAt (Fin n → ℂ) p y) (chartAt (Fin n → ℂ) p p) ≤ K * dist p y)
    (ha : ∀ f : holomorphicAlgebra n (X := X),
      AnalyticAt ℂ (f.val ∘ (chartAt (Fin n → ℂ) p).symm) (chartAt (Fin n → ℂ) p p)) :
    AnalyticCoordinates (Fin n) (holomorphicAlgebra n) p := by
  let e := chartAt (Fin n → ℂ) p
  have hp : p ∈ e.source := mem_chart_source _ _
  refine ⟨fun z => e.symm (e p + z),by simp [e.left_inv hp],fun y => e y - e p,?_,?_,?_⟩
  · filter_upwards [e.open_source.mem_nhds hp] with y hy
    rw [add_sub_cancel, e.left_inv hy]
  · simpa only [e,dist_eq_norm] using hl
  · intro f
    have hh : AnalyticAt ℂ (fun z => e p + z) 0 := analyticAt_const.add analyticAt_id
    have hf : AnalyticAt ℂ (f.val ∘ e.symm) (e p + 0) := by rw [add_zero]; exact ha f
    exact hf.comp hh

end Charts

/-- The dimension estimate and the rigidity gap, conditional on the
geometric splitting and local covering inputs. -/
theorem dimension_gap {P : ∀ m : ℕ, Factor m → Prop} {F : Factor n}
    (hP : P n F) (split : SplitsLine P)
    [ChartedSpace (Fin n → ℂ) X] {π : F.X → X}
    (hcov : IsCoveringMap π) (hl : LocallyPreservesDistances π)
    (hF : HasSegments F.X) (hX : HasSegments X)
    (hh : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) π)
    (hs : HasHolomorphicSheets n π) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    Module.finrank ℂ (O n (π F.p) d) ≤ N₁ n d ∧
    (Module.finrank ℂ (O n (π F.p) d) = N₁ n d ↔ FlatAt n (π F.p)) ∧
    (¬FlatAt n (π F.p) → Module.finrank ℂ (O n (π F.p) d) ≤ N₂ n d) := by
  obtain ⟨hπ,hr⟩ := covering_metric hcov hl hF hX
  have hgap := first_rigidity_of_line_splitting hP split hcov hπ hr hh hs hd
  have hlt := second_lt_first hn hd
  have hnflat (he : ¬FlatAt n (π F.p)) : Module.finrank ℂ (O n (π F.p) d) ≤ N₂ n d :=
    le_of_not_gt (fun h => he (hgap h))
  refine ⟨?_, ⟨fun he => hgap (by omega), fun he => he.dimension d⟩, hnflat⟩
  by_cases he : FlatAt n (π F.p)
  · exact (he.dimension d).le
  exact (hnflat he).trans hlt.le

/-- Assemble a factor using an actual centered manifold chart. -/
def Factor.ofChart {X : Type} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
    [PreconnectedSpace X] (p : X)
    (hl : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 p,
      dist (chartAt (Fin n → ℂ) p y) (chartAt (Fin n → ℂ) p p) ≤ K * dist p y)
    (ha : ∀ f : holomorphicAlgebra n (X := X),
      AnalyticAt ℂ (f.val ∘ (chartAt (Fin n → ℂ) p).symm) (chartAt (Fin n → ℂ) p p))
    (h : ThreeCircle p (holomorphicAlgebra n)) : Factor n where
  X := X
  p := p
  c := centeredCoordinates p hl ha
  three := h
  point := point_of_dimension_zero

section FlatCover

variable [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]

theorem FlatAt.hasSegments {x : X} (h : FlatAt n x) : HasSegments X := by
  obtain ⟨E,_,_,_⟩ := h
  intro a b
  obtain ⟨a,rfl⟩ := E.surjective a
  obtain ⟨b,rfl⟩ := E.surjective b
  let g : C(ℝ,X) := ⟨fun t => E (a + t • (b-a)),
    E.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))⟩
  refine ⟨g,by simp [g],by simp [g],fun s t => ?_⟩
  change dist (E (a + s • (b-a))) (E (a + t • (b-a))) ≤ _
  rw [E.isometry.dist_eq,E.isometry.dist_eq,dist_eq_norm,add_sub_add_left_eq_sub,
    ← sub_smul,norm_smul,Real.norm_eq_abs,dist_comm a,dist_eq_norm,mul_comm]

/-- Theorem 3.3 at its own threshold, for a local isometric holomorphic
covering with a flat total space. -/
theorem flat_cover_rigidity {π : X → Y} {x : X}
    (hx : FlatAt n x) (hcov : IsCoveringMap π) (hloc : LocallyPreservesDistances π)
    (hY : HasSegments Y)
    (hh : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) π)
    (hs : HasHolomorphicSheets n π) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdim : N₃ n d + 1 ≤ Module.finrank ℂ (O n (π x) d)) :
    SimplyConnectedSpace Y ∧ FlatAt n (π x) := by
  obtain ⟨hπ,hr⟩ := covering_metric hcov hloc hx.hasSegments hY
  obtain ⟨E,hE,hf,hg⟩ := hx
  let F := fun z : Fin n → ℂ => E (WithLp.toLp 2 z)
  let G := fun x => WithLp.ofLp (E.symm x)
  have hsF : HasHolomorphicSheets n F := by
    intro z
    refine ⟨G,hg _,Filter.Eventually.of_forall fun w => ?_⟩
    exact congrArg WithLp.ofLp (E.symm_apply_apply (WithLp.toLp 2 w))
  let p := π ∘ F
  have hp : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) p := hh.comp hf
  have hsp : HasHolomorphicSheets n p := hs.comp hsF hf.continuous
  have htr (τ : (Fin n → ℂ) → (Fin n → ℂ)) (hc : Continuous τ) (h : p ∘ τ = p) :
      Differentiable ℂ τ := by
    apply mdifferentiable_iff_differentiable.mp
    apply holomorphic_lift hsp hc
    rw [h]
    exact hp
  obtain ⟨hc,hps,K,hb,hl⟩ := flat_metric hcov hπ hr E.toEquiv E.isometry
  have h0 : p 0 = π x := by simp [p,F,hE]
  have hgr : ∀ f ∈ O n (π x) d, HasGrowth (p 0) d f := by
    rw [h0]
    exact fun _ h => h.2
  have ha : ∀ f ∈ O n (π x) d, AnalyticOnNhd ℂ (f ∘ p) Set.univ := by
    intro f h
    have h₁ : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f := h.1
    exact analytic_of_differentiable_growth (mdifferentiable_iff_differentiable.mp (h₁.comp hp))
      (growth_under_lipschitz (hgr _ h) hl)
  have hdim' : (Fintype.card (Fin n) + d).choose d -
      (Fintype.card (Fin n) + d - 1).choose (d-1) + 1 ≤
      Module.finrank ℂ (O n (π x) d) := by
    rw [Fintype.card_fin]
    have he : (n+d).choose d = (n+d-1).choose (d-1) + (n+d-1).choose d := by
      simpa only [Nat.sub_add_cancel hd,show n+d-1+1=n+d by omega]
        using Nat.choose_succ_succ' (n+d-1) (d-1)
    unfold N₃ at hdim
    rw [show n-1+d=n+d-1 by omega] at hdim
    omega
  have hi : Function.Injective p := flat_cover_injective hc hps hb hl htr hd _ ha hgr hdim'
  have hpi : Function.Injective π := by
    intro a b hab
    have he (z : X) : F (G z) = z := E.apply_symm_apply _
    have he' : G a = G b := hi (by simp only [p,Function.comp_apply,he,hab])
    exact (he a).symm.trans ((congrArg F he').trans (he b))
  have hiso : Isometry π := by
    apply Isometry.of_dist_eq
    intro a b
    obtain ⟨z,hz,he⟩ := hr a (π b)
    rw [hpi hz] at he
    exact he.symm
  have hsur : Function.Surjective π := by
    intro y
    obtain ⟨z,hz,_⟩ := hr x y
    exact ⟨z,hz⟩
  let T : EuclideanSpace ℂ (Fin n) ≃ᵢ Y :=
    ⟨E.toEquiv.trans (Equiv.ofBijective π ⟨hpi,hsur⟩), hiso.comp E.isometry⟩
  have : ContractibleSpace Y := T.toHomeomorph.symm.contractibleSpace
  refine ⟨inferInstance,T,congrArg π hE,hp,?_⟩
  let L := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)
  refine holomorphic_lift hsp (L.continuous.comp T.symm.continuous) ?_
  have he : p ∘ (L ∘ T.symm) = id := funext (fun y => T.apply_symm_apply y)
  change MDifferentiable _ _ (p ∘ (L ∘ T.symm))
  rw [he]
  exact mdifferentiable_id

end FlatCover
end KahlerRigidity
