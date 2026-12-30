import KahlerRigidity.PaperCovariantChart

/-!
# Ordinary and covariant vanishing along a coordinate system

When the lower jets vanish, every term where the connection hits an
argument has one fewer derivative on the scalar function. We prove the
comparison with any number of vector arguments already supplied. This
keeps the order of the slots and does not use any symmetry of higher
covariant derivatives.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option quotPrecheck false

open Set Filter PoincareMT
open scoped Topology ContDiff Manifold Bundle

namespace KahlerRigidity.ExtremalSplit

open Liu Liu.ParallelComplexStructure

variable {m j r : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {p : X} {u : X → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "IR" => (𝓡 m)
local notation "IE" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y

/-- Vanishing with the last j slots fixed, and r further arbitrary slots. -/
private def prefixZero (D : LeviCivitaData g) (u : X → ℝ) (p : X) :
    ℕ → (j : ℕ) → (Fin j → TX p) → Prop
  | 0,j,v => jet D u j p v = 0
  | r+1,j,v => ∀ a : TX p, prefixZero D u p r (j+1) (Fin.cons a v)

private theorem prefixZero_all (D : LeviCivitaData g) (u : X → ℝ) (p : X) (r j : ℕ) :
    (∀ v, prefixZero D u p r j v) ↔ ∀ w, jet D u (j+r) p w = 0 := by
  induction r generalizing j with
  | zero => simp only [prefixZero,Nat.add_zero]
  | succ r ih =>
    rw [show j+r.succ = j+1+r by omega,← ih (j+1)]
    constructor
    · intro h w
      rw [← Fin.cons_self_tail w]
      exact h (Fin.tail w) (w 0)
    exact fun h v a => h (Fin.cons a v)

private theorem derivative_succ_zero {F : E → ℝ} (hf : ContDiffAt ℝ ∞ F 0) (r : ℕ) :
    iteratedFDeriv ℝ (r+1) F 0 = 0 ↔
      ∀ a : E, iteratedFDeriv ℝ r (fun z => fderiv ℝ F z a) 0 = 0 := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) 0 := hf.fderiv_right (by simp)
  have he (a : E) (w : Fin r → E) :
      iteratedFDeriv ℝ r (fun z => fderiv ℝ F z a) 0 w =
        iteratedFDeriv ℝ r (fderiv ℝ F) 0 w a := by
    let L := ContinuousLinearMap.apply ℝ ℝ a
    change iteratedFDeriv ℝ r (L ∘ fderiv ℝ F) 0 w = _
    rw [L.iteratedFDeriv_comp_left (i := r) hd (WithTop.coe_le_coe.mpr (show (r : ℕ∞) ≤ ⊤ from le_top))]
    rfl
  constructor
  · intro h a
    apply ContinuousMultilinearMap.ext
    intro w
    have hw := DFunLike.congr_fun h (Fin.snoc w a)
    rw [iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last] at hw
    rw [he]
    exact hw
  intro h
  apply ContinuousMultilinearMap.ext
  intro w
  rw [iteratedFDeriv_succ_apply_right,←he,h,zero_apply]
  rfl

private def component (D : LeviCivitaData g) (u : X → ℝ) (V : Fin j → TM) (y : X) : ℝ :=
  jet D u j y (fun i => V i y)

private theorem component_reg (D : LeviCivitaData g) (hu : ContMDiff IR R ∞ u)
    {V : Fin j → TM} (hV : ∀ i, SmoothField (V i) p) :
    ∀ᶠ y in 𝓝 p, ContMDiffAt IR R ∞ (component D u V) y := by
  filter_upwards [eventually_all.mpr hV] with y hy
  exact (jet_smooth D hu j).contMDiffAt_apply hy

private def updateField (D : LeviCivitaData g) (V : Fin j → TM) (U : TM) (i : Fin j) :
    Fin j → TM := Function.update V i (D.covariantDerivativeOnFields U (V i))

private theorem updateField_reg (D : LeviCivitaData g) {V : Fin j → TM}
    (hV : ∀ i, SmoothField (V i) p) {U : TM} (hU : SmoothField U p) (i l : Fin j) :
    SmoothField (updateField D V U i l) p := by
  by_cases h : l = i
  · subst l
    rw [updateField,Function.update_self]
    exact connection_reg D hU (hV i)
  rw [updateField,Function.update_of_ne h]
  exact hV l

private theorem cons_reg {V : Fin j → TM} (hV : ∀ i, SmoothField (V i) p)
    {U : TM} (hU : SmoothField U p) (i : Fin (j+1)) :
    SmoothField ((Fin.cons U V : Fin (j+1) → TM) i) p := by
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hU
  | succ i => simpa only [Fin.cons_succ] using hV i

private theorem component_derivative (D : LeviCivitaData g) (hu : ContMDiff IR R ∞ u)
    {V : Fin j → TM} (hV : ∀ i, SmoothField (V i) p) (U : TM) :
    ∀ᶠ y in 𝓝 p, mvfderiv IR (component D u V) y (U y) =
      component D u (Fin.cons U V) y + ∑ i, component D u (updateField D V U i) y := by
  filter_upwards [eventually_all.mpr hV] with y hy
  have hc : (fun i => (Fin.cons U V : Fin (j+1) → TM) i y) = Fin.cons (U y) (fun i => V i y) := by
    funext i
    cases i using Fin.cases <;> simp
  have he (i : Fin j) : (fun l => updateField D V U i l y) =
      Function.update (fun l => V l y) i (D.connection (V i) y (U y)) := by
    funext l
    by_cases h : l = i
    · subst l
      rw [updateField,Function.update_self,Function.update_self]
      rfl
    rw [updateField,Function.update_of_ne h,Function.update_of_ne h]
  have hd := D.covariantTensorDerivative_on_fields (jet_smooth D hu j) V y
    (fun i => (hy i).mdifferentiableAt (by simp)) (U y)
  unfold component
  rw [hc,jet,hd]
  simp only [he,sub_add_cancel]

private theorem iterated_component_iff (D : LeviCivitaData g) (hu : ContMDiff IR R ∞ u)
    (ψ : E → X) (h₀ : ψ 0 = p) (hψ : ContMDiffAt IE IR ∞ ψ 0)
    (Z : E → TM) (hZ : ∀ a, SmoothField (Z a) p)
    (hs : Function.Surjective (fun a => Z a p))
    (hd : ∀ᶠ z in 𝓝 (0 : E), MDifferentiableAt IE IR ψ z ∧
      ∀ v : E, mfderiv IE IR ψ z v = Z v (ψ z))
    (r : ℕ) {j : ℕ} (V : Fin j → TM) (hV : ∀ i, SmoothField (V i) p)
    (hlo : ∀ k < j+r, ∀ w, jet D u k p w = 0) :
    iteratedFDeriv ℝ r (component D u V ∘ ψ) 0 = 0 ↔
      prefixZero D u p r j (fun i => V i p) := by
  have hreg {l : ℕ} {W : Fin l → TM} (hW : ∀ i, SmoothField (W i) p) :
      ContDiffAt ℝ ∞ (component D u W ∘ ψ) 0 := by
    have h := (component_reg D hu hW).self_of_nhds
    rw [← h₀] at h
    exact (h.comp 0 hψ).contDiffAt
  have ht : Tendsto ψ (𝓝 0) (𝓝 p) := h₀ ▸ hψ.continuousAt.tendsto
  induction r generalizing j with
  | zero =>
    constructor
    · intro h
      have he := DFunLike.congr_fun h 0
      rw [iteratedFDeriv_zero_apply,Function.comp_apply,h₀,zero_apply] at he
      exact he
    intro h
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_zero_apply,Function.comp_apply,h₀,zero_apply]
    exact h
  | succ r ih =>
    rw [derivative_succ_zero (hreg hV),prefixZero,
      hs.forall (p := fun a => prefixZero D u p r (j+1) (Fin.cons a (fun i => V i p)))]
    apply forall_congr'
    intro a
    let W : Fin (j+1) → TM := Fin.cons (Z a) V
    let G := fun i => component D u (updateField D V (Z a) i) ∘ ψ
    have hW : ∀ i, SmoothField (W i) p := cons_reg hV (hZ a)
    have hG (i) : ContDiffAt ℝ r (G i) 0 :=
      (hreg (updateField_reg D hV (hZ a) i)).of_le (WithTop.coe_le_coe.mpr (show (r : ℕ∞) ≤ ⊤ from le_top))
    have hsum : ∑ i, iteratedFDeriv ℝ r (G i) 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      apply (ih _ (updateField_reg D hV (hZ a) i)
        (fun k hk => hlo k (by omega))).mpr
      exact (prefixZero_all D u p r j).mpr (hlo _ (by omega)) _
    have he : (fun z => fderiv ℝ (component D u V ∘ ψ) z a) =ᶠ[𝓝 0]
        (component D u W ∘ ψ) + ∑ i, G i := by
      filter_upwards [hd, ht.eventually (component_reg D hu hV),
        ht.eventually (component_derivative D hu hV (Z a))] with z hz h₁ h₂
      rw [← mfderiv_eq_fderiv, mfderiv_comp z (h₁.mdifferentiableAt (by simp)) hz.1]
      change mvfderiv IR (component D u V) (ψ z) (mfderiv IE IR ψ z a) = _
      rw [hz.2,Pi.add_apply,Finset.sum_apply]
      exact h₂
    have hS : ContDiffAt ℝ r (∑ i, G i) 0 := by
      rw [show (∑ i, G i) = fun z => ∑ i, G i z by funext z; rw [Finset.sum_apply]]
      exact ContDiffAt.sum (fun i _ => hG i)
    have hw : (fun i => W i p) = Fin.cons (Z a p) (fun i => V i p) := by
      funext i
      cases i using Fin.cases <;> simp [W]
    rw [(he.iteratedFDeriv (𝕜 := ℝ) r).eq_of_nhds,
      iteratedFDeriv_add_apply ((hreg hW).of_le (WithTop.coe_le_coe.mpr (show (r : ℕ∞) ≤ ⊤ from le_top))) hS,
      iteratedFDeriv_sum_apply (u := Finset.univ) (f := G) (fun i _ => hG i),hsum,add_zero]
    have hnext := ih W hW (fun k hk => hlo k (by omega))
    rw [hw] at hnext
    exact hnext

/-- Lower ordinary derivatives of a smooth scalar in the centered chart
vanish precisely when all covariant derivatives of the same orders vanish. -/
theorem chart_jet_vanishing {n : ℕ}
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
    (K : ParallelComplexStructure D) (ha : K.AtlasCompatible n)
    (hdim : m = 2*n) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (p : X) (hu : ContMDiff IR R ∞ u) (k : ℕ) :
    (∀ j < k, iteratedFDeriv ℝ j (u ∘ (K.coordinates ha hd p).param) 0 = 0) ↔
      ∀ j < k, ∀ w, jet D u j p w = 0 := by
  let ψ := (K.coordinates ha hd p).param
  obtain ⟨hψ,Z,hZ,hs,hz⟩ := K.centered_chart_fields ha hdim hd p
  have step (r : ℕ) (hl : ∀ j < r, ∀ w, jet D u j p w = 0) :
      iteratedFDeriv ℝ r (u ∘ ψ) 0 = 0 ↔ ∀ w, jet D u r p w = 0 := by
    let V : Fin 0 → TM := Fin.elim0
    have h := iterated_component_iff D hu ψ (K.coordinates ha hd p).center hψ
      Z hZ hs hz r V (fun i => Fin.elim0 i) (by simpa using hl)
    have hh := prefixZero_all D u p r 0
    rw [Nat.zero_add] at hh
    rw [←hh]
    constructor
    · intro he v
      rw [Subsingleton.elim v (fun i => V i p)]
      exact h.mp he
    exact fun he => h.mpr (he _)
  constructor
  · intro h j hj
    induction j using Nat.strong_induction_on with
    | h j ih => exact (step j (fun i hi => ih i hi (hi.trans hj))).mp (h j hj)
  exact fun h j hj => (step j (fun i hi => h i (hi.trans hj))).mpr (h j hj)

end KahlerRigidity.ExtremalSplit
