import KahlerRigidity.Dichotomy

/-! # Iteration of an elementary geometric splitting

A single application of the external splitting theorem yields just a
biholomorphic product with one complex line. The changing product charts,
their metrics, their holomorphic restrictions, and the Taylor coefficient
maps on the residual manifolds are constructed below.
-/

noncomputable section
namespace KahlerRigidity
open scoped Manifold Topology

variable {n k m d : ℕ}

local notation "𝕀" k:max => 𝓘(ℂ, Fin k → ℂ)

/-- A pointed complex manifold with the analytic data for order estimates.
The zero-dimensional clause is the connected point case. -/
structure Factor (n : ℕ) where
  X : Type
  [metric : MetricSpace X]
  [charts : ChartedSpace (Fin n → ℂ) X]
  p : X
  c : AnalyticCoordinates (Fin n) (holomorphicAlgebra n) p
  three : ThreeCircle p (holomorphicAlgebra n)
  point : n = 0 → Subsingleton X

attribute [instance] Factor.metric Factor.charts

/-- The extremal function required by the splitting theorem. -/
def Factor.Extremal (Y : Factor m) : Prop :=
  ∃ (f : holomorphicAlgebra m (X := Y.X)) (j : ℕ), f ≠ 0 ∧ 1 ≤ j ∧
    HasOrder Y.c.taylor f j ∧ sInf (exponents Y.p f.val) = (j : ℝ)

/-- One splitting, with the actual product metric and holomorphic inverse. -/
structure LineSplit (Y : Factor m) (r : ℕ) where
  Z : Factor r
  e : (Z.X × ℂ) ≃ Y.X
  origin : e (Z.p,0) = Y.p
  metric : ∀ y z u v, dist (e (y,u)) (e (z,v)) ^ 2 = dist y z ^ 2 + dist u v ^ 2
  hol : MDifferentiable ((𝕀 r).prod 𝓘(ℂ, ℂ)) (𝕀 m) e
  inv : MDifferentiable (𝕀 m) ((𝕀 r).prod 𝓘(ℂ, ℂ)) e.symm

/-- The accumulated product coordinates after k splittings. -/
structure Stage (F : Factor n) (k : ℕ) where
  Y : Factor (n-k)
  e : (Y.X × (Fin k → ℂ)) ≃ F.X
  origin : e (Y.p,0) = F.p
  metric : ∀ y z u v, dist (e (y,u)) (e (z,v)) ^ 2 =
    dist y z ^ 2 + ∑ i, dist (u i) (v i) ^ 2
  hol : MDifferentiable ((𝕀 (n-k)).prod (𝕀 k)) (𝕀 n) e
  inv : MDifferentiable (𝕀 n) ((𝕀 (n-k)).prod (𝕀 k)) e.symm

namespace Stage
variable {F : Factor n}

def initial (F : Factor n) : Stage F 0 where
  Y := F
  e := {
    toFun := Prod.fst
    invFun := fun x => (x,0)
    left_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _)
    right_inv := fun _ => rfl }
  origin := rfl
  metric := by intros; simp
  hol := mdifferentiable_fst
  inv := mdifferentiable_id.prodMk mdifferentiable_const

private def pack (k : ℕ) : (ℂ × (Fin k → ℂ)) ≃L[ℂ] (Fin (k+1) → ℂ) :=
  (Fin.consLinearEquiv ℂ (fun _ : Fin (k+1) => ℂ)).toContinuousLinearEquiv

/-- Compose a new one-line splitting with the previously accumulated
chart. Euclidean distances add in squares, not in the sup norm. -/
def advance (S : Stage F k) (T : LineSplit S.Y (n-(k+1))) : Stage F (k+1) where
  Y := T.Z
  e := ((Equiv.prodCongr (Equiv.refl _) (pack k).symm.toEquiv).trans
    (Equiv.prodAssoc _ _ _).symm).trans
      ((Equiv.prodCongr T.e (Equiv.refl _)).trans S.e)
  origin := by
    change S.e (T.e (T.Z.p,0),0) = _
    rw [T.origin,S.origin]
  metric := by
    intro y z u v
    change dist (S.e (T.e (y,u 0),fun i => u i.succ))
      (S.e (T.e (z,v 0),fun i => v i.succ)) ^ 2 = _
    rw [S.metric,T.metric,Fin.sum_univ_succ,add_assoc]
  hol := by
    let J := (𝕀 (n-(k+1))).prod (𝕀 (k+1))
    have h₁ : MDifferentiable J (𝕀 (n-(k+1)))
        (Prod.fst : T.Z.X × (Fin (k+1) → ℂ) → _) := mdifferentiable_fst
    have h₂ : MDifferentiable J (𝕀 (k+1))
        (Prod.snd : T.Z.X × (Fin (k+1) → ℂ) → _) := mdifferentiable_snd
    have hh := (mdifferentiable_iff_differentiable.mpr (pack k).symm.differentiable).comp h₂
    obtain ⟨h₃,h₄⟩ := (mdifferentiable_prod_module_iff _).mp hh
    exact S.hol.comp ((T.hol.comp (h₁.prodMk h₃)).prodMk h₄)
  inv := by
    have hh := T.inv.comp S.inv.fst
    have hp := (mdifferentiable_prod_module_iff
      (fun x : F.X => ((T.e.symm (S.e.symm x).1).2,(S.e.symm x).2))).mpr
      ⟨hh.snd,S.inv.snd⟩
    exact hh.fst.prodMk ((mdifferentiable_iff_differentiable.mpr
      (pack k).differentiable).comp hp)

/-- Recover the analytic data of Theorem 3.1 from geometric charts. -/
def product (S : Stage F k) : ProductCoordinates (holomorphicAlgebra n) F.p n k where
  Y := S.Y.X
  y₀ := S.Y.p
  B := holomorphicAlgebra (n-k)
  T := S.Y.c.taylor
  bound := S.Y.c.orderBound S.Y.three
  chart := (Equiv.prodCongr (Equiv.refl _)
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => ℂ)).toEquiv).trans S.e
  center := S.origin
  baseDist y := by
    change dist (S.e (S.Y.p,0)) (S.e (y,0)) = dist S.Y.p y
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, S.metric]
    simp
  fiberDist y z w := by
    change dist (S.e (y,z.ofLp)) (S.e (y,w.ofLp)) = dist z w
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, S.metric, EuclideanSpace.dist_sq_eq]
    simp
  fiberDifferentiable f hf y := by
    have hh : MDifferentiable (𝕀 n) 𝓘(ℂ, ℂ) f := hf
    exact mdifferentiable_iff_differentiable.mp
      (hh.comp (S.hol.comp (mdifferentiable_const.prodMk mdifferentiable_id)))
  baseHolomorphic f hf z := by
    have hh : MDifferentiable (𝕀 n) 𝓘(ℂ, ℂ) f := hf
    exact hh.comp (S.hol.comp (mdifferentiable_id.prodMk mdifferentiable_const))
  zeroDimensional h := S.Y.point (by omega)

/-- The last chart has a holomorphic inverse on the entire cover. -/
theorem full_chart (S : Stage F n) :
    MDifferentiable (𝕀 n) (𝕀 n) (fullChart S.product) ∧
      HasHolomorphicSheets n (fullChart S.product) := by
  refine ⟨S.hol.comp (mdifferentiable_const.prodMk mdifferentiable_id),fun x => ?_⟩
  refine ⟨Prod.snd ∘ S.e.symm,S.inv.snd _,?_⟩
  exact Filter.Eventually.of_forall fun z => congrArg Prod.snd (S.e.symm_apply_apply (S.Y.p,z))

end Stage

/-- The external geometric theorem on a family of pointed manifolds.
The family may encode the geometric class on the universal cover and its
residual factors. Only a single complex line is supplied at each step. -/
def SplitsLine (P : ∀ m : ℕ, Factor m → Prop) : Prop :=
  ∀ m r : ℕ, m = r+1 → ∀ Y : Factor m, P m Y → Y.Extremal →
    ∃ T : LineSplit Y r, P r T.Z

theorem geometric_iteration {P : ∀ m : ℕ, Factor m → Prop} {F : Factor n}
    (hP : P n F) (split : SplitsLine P) (hd : 1 ≤ d)
    (h : N₂ n d + 1 ≤ Module.finrank ℂ (O n F.p d)) : Nonempty (Stage F n) := by
  suffices H : ∀ k ≤ n, ∃ S : Stage F k, P (n-k) S.Y by
    obtain ⟨S,_⟩ := H n le_rfl
    exact ⟨S⟩
  intro k hk
  induction k with
  | zero => exact ⟨Stage.initial F,hP⟩
  | succ k ih =>
    obtain ⟨S,hS⟩ := ih (by omega)
    have he : S.Y.Extremal :=
      S.product.hasExtremal_of_dim hk hd ((threshold_le hk hd).trans_lt h)
    obtain ⟨T,hT⟩ := split (n-k) (n-(k+1)) (by omega) S.Y hS he
    exact ⟨S.advance T,hT⟩

/-- Theorem 1.6 conditional on a one-line geometric splitting theorem
and the local and metric properties of the covering projection. The
residual order estimates and holomorphic final charts are proved above. -/
theorem first_rigidity_of_line_splitting
    {P : ∀ m : ℕ, Factor m → Prop} {F : Factor n}
    (hP : P n F) (split : SplitsLine P)
    {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X] {π : F.X → X}
    (hcov : IsCoveringMap π) (hπ : ∀ a b, dist (π a) (π b) ≤ dist a b)
    (hr : RealizesDistances π) (hh : MDifferentiable (𝕀 n) (𝕀 n) π)
    (hs : HasHolomorphicSheets n π) (hd : 1 ≤ d)
    (hdim : N₂ n d + 1 ≤ Module.finrank ℂ (O n (π F.p) d)) : FlatAt n (π F.p) := by
  have pull : ∀ f ∈ holomorphicAlgebra n (X := X), f ∘ π ∈ holomorphicAlgebra n := by
    intro f hf
    exact (show MDifferentiable (𝕀 n) 𝓘(ℂ, ℂ) f from hf).comp hh
  have hsur : Function.Surjective π := fun y => by
    obtain ⟨z,hz,_⟩ := hr F.p y
    exact ⟨z,hz⟩
  let : Module.Finite ℂ (O n F.p d) := (F.c.orderBound F.three).finite d
  have hB : N₂ n d + 1 ≤ Module.finrank ℂ (O n F.p d) :=
    hdim.trans (LinearMap.finrank_le_finrank_of_injective
      (pullback_injective _ _ π (π F.p) F.p d rfl (hπ F.p) pull hsur))
  obtain ⟨S⟩ := geometric_iteration hP split hd hB
  let C := S.product
  obtain ⟨he,hse⟩ := S.full_chart
  have htr (τ : (Fin n → ℂ) → (Fin n → ℂ)) (hc : Continuous τ)
      (h : (π ∘ fullChart C) ∘ τ = π ∘ fullChart C) : Differentiable ℂ τ := by
    apply mdifferentiable_iff_differentiable.mp
    apply holomorphic_lift (hs.comp hse he.continuous) hc
    rw [h]
    exact hh.comp he
  obtain ⟨E,hE,_,hC⟩ := flat_quotient hcov hπ hr pull hd C htr hdim
  refine ⟨E,hE,?_,?_⟩
  · simp_rw [hC]
    exact hh.comp he
  · let L := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)
    refine holomorphic_lift (hs.comp hse he.continuous) (L.continuous.comp E.symm.continuous) ?_
    have eq : (π ∘ fullChart C) ∘ (L ∘ E.symm) = id := by
      funext x
      change π (C.chart (C.y₀,E.symm x)) = x
      rw [← hC, E.apply_symm_apply]
    change MDifferentiable _ _ ((π ∘ fullChart C) ∘ (L ∘ E.symm))
    rw [eq]
    exact mdifferentiable_id

end KahlerRigidity
