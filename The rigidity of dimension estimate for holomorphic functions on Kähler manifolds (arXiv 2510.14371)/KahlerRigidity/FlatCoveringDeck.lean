import KahlerRigidity.FlatCoveringAffine
import KahlerRigidity.FlatCover
import KahlerRigidity.Dichotomy

/-!
# Theorem 3.3 for a complete flat Kähler metric

At a collision of exponential coordinates the pullbacks of all functions
of growth at most `d` are invariant under a fixed-point-free affine map.
The polynomial dimension bound of Theorem 3.3 rules this out. Minimizing
geodesics then identify the distances between arbitrary pairs of points.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter PoincareMT PoincareMT.RiemannianMetric MvPolynomial
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace KahlerRigidity.Liu.ParallelComplexStructure.FlatParametrization

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {K : ParallelComplexStructure D}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => EuclideanSpace ℂ (Fin n)
local notation "C" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)

omit [ChartedSpace (Fin n → ℂ) X] in
/-- A minimizing geodesic determines a preimage of minimal norm. -/
private theorem exponential_distances (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (q : X) (L : V ≃L[ℝ] E)
    (hL : ∀ v w : V, g.inner q (L v) (L w) = inner ℝ v w) :
    let F := g.globalExponential hc q ∘ L
    (∀ z, dist q (F z) ≤ ‖z‖) ∧ ∀ y, ∃ z, F z = y ∧ ‖z‖ = dist q y := by
  intro F
  have hnorm (z : V) : g.tangentNorm q (L z) = ‖z‖ := by
    unfold tangentNorm
    rw [hL, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  constructor
  · intro z
    have h := g.edist_globalGeodesic_le_tangentNorm hc q (L z)
      (s := 0) (t := 1) (by simp) (by simp)
    rw [(g.globalGeodesic_spec hc q (L z)).2.1, hnorm] at h
    have he : g.edist q (F z) ≤ ENNReal.ofReal ‖z‖ := by
      simpa only [F, Function.comp_apply, globalExponential, zero_sub, abs_neg, abs_one,
        one_mul] using h
    rw [hd]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))
  · intro y
    obtain ⟨ε, hε, γ, hγ, h₀, h₁, hmin⟩ :=
      g.exists_minimizing_geodesic_of_metricComplete hc q y
    have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
    have hv := (hγ.hasDerivAt_chart_at h0 q
      (by simpa only [h₀] using mem_extChartAt_source q)).1
    have hseg : g.IsGeodesicOn γ (Icc (0 : ℝ) 1) := by
      intro t ht
      exact hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hparam : ∃ v : E,
        g.globalExponential hc q v = y ∧ g.tangentNorm q v = dist q y := by
      refine ⟨_, (g.globalExponential_eq_endpoint hc q _ hseg h₀ hv).trans h₁, ?_⟩
      rw [hd, ← hγ.initial_tangentNorm_eq_of_edist_segment hε h₀ hv hmin]
      exact (ENNReal.toReal_ofReal (show 0 ≤ g.tangentNorm q _ from Real.sqrt_nonneg _)).symm
    obtain ⟨v,he,hn⟩ := hparam
    refine ⟨L.symm v, ?_, ?_⟩
    · simpa only [F, Function.comp_apply, L.apply_symm_apply] using he
    · rw [← hnorm, L.apply_symm_apply, hn]

variable {hc : MetricComplete g} {p : X} (P : K.FlatParametrization n hc p)
  (hd : ∀ x y, dist x y = (g.edist x y).toReal)

include hd

/-- Every point has a lift realizing the distance from a prescribed lift of the base. -/
theorem distance_lifting (a : V) :
    (∀ b, dist (P.F a) (P.F b) ≤ dist a b) ∧
    ∀ y, ∃ b, P.F b = y ∧ dist a b = dist (P.F a) y := by
  obtain ⟨hu,hl⟩ := exponential_distances hc hd (P.F a) (P.A a) (P.isom a)
  constructor
  · intro b
    have h := hu (b-a)
    rw [Function.comp_apply, ← P.recenter, add_sub_cancel, ← dist_eq_norm, dist_comm b] at h
    exact h
  · intro y
    obtain ⟨z,hz,h⟩ := hl y
    refine ⟨a+z,(P.recenter a z).trans hz,?_⟩
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, h]

/-- The exponential coordinates have singleton fibres at the third threshold. -/
theorem injective (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) : Function.Injective P.F := by
  let L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm
  let projF := P.F ∘ L
  have hprojF : MDifferentiable Iₙ Iₙ projF :=
    P.hol.comp (mdifferentiable_iff_differentiable.mpr L.differentiable)
  have hlF : LipschitzWith 1 P.F := LipschitzWith.of_dist_le_mul fun a b => by
    simpa using (P.distance_lifting hd a).1 b
  have hl := hlF.comp L.lipschitz
  have hs : Function.Surjective projF := by
    intro y
    obtain ⟨z,hz,_⟩ := (P.distance_lifting hd 0).2 y
    exact ⟨L.symm z,by simp [projF,hz]⟩
  let W := O n p d
  have hgr : ∀ f ∈ W, HasGrowth (projF 0) d f := by
    have h0 : projF 0 = p := by simp [projF,P.base]
    rw [h0]
    exact fun _ h => h.2
  have ha : ∀ f ∈ W, AnalyticOnNhd ℂ (f ∘ projF) Set.univ := by
    intro f h
    have h₁ : MDifferentiable Iₙ 𝓘(ℂ, ℂ) f := h.1
    exact analytic_of_differentiable_growth (mdifferentiable_iff_differentiable.mp (h₁.comp hprojF))
      (growth_under_lipschitz (hgr _ h) hl)
  choose R hdeg he using fun f : W =>
    polynomial_of_growth (ha f.val f.property) (growth_under_lipschitz (hgr _ f.property) hl)
  let F : W →ₗ[ℂ] MvPolynomial (Fin n) ℂ := {
    toFun := R
    map_add' := by
      intro a b
      apply MvPolynomial.funext
      intro z
      rw [map_add, he, he, he]
      rfl
    map_smul' := by
      intro c a
      apply MvPolynomial.funext
      intro z
      rw [smul_eq_C_mul, map_mul, eval_C, he, he]
      rfl }
  have hi : Function.Injective F := by
    intro f g h
    apply Subtype.ext
    funext y
    obtain ⟨x,rfl⟩ := hs y
    exact (he f x).symm.trans ((congrArg (eval x) h).trans (he g x))
  intro a b hab
  by_contra hne
  obtain ⟨B,c,hfree,hinv⟩ := P.affine_of_collision hab hne
  let A : C →ₗ[ℂ] C := L.symm.toLinearEquiv.toLinearMap.comp
    (B.comp L.toLinearEquiv.toLinearMap)
  have hA (z : C) : L (A z + L.symm c) = B (L z) + c := by
    change L (L.symm (B (L z)) + L.symm c) = _
    rw [map_add, L.apply_symm_apply, L.apply_symm_apply]
  have hf (z : C) : A z + L.symm c ≠ z := by
    intro h
    exact hfree (L z) ((hA z).symm.trans (congrArg L h))
  have hb' : ∀ f ∈ F.range, f.totalDegree ≤ d := by
    rintro _ ⟨f,rfl⟩
    exact hdeg f
  have hv : ∀ f ∈ F.range, ∀ z, eval (A z + L.symm c) f = eval z f := by
    rintro _ ⟨f,rfl⟩ z
    change eval (A z + L.symm c) (R f) = eval z (R f)
    rw [he, he]
    exact congrArg f.val ((congrArg P.F (hA z)).trans (hinv (L z)))
  have h := affine_deck_bound hpos F.range hb' A (L.symm c) hf hv
  rw [LinearMap.finrank_range_of_inj hi,Fintype.card_fin] at h
  have heq : (n+d).choose d = (n+d-1).choose (d-1) + (n+d-1).choose d := by
    simpa only [Nat.sub_add_cancel hpos,show n+d-1+1=n+d by omega]
      using Nat.choose_succ_succ' (n+d-1) (d-1)
  unfold N₃ at hsize
  rw [show n-1+d=n+d-1 by omega] at hsize
  unfold W at h
  omega

/-- The resulting isometry is represented by the original exponential coordinates. -/
theorem isometry (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ e : V ≃ᵢ X, ⇑e = P.F := by
  have hi := P.injective hd hn hpos hsize
  have hs : Function.Surjective P.F := by
    intro y
    obtain ⟨z,hz,_⟩ := (P.distance_lifting hd 0).2 y
    exact ⟨z,hz⟩
  refine ⟨⟨Equiv.ofBijective P.F ⟨hi,hs⟩, Isometry.of_dist_eq ?_⟩,rfl⟩
  intro a b
  obtain ⟨z,hz,he⟩ := (P.distance_lifting hd a).2 (P.F b)
  rw [hi hz] at he
  exact he.symm

end KahlerRigidity.Liu.ParallelComplexStructure.FlatParametrization
