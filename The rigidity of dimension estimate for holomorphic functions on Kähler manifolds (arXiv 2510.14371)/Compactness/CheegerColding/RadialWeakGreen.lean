import CheegerColding.RadialWeakIntegral
import CheegerColding.HarmonicHessian
import PoincareLib.Geometry.Riemannian.ScalarOperators.Gradient.Lipschitz
import PoincareLib.Geometry.Riemannian.ScalarOperators.Composition

/-!
# Green identities for distance-dependent tests

Only the second factor of Green's identity is required to have compact
support. The distance factor is locally Lipschitz in manifold coordinates.
This permits direct use of the actual differential almost everywhere.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

open scoped NNReal
open GradientEstimate

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A smooth observable in a chart has a smooth coordinate representative. -/
theorem smooth_in_chart {u : X → ℝ} (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u)
    (a : X) :
    let e := chartAt (EuclideanSpace ℝ (Fin (m+1))) a
    ContDiffAt ℝ 1 (u ∘ e.symm) (e a) := by
  let e := chartAt (EuclideanSpace ℝ (Fin (m+1))) a
  have h : ContMDiffAt (𝓡 (m+1)) (𝓡 (m+1)) ∞ e.symm (e a) :=
    contMDiffOn_chart_symm.contMDiffAt
      (e.open_target.mem_nhds (e.map_source (mem_chart_source _ a)))
  exact (((hu _).comp _ h).contDiffAt).of_le (by norm_num)

/-- A function depending smoothly on the point and a distance satisfies
the weak Green identity with any compactly supported smooth function. -/
theorem green_distance_test (D : LeviCivitaData g) (p : X) {φ : X → ℝ}
    (hφ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (F : X → ℝ → ℝ) (hf : Continuous (fun x => F x (g.edist p x).toReal))
    (hsm : ∀ a : X, let e := chartAt (EuclideanSpace ℝ (Fin (m+1))) a
      ∀ r : ℝ, ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin (m+1)) × ℝ =>
        F (e.symm z.1) z.2) (e a, r)) :
    let f := fun x => F x (g.edist p x).toReal
    Integrable (fun x => mvfderiv (𝓡 (m+1)) f x (D.gradient φ x)) g.volumeMeasure ∧
      (∫ x, f x * D.laplacian φ x ∂g.volumeMeasure) =
        -∫ x, mvfderiv (𝓡 (m+1)) f x (D.gradient φ x) ∂g.volumeMeasure := by
  obtain ⟨K⟩ := g.nonempty_compactExhaustion
  let : SigmaCompactSpace X :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨K, K.isCompact, K.iUnion_eq⟩
  apply D.integral_mul_laplacian_of_locally_lipschitz hf _ hφ hc
  intro a
  let e := chartAt (EuclideanSpace ℝ (Fin (m+1))) a
  let d := fun x => (g.edist p x).toReal
  let i := fun z => (z, d (e.symm z))
  obtain ⟨U,hU,ha,hs,L,hl⟩ := g.exists_lipschitz_coordinate_nhds_of_distance_lipschitz
    (g.abs_toReal_edist_sub_le p) a
  have hli : LipschitzOnWith (max 1 L) i U := LipschitzWith.id.lipschitzOnWith.prodMk hl
  obtain ⟨B,T,hT,hB⟩ := (hsm a (d (e.symm (e a)))).exists_lipschitzOnWith
  have hn : U ∩ i ⁻¹' T ∈ 𝓝 (e a) :=
    inter_mem (hU.mem_nhds ha) ((hli.continuousOn.continuousAt (hU.mem_nhds ha)) hT)
  obtain ⟨V,hV,ho,hmem⟩ := mem_nhds_iff.mp hn
  refine ⟨V,ho,hmem,fun _ hx => hs (hV hx).1, B * max 1 L, ?_⟩
  exact hB.comp (hli.mono (fun _ hx => (hV hx).1)) (fun _ hx => (hV hx).2)

/-- The radial pairing has pointwise size bounded by the gradient norm
at almost every point, including manifolds with a cut locus. -/
theorem ae_radialPair_le (D : LeviCivitaData g) (p : X) :
    ∀ᵐ x ∂g.volumeMeasure, ∀ u : X → ℝ, |radialPair D p u x| ≤
      g.tangentNorm x (D.gradient u x) := by
  filter_upwards [g.ae_mDifferentiableAt_distance p] with x hx u
  have h₁ := D.gradient_norm_le_of_distance_lipschitz (show (0:ℝ) ≤ 1 by norm_num)
    (fun x y => by simpa only [one_mul] using g.abs_toReal_edist_sub_le p x y) hx
  exact (D.abs_mvfderiv_le_gradient_norm _ x (D.gradient u x)).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) h₁)

theorem green_harmonic_height (D : LeviCivitaData g) (p : X) (c : ℝ)
    {u χ : X → ℝ}
    (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u) (hc : HasCompactSupport u)
    (hχ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ χ)
    (hh : ∀ x ∈ tsupport χ, D.laplacian u x = 0) :
    let F := fun x => χ x * (energy D u x + radialPair D p u x) +
      (u x + (g.edist p x).toReal - c) * g.inner x (D.gradient χ x) (D.gradient u x)
    Integrable F g.volumeMeasure ∧ (∫ x, F x ∂g.volumeMeasure) = 0 := by
  let d (x : X) := (g.edist p x).toReal
  let f := fun x => χ x * (u x + d x - c)
  obtain ⟨hi,he⟩ := green_distance_test D p hu hc (fun x r => χ x * (u x + r - c))
    (hχ.continuous.mul ((hu.continuous.add (g.continuous_toReal_edist p)).sub continuous_const))
    (by
      intro a e r
      have h1 := smooth_in_chart hu a
      have h2 := smooth_in_chart hχ a
      exact (h2.comp (e a,r) contDiffAt_fst).mul
        (((h1.comp (e a,r) contDiffAt_fst).add contDiffAt_snd).sub contDiffAt_const))
  have hz : (fun x => f x * D.laplacian u x) = fun _ => (0:ℝ) := by
    ext x
    by_cases hx : x ∈ tsupport χ
    · simp [hh x hx]
    · simp [f, image_eq_zero_of_notMem_tsupport hx]
  rw [hz,integral_zero,eq_neg_iff_add_eq_zero,zero_add] at he
  have ha : (fun x => mvfderiv (𝓡 (m+1)) f x (D.gradient u x)) =ᵐ[g.volumeMeasure]
      fun x => χ x * (energy D u x + radialPair D p u x) +
        (u x + d x - c) * g.inner x (D.gradient χ x) (D.gradient u x) := by
    filter_upwards [g.ae_mDifferentiableAt_distance p] with x hx
    have hd : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) d x := hx
    have hdu := (hu x).mdifferentiableAt (by simp)
    have hdχ := (hχ x).mdifferentiableAt (by simp)
    have ha' : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) (fun x => u x + d x) x := hdu.add hd
    have hb' : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) (fun x => u x + d x - c) x :=
      ha'.sub mdifferentiableAt_const
    dsimp only [f, energy, radialPair]
    rw [mvfderiv_fun_mul hdχ hb',
        mvfderiv_fun_sub ha' (mdifferentiableAt_const (c := c)),
        mvfderiv_fun_add hdu hd, mvfderiv_const]
    simp only [sub_zero, add_apply, smul_apply,
      smul_eq_mul, D.inner_gradient, d]
  exact ⟨hi.congr ha,(integral_congr_ae ha.symm).trans he⟩

end CheegerColding
