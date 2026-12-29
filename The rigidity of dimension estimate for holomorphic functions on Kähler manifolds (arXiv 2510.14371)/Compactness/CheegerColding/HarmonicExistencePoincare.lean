import PoincareLib.Geometry.Manifold.MFDeriv.Zero
import PoincareLib.Geometry.Riemannian.Metric.Gradient
import PoincareLib.Geometry.Riemannian.Coordinates.Harmonic.WeakDirichlet
import PoincareLib.Geometry.Riemannian.Heat.Dirichlet.Compactness.Basic
import PoincareLib.Geometry.Riemannian.Heat.Dirichlet.Inclusion
import PoincareLib.Geometry.Riemannian.Heat.Dirichlet.Support
import PoincareLib.Geometry.Riemannian.Elliptic.Dirichlet.InteriorRegularity

/-!
# Dirichlet Poincaré inequality on relatively compact domains

The inclusion from the zero boundary energy space to L² is compact. Equality
of norms would give a weak harmonic function on the whole manifold by zero
extension. Interior regularity, zero gradient energy and connectedness then
force this extension to vanish on the whole manifold.
-/

noncomputable section

open Set
open scoped InnerProductSpace

namespace CheegerColding

set_option autoImplicit false

section Contractions

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A vector attaining equality for a contraction solves the corresponding
weak equation, including against vectors outside the subspace it came from. -/
private theorem inner_eq_of_norm_eq
    (T : H →L[ℝ] F) (A : F →L[ℝ] H)
    (hA : ∀ y, ‖A y‖ ≤ ‖y‖) (hadj : ∀ y x, ⟪A y, x⟫_ℝ = ⟪y, T x⟫_ℝ)
    (u : H) (hu : ‖T u‖ = ‖u‖) (v : H) :
    ⟪u, v⟫_ℝ = ⟪T u, T v⟫_ℝ := by
  have hsq : ‖A (T u) - u‖ ^ 2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq_real, hadj, real_inner_self_eq_norm_sq, hu]
    linarith [pow_le_pow_left₀ (norm_nonneg _) ((hA (T u)).trans_eq hu) 2]
  have he := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  exact (congrArg (fun w => ⟪w, v⟫_ℝ) he.symm).trans (hadj (T u) v)

/-- The compact image of the unit ball stays uniformly away from the unit
sphere if equality is impossible on nonzero vectors. With an adjoint, this
follows by maximizing the norm on the *closure* of the image. -/
private theorem compact_contraction_gap
    (T : H →L[ℝ] F) (A : F →L[ℝ] H) (hc : IsCompactOperator T)
    (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (hA : ∀ y, ‖A y‖ ≤ ‖y‖)
    (hadj : ∀ y x, ⟪A y, x⟫_ℝ = ⟪y, T x⟫_ℝ)
    (hker : ∀ x, ‖T x‖ = ‖x‖ → T x = 0) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ x, ‖T x‖ ^ 2 ≤ P * (‖x‖ ^ 2 - ‖T x‖ ^ 2) := by
  let K := closure (T '' Metric.closedBall 0 1)
  have hK : IsCompact K :=
    hc.isCompact_closure_image_closedBall (f := T.toLinearMap) 1
  have hne : K.Nonempty := ⟨T 0, subset_closure ⟨0, by simp, rfl⟩⟩
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hKA : K ⊆ {z : F | ‖z‖ ^ 2 ≤ ‖A z‖} := by
    apply closure_minimal _ (isClosed_le (continuous_norm.pow 2) A.continuous.norm)
    rintro _ ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    change ‖T x‖ ^ 2 ≤ ‖A (T x)‖
    rw [← real_inner_self_eq_norm_sq, ← hadj]
    exact (real_inner_le_norm _ _).trans <|
      mul_le_of_le_one_right (norm_nonneg _) hx'
  have hs : ‖y‖ ^ 2 ≤ ‖A y‖ := hKA hy
  have hlt : ‖y‖ < 1 := by
    have hle := hA y
    by_contra! hge
    have he : ‖y‖ = 1 := by nlinarith
    have heA : ‖A y‖ = 1 := by rw [he] at hs hle; linarith
    have hi : ‖A y‖ ^ 2 ≤ ‖y‖ * ‖T (A y)‖ := by
      rw [← real_inner_self_eq_norm_sq, hadj]
      exact real_inner_le_norm _ _
    rw [heA, he] at hi
    have heT : ‖T (A y)‖ = ‖A y‖ := le_antisymm (hT _) (by linarith)
    rw [hker _ heT, norm_zero] at heT
    linarith
  have hp : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  refine ⟨(1 - ‖y‖ ^ 2)⁻¹, (inv_pos.mpr hp).le, ?_⟩
  intro x
  have hTx : ‖T x‖ ≤ ‖y‖ * ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have hb : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hi : ‖T (‖x‖⁻¹ • x)‖ ≤ ‖y‖ := hmax (subset_closure ⟨_, hb, rfl⟩)
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_le_iff₀ (norm_pos_iff.mpr hx), mul_comm] at hi
    exact hi
  rw [le_inv_mul_iff₀ hp]
  have hsx := pow_le_pow_left₀ (norm_nonneg _) hTx 2
  rw [mul_pow] at hsx
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hT x) 2
  linarith [mul_le_mul_of_nonneg_left h1 hp.le]

end Contractions


open MeasureTheory PoincareMT PoincareMT.LeviCivitaData.Dirichlet
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X] {g : RiemannianMetric n X}

omit [ConnectedSpace X] in
private theorem norm_resolvent_apply_le (D : LeviCivitaData g) (Ω : Set X)
    (f : Lp ℝ 2 g.volumeMeasure) : ‖resolvent D Ω f‖ ≤ ‖f‖ := by
  exact ((resolvent D Ω).le_opNorm f).trans <|
    mul_le_of_le_one_left (norm_nonneg _) norm_resolvent_le

/-- A smooth global harmonic representative supported in a proper compact
set must vanish, by Green's identity and connectedness. -/
private theorem zero_of_harmonic_ae_zero_outside
    (D : LeviCivitaData g) [g.volumeMeasure.IsOpenPosMeasure]
    {K : Set X} (hK : IsCompact K) (hpr : Kᶜ.Nonempty)
    {U : X → ℝ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ U)
    (hh : ∀ x, D.laplacian U x = 0)
    (hout : ∀ᵐ x ∂g.volumeMeasure, x ∉ K → U x = 0) : U = 0 := by
  have he : EqOn U 0 Kᶜ := by
    apply Measure.eqOn_open_of_ae_eq (μ := g.volumeMeasure) _
      hK.isClosed.isOpen_compl hs.continuous.continuousOn continuousOn_const
    exact (ae_restrict_iff' hK.isClosed.measurableSet.compl).mpr hout
  have hc : HasCompactSupport U := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    by_contra hx'
    exact hx (he hx')
  have hzero : (∫ x, g.inner x (D.gradient U x) (D.gradient U x) ∂g.volumeMeasure) = 0 := by
    simpa only [hh, mul_zero, integral_zero, eq_neg_iff_add_eq_zero, zero_add] using
      D.integral_mul_laplacian hs hs hc
  have hgrad (x : X) : D.gradient U x = 0 := by
    by_contra hx
    have hp := integral_pos_of_integrable_nonneg_nonzero (μ := g.volumeMeasure)
      (D.continuous_inner_gradient hs hs) (D.integrable_inner_gradient hs hs hc)
      (fun y => by
        change 0 ≤ g.inner y (D.gradient U y) (D.gradient U y)
        by_cases hy : D.gradient U y = 0
        · simp [hy]
        · exact (g.pos y _ hy).le)
      (x := x) (g.pos x _ hx).ne'
    exact hp.ne' hzero
  obtain ⟨p, hp⟩ := hpr
  funext x
  exact (PoincareMT.eq_of_mfderiv_eq_zero (hs.mdifferentiable (by simp))
    (fun y => (g.gradient_eq_zero_iff_mfderiv_eq_zero U y).mp (hgrad y)) x p).trans (he hp)


omit [ConnectedSpace X] in
private theorem exists_test_poincare_of_compact_inclusion
    (D : LeviCivitaData g) {Ω : Set X} (hcompact : IsCompactOperator (toL2 D Ω))
    (hker : ∀ u : H1Zero D Ω, ‖toL2 D Ω u‖ = ‖u‖ → toL2 D Ω u = 0) :
    ∃ P : ℝ, 0 ≤ P ∧ HasTestPoincare D Ω P := by
  obtain ⟨P, hP, hbound⟩ := compact_contraction_gap (toL2 D Ω) (resolvent D Ω)
    hcompact norm_toL2_le (norm_resolvent_apply_le D Ω) resolvent_inner hker
  refine ⟨P, hP, ?_⟩
  intro f
  have hb := hbound (f : H1Zero D Ω)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← gradientEnergy_apply, gradientEnergy_coe, real_inner_self_eq_norm_sq, toL2_coe] at hb
  exact hb


/-- Every relatively compact open set whose closure misses a point admits
a Dirichlet Poincaré constant. No boundary regularity is needed. -/
theorem exists_test_poincare (D : LeviCivitaData g) (hn : 0 < n)
    {Ω : Set X} (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hpr : (closure Ω)ᶜ.Nonempty) :
    ∃ P : ℝ, 0 ≤ P ∧ HasTestPoincare D Ω P := by
  refine exists_test_poincare_of_compact_inclusion D
    (isCompactOperator_toL2 D Ω hn hΩ hc) ?_
  intro u hu
  let v : H1Zero D univ := inclusion (subset_univ Ω) u
  have hv : ‖toL2 D univ v‖ = ‖v‖ := by
    simpa only [v, toL2_inclusion, norm_inclusion] using hu
  have hweak (w : H1Zero D univ) :
      ⟪v, w⟫_ℝ = (1 + (0 : ℝ)) * ⟪toL2 D univ v, toL2 D univ w⟫_ℝ := by
    rw [add_zero, one_mul]
    exact inner_eq_of_norm_eq (toL2 D univ) (resolvent D univ)
      (norm_resolvent_apply_le D univ) resolvent_inner v hv w
  obtain ⟨U, hs, hae, hh⟩ :=
    exists_smooth_eigenfunction_representative D hn isOpen_univ v 0 hweak
  have hae' : U =ᵐ[g.volumeMeasure] (toL2 D Ω u : X → ℝ) := by
    simpa only [Measure.restrict_univ, v, toL2_inclusion] using hae
  have hout : ∀ᵐ x ∂g.volumeMeasure, x ∉ closure Ω → U x = 0 := by
    filter_upwards [hae', toL2_ae_zero_outside hΩ.measurableSet u] with x hx hx'
    exact fun h => hx.trans (hx' (fun hmem => h (subset_closure hmem)))
  let : g.volumeMeasure.IsOpenPosMeasure := volumeMeasure_isOpenPosMeasure
  have hzero : U = 0 := zero_of_harmonic_ae_zero_outside D hc hpr
    (contMDiffOn_univ.mp hs) (fun x => by simpa using hh x (mem_univ x)) hout
  exact Lp.eq_zero_iff_ae_eq_zero.mpr (hzero ▸ hae'.symm)

end CheegerColding
