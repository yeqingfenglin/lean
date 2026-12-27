import PDEWeak.RoughRegularity
import PDEWeak.RoughClassicalEntry

/-!
# Almost everywhere equation for the actual second derivative

This is a consequence of Theorem 1.2. The proof of that theorem uses
the weak matrix before the Lipschitz estimate. Here uniqueness identifies
the matrix with the pointwise second derivative, and a countable family
of affine charts gives the equation on the whole open ball.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open Filter Metric Set MeasureTheory TopologicalSpace InteriorCMA InteriorCMA.Density
open scoped ENNReal ComplexOrder MatrixOrder Matrix.Norms.Elementwise Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak
variable {n : ℕ} {o p : ComplexModel n} {u f : ComplexModel n → ℝ} {a α K m L : ℝ}
local notation "X" => ComplexModel n

/-- Identify the bounded weak matrix from the linearization on B_{3/2}.
The bound is uniform in the solution and its density. -/
theorem rough_classical_ellipticity (o : X) (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ u f : X → ℝ, BTSolution (interiorBall o) u f →
      GradientBound u (ball o 2) α K → IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M →
      ∀ᵐ z ∂volume.restrict (ball o (3/2)), (complexHessian u z).PosDef ∧
        (complexHessian u z).det = (f z : ℂ) ∧ (complexHessian u z).trace.re ≤ B ∧
        (m^n / B^(n-1)) • (1 : Herm n) ≤ complexHessian u z ∧
        complexHessian u z ≤ B • (1 : Herm n) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨B,hB,h⟩ := rough_sobolev_matrix o hn hα hα1 hK hm hL M
  refine ⟨B,hB,?_⟩
  intro u f hs grad hf hfloor hl hav
  obtain ⟨v,hv,he⟩ := potential_extension (alpha_positive hn hα) hK grad
  have grad' := gradient_congr isOpen_ball he grad
  have hs' := hs.congr_potential he
  obtain ⟨⟨U,hU⟩,_⟩ := h v f hv hs' grad' hf hfloor hl hav
  have hw := hs'.rough_local_sobolev hn hα hα1 hK hm hL grad' hf hfloor hl 2
  obtain ⟨hW,hi⟩ := hw.complex_entry (by norm_num : (3:ℝ)/2 < 2)
  let _ : IsFiniteMeasure (volume.restrict (ball o (3/2))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have heq := hW.unique hU.weak hi (hU.bounded.mono_exponent le_top)
  filter_upwards [heq,hU.ellipticity hm hfloor,ae_restrict_mem measurableSet_ball] with z hz hh hz'
  have hev : u =ᶠ[𝓝 z] v := by
    filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (by norm_num : (3:ℝ)/2 ≤ 2) hz')]
      with y hy using he hy
  rw [← complexPart_eq,hev.fderiv.fderiv_eq,complexPart_eq,hz]
  obtain ⟨hp,hd,_,ht,hlow,hup,_⟩ := hh
  refine ⟨hp,?_,ht,hlow,hup⟩
  exact Complex.ext hd (Complex.nonneg_iff.mp hp.posSemidef.det_nonneg).2.symm

private theorem equation_of_zoom (ha : 0 < a)
    (h : ∀ᵐ z ∂volume.restrict (ball (0:X) (3/2)),
      (complexHessian (zoom p a u) z).PosDef ∧
      (complexHessian (zoom p a u) z).det = (pull p a f z : ℂ)) :
    ∀ᵐ z ∂volume.restrict (ball p a), (complexHessian u z).PosDef ∧
      (complexHessian u z).det = (f z : ℂ) := by
  have hq : Measure.QuasiMeasurePreserving (fun y : X => a⁻¹ • (y-p)) volume volume :=
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ha.ne')).comp
      (measurePreserving_sub_right volume p).quasiMeasurePreserving
  apply (ae_restrict_iff' measurableSet_ball).mpr
  filter_upwards [hq.ae ((ae_restrict_iff' measurableSet_ball).mp h)] with z hz
  intro hmem
  have hl : a⁻¹ • (z-p) ∈ ball (0:X) (3/2) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le,
      ← dist_eq_norm, inv_mul_lt_iff₀ ha]
    linarith [mem_ball.mp hmem]
  have he := hz hl
  simpa only [hessian_zoom _ ha, pull, smul_inv_smul₀ ha.ne', add_sub_cancel] using he

/-- In the entire open ball the complex Hessian computed from the
Fréchet derivative is positive definite and has the prescribed
determinant almost everywhere. No bound on the density mean is needed. -/
theorem BTSolution.rough_hessian_identity (hs : BTSolution (interiorBall o) u f)
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L)
    (grad : GradientBound u (ball o 2) α K) (hf : IntegrableOn f (ball o 2) volume)
    (hfloor : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z)
    (hl : Lower o (root f) L) :
    ∀ᵐ z ∂volume.restrict (ball o 2), DifferentiableAt ℝ (fderiv ℝ u) z ∧
      IsSymmSndFDerivAt ℝ u z ∧ (complexHessian u z).PosDef ∧
      (complexHessian u z).det = (f z : ℂ) := by
  have hw := hs.rough_local_sobolev hn hα hα1 hK hm hL grad hf hfloor hl 2
  let r (x : X) := (2-dist x o)/4
  have hp (x : X) (hx : x ∈ ball o 2) : 0 < r x :=
    div_pos (sub_pos.mpr (mem_ball.mp hx)) (by norm_num)
  have hloc (x : X) (hx : x ∈ ball o 2) :
      ∀ᵐ z ∂volume.restrict (ball x (r x)), (complexHessian u z).PosDef ∧
        (complexHessian u z).det = (f z : ℂ) := by
    have ha := hp x hx
    have hz : x ∈ ball o (2-2*r x) := mem_ball.mpr (by unfold r; linarith [mem_ball.mp hx])
    have hmap : MapsTo (fun z => x + r x • z) (ball (0:X) 2) (ball o 2) :=
      fun _ hy => chart_inside hz (zoom_mem x ha hy)
    obtain ⟨hi,hm'⟩ := Rough.chart_data ha hmap hf hfloor
    obtain ⟨_,_,h⟩ := rough_classical_ellipticity (0:X) hn hα hα1
      (by positivity : 0 < (r x)^(-(1-α))*K) hm (by positivity : 0 ≤ (r x)^2*L)
      (⨍ z in ball (0:X) 2, root (pull x (r x) f) z)
    apply equation_of_zoom ha
    filter_upwards [h _ _ (hs.zoom ha hmap) (grad.chart ha hz) hi hm'
      (Rough.lower_chart ha hmap hl) le_rfl] with y hy
    exact ⟨hy.1,hy.2.1⟩
  obtain ⟨t,ht,hc,hsu⟩ := countable_cover_nhdsWithin
    (s := ball o 2) (f := fun x => ball x (r x))
    (fun x hx => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hp x hx)))
  have he : ∀ᵐ z ∂volume.restrict (ball o 2), (complexHessian u z).PosDef ∧
      (complexHessian u z).det = (f z : ℂ) := by
    apply ae_restrict_of_ae_restrict_of_subset hsu
    exact (ae_restrict_biUnion_iff _ hc _).mpr (fun x hx => hloc x (ht hx))
  filter_upwards [hw.ae_hessian,he,ae_restrict_mem measurableSet_ball] with z hd hz hz'
  refine ⟨hd,?_,hz⟩
  exact second_derivative_symmetric_of_eventually
    (by filter_upwards [isOpen_ball.mem_nhds hz'] with x hx using (grad.diff x hx).hasFDerivAt)
    hd.hasFDerivAt

/-- The full estimate, the Lipschitz bound on the first derivative and
the a.e. equation, all for the canonical measure formulation. -/
theorem interior_c11_with_equation {U : ℝ} (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1) (hU : 0 ≤ U)
    (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : X) (u f : X → ℝ)
      (hu : ContDiffOn ℝ 1 u (ball o 2))
      (hp : PshLines.PlurisubharmonicOn (fun z => (u z : EReal)) (ball o 2)),
      c1HolderNorm u (ball o 2) α ≤ ENNReal.ofReal U →
      HasDeterminantDensity
        (locally_bounded_psh (Ω := interiorBall o) hu.continuousOn hp) f →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M →
      ContDiffOn ℝ 1 u (ball o 1) ∧ c1HolderNorm u (ball o 1) 1 ≤ ENNReal.ofReal C ∧
      LipschitzOnWith (Real.toNNReal C) (fderiv ℝ u) (ball o 1) ∧
      ∀ᵐ z ∂volume.restrict (ball o 2), DifferentiableAt ℝ (fderiv ℝ u) z ∧
        IsSymmSndFDerivAt ℝ u z ∧ (complexHessian u z).PosDef ∧
        (complexHessian u z).det = (f z : ℂ) ∧
        (z ∈ ball o 1 → ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ C) := by
  obtain ⟨C,hC,h⟩ := interior_c11_theorem_1_2 hn hα hα1 hU hm hL M
  refine ⟨C,hC,?_⟩
  intro o u f hu hp hsize he hf hfloor hl hav
  obtain ⟨hd,hb⟩ := h o u f hu hp hsize he hf hfloor hl hav
  have ht : holderSeminormOn (fderiv ℝ u) (ball o 1) 1 ≤ ENNReal.ofReal C :=
    (le_add_left le_rfl).trans hb
  have hLip : LipschitzOnWith C.toNNReal (fderiv ℝ u) (ball o 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,Real.coe_toNNReal _ hC.le]
    have h' := (holderSeminormOn_le_iff zero_le_one hC.le).mp ht y hy x hx
    rwa [Real.rpow_one] at h'
  have hs := (btSolution_iff_determinant_density _ hf).mpr he
  have grad := (Rough.from_norm (alpha_positive hn hα) hU hu hsize).2
  refine ⟨hd,hb,hLip,?_⟩
  filter_upwards [hs.rough_hessian_identity hn hα hα1 (by positivity) hm hL grad hf hfloor hl]
    with z hz
  refine ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,fun hmem => ?_⟩
  simpa only [Real.coe_toNNReal _ hC.le] using
    norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hmem) hLip

end PDEWeak
