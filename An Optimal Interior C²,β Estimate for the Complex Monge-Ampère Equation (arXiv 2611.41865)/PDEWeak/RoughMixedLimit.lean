import PDEWeak.RoughMixedCorrection
import PDEWeak.RoughMixedSphere
import PDEWeak.RoughMixedEllipsoid

/-!
# Passage to bounded measurable roots

For a smooth approximation h of g, solve with density (hⁿ - gⁿ)₊.
Adding the solution gives a subsolution for hⁿ by superadditivity.
Testing the infinitesimal ellipsoid estimate and integrating the
second differences against a smooth function gives the unaveraged
mixed trace inequality.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter MeasureTheory Metric Set TopologicalSpace InteriorCMA Laplacian
open scoped Topology ComplexOrder ContDiff
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak.RoughMixed
variable {n : ℕ}
local notation "X" => ComplexModel n
variable {Ω : Opens (ComplexModel n)} {o : ComplexModel n}
  {u f g : ComplexModel n → ℝ} {B : ℝ}

theorem perturbations (hn : 2 ≤ n) (ho : Ω ≤ interiorBall o)
    (hu : BTSolution Ω u f) (hg : Measurable g) (hb : ∀ x, g x ∈ Icc 0 B)
    (hle : ∀ᵐ x ∂volume.restrict (Ω : Set X), g x ^ n ≤ f x) :
    ∃ h w : ℕ → X → ℝ, (∀ j, Continuous (h j)) ∧ (∀ j x, h j x ∈ Icc 0 (B+1)) ∧
      (∀ᵐ x ∂volume, Tendsto (fun j => h j x) atTop (𝓝 (g x))) ∧
      (∀ j, Continuous (w j)) ∧ TendstoUniformlyOn w 0 atTop (ball o 2) ∧
      ∀ j, Subsolution Ω (fun x => u x + w j x) (fun x => h j x ^ n) := by
  obtain ⟨h,hh,hb',hl⟩ := smooth_approx hg hb
  let d (j : ℕ) (x : X) := max 0 (h j x ^ n - g x ^ n)
  have hd (j : ℕ) : Measurable (d j) :=
    measurable_const.max (((hh j).continuous.measurable.pow_const n).sub (hg.pow_const n))
  have hB := (hb 0).1.trans (hb 0).2
  have hdb (j : ℕ) (x : X) : d j x ∈ Icc 0 ((B+1)^n) :=
    ⟨le_max_left _ _,max_le (by positivity)
      ((sub_le_self _ (pow_nonneg (hb x).1 n)).trans
        (pow_le_pow_left₀ (hb' j x).1.le (hb' j x).2 _))⟩
  have hdl : ∀ᵐ x ∂volume, Tendsto (fun j => d j x) atTop (𝓝 0) := by
    filter_upwards [hl] with x hx
    simpa only [d,sub_self,max_self] using
      (tendsto_const_nhds (x := (0:ℝ))).max ((hx.pow n).sub (tendsto_const_nhds (x := g x ^ n)))
  obtain ⟨w,hw,hs,hwl⟩ := correction hn o hd hdb hdl
  refine ⟨h,w,fun j => (hh j).continuous,fun j x => ⟨(hb' j x).1.le,(hb' j x).2⟩,
    hl,hw,hwl,?_⟩
  intro j
  apply corrected (by omega) hu ((hs j).restrict ho)
  filter_upwards [hle] with x hx
  have hl' : h j x ^ n - g x ^ n ≤ d j x := le_max_right _ _
  linarith

/-- The distributional trace inequality for a continuous lower bound.
The error in the comparison is fixed until after the ellipsoid shrinks. -/
theorem Subsolution.distribution [NeZero n]
    (h : Subsolution Ω u (fun z => g z ^ n))
    (hu : Continuous u) (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z)
    {M : Herm n} (hM : M.PosDef) (hdet : M.det = 1)
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set X)) (hnn : ∀ z, 0 ≤ φ z) :
    (n:ℝ) * (∫ z, g z * φ z) ≤ ∫ z, u z * (M * complexHessian φ z).trace.re := by
  obtain ⟨A,hA⟩ := mixed_coordinates M hM
  have hlim := ellipsoid_limit hu hφ hc hM A hA
  have hpos : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [mul_comm (n:ℝ), ← le_div_iff₀ hpos]
  have hl : Tendsto (fun ε : ℝ => (∫ z, g z * φ z) - ε * ∫ z, φ z)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ z, g z * φ z)) := by
    have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := ∫ z, g z * φ z)).sub (hε.mul_const (∫ z, φ z))
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hi := hφ.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  have hig : Integrable (fun z => g z * φ z) volume :=
    (hg.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  rw [← integral_const_mul, ← integral_sub hig (hi.const_mul ε)]
  apply ge_of_tendsto hlim
  filter_upwards [h.ellipsoid_lower hu hg hg0 hM hdet A hA hc hs hε] with t ht
  apply integral_mono (hig.sub (hi.const_mul ε)) (ellipsoid_integrable hu hφ.continuous hc A t)
  intro z
  change g z * φ z - ε * φ z ≤ _
  rw [← sub_mul]
  by_cases hz : z ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_right (ht z hz) (hnn z)
  simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero, le_refl]

end PDEWeak.RoughMixed
