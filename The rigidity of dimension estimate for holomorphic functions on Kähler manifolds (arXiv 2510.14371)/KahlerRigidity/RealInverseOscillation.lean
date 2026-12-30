import KahlerRigidity.RealInverseComparison
import KahlerRigidity.RealInverseBarrier
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Oscillation of the inverse chart

A direction of unit norm selects a holomorphic disc in the target.
Along its inverse image the two strictly convex perturbations of a
linear functional satisfy comparison, so their harmonic approximants
control the inverse chart on a smaller ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Metric
open scoped Topology ContDiff ComplexConjugate

namespace KahlerRigidity.RealInverse

open PoincareMT PoincareMT.RiemannianMetric Liu
open scoped Manifold Bundle

variable {m n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D)

local notation "IR" => (𝓡 m)
local notation "Iℝ" => 𝓘(ℝ, ℝ)
local notation "Iℂ" => 𝓘(ℝ, ℂ)

local notation "V" => EuclideanSpace ℝ (Fin m)
local notation "E" => (Fin n → ℂ)
local notation "IC" => 𝓘(ℂ, E)

private theorem radial {y : E} (hy : y ≠ 0) :
    ∃ i : Fin n, ∃ a : E, ‖a‖ = 1 ∧ a i = 1 ∧ ‖y i‖ = ‖y‖ ∧ y i • a = y := by
  have hne : Finset.univ.Nonempty (α:=Fin n) := by
    by_contra h
    apply hy
    funext i
    exact (h ⟨i,Finset.mem_univ _⟩).elim
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖y j‖) hne
  have hi : ‖y i‖ = ‖y‖ := le_antisymm (norm_le_pi_norm y i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hmax j (Finset.mem_univ _))
  have hn : y i ≠ 0 := norm_ne_zero_iff.mp (hi.trans_ne (norm_ne_zero_iff.mpr hy))
  refine ⟨i,(y i)⁻¹ • y, ?_, by simp [hn], hi, smul_inv_smul₀ hn y⟩
  rw [norm_smul,norm_inv,hi,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- Uniform test functions centered at the source point. -/
def HasBarriers (D : LeviCivitaData g) (T : X → V) (C : ℝ) (y : X) : Prop :=
  ContinuousAt T y ∧ ∀ L : V →L[ℝ] ℝ, ‖L‖ ≤ 1 →
    let φ := fun x => L (T x) + C * ‖T x‖^2
    ContMDiffAt IR Iℝ ∞ φ y ∧
    ∀ w : TangentSpace IR y, w ≠ 0 → 0 < D.hessian φ y w w

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

theorem normalized_shrink (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (c : OpenPartialHomeomorph X E) (hc : MDifferentiableOn IC IC c c.source)
    (hs : closedBall (0:E) 1 ⊆ c.target)
    {T : X → V} (ht : T (c.symm 0) = 0)
    {C M : ℝ} (hC : 0 < C) (hM : 0 < M) (hsmall : C*M ≤ 1/4096)
    (hb : ∀ z ∈ closedBall (0:E) 1, HasBarriers D T C (c.symm z))
    (hbound : ∀ z ∈ closedBall (0:E) 1, ‖T (c.symm z)‖ ≤ M)
    {y : E} (hy : y ∈ closedBall (0:E) (1/4096)) : ‖T (c.symm y)‖ ≤ M/128 := by
  by_cases hy' : y = 0
  · rw [hy',ht,norm_zero]
    positivity
  obtain ⟨i,a,ha',hi,hi',hay⟩ := radial hy'
  obtain ⟨L,hL,hL'⟩ := exists_dual_vector'' ℝ (T (c.symm y))
  let w := fun z : ℂ => T (c.symm (z • a))
  let u := fun z => L (w z)
  let q := fun z => C * ‖w z‖^2
  have hz' (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) : z • a ∈ closedBall (0:E) 1 := by
    simpa [mem_closedBall_zero_iff,norm_smul,ha'] using hz
  have hu : ContinuousOn u (sphere (0:ℂ) 1) := by
    intro z hz
    have h := hz' z (sphere_subset_closedBall hz)
    have h₁ : ContinuousAt (fun t : ℂ => t • a) z := by fun_prop
    have h₂ : ContinuousAt (L ∘ T ∘ c.symm) (z • a) :=
      L.continuous.continuousAt.comp ((hb _ h).1.comp (c.continuousAt_symm (hs h)))
    exact (h₂.comp (f:=fun t : ℂ => t • a) h₁).continuousWithinAt
  have hu₀ : u 0 = 0 := by simp [u,w,ht]
  have hub (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) : |u z| ≤ M := by
    rw [← Real.norm_eq_abs]
    apply (L.le_opNorm (w z)).trans
    simpa using mul_le_mul hL (hbound _ (hz' z hz)) (norm_nonneg _) zero_le_one
  have hq (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) : 0 ≤ q z ∧ q z ≤ M/4096 := by
    have h : ‖w z‖ ≤ M := hbound _ (hz' z hz)
    refine ⟨by unfold q; positivity, ?_⟩
    calc
      q z ≤ C * M^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h _) hC.le
      _ = C*M*M := by ring
      _ ≤ (1/4096)*M := mul_le_mul_of_nonneg_right hsmall hM.le
      _ = M/4096 := by ring
  have hp : DiscComparison (fun z => u z + q z) :=
    line_comparison K ha hdim c hc hs (φ:=fun x => L (T x) + C*‖T x‖^2)
      (fun z hz => (hb z hz).2 L hL) a ha' i hi
  have hn : DiscComparison (fun z => -u z + q z) :=
    line_comparison K ha hdim c hc hs (φ:=fun x => (-L) (T x) + C*‖T x‖^2)
      (fun z hz => (hb z hz).2 (-L) (by rwa [norm_neg])) a ha' i hi
  have h := disc_decay hM hu hu₀ hub hq hp hn
    (show ‖y i‖ ≤ 1/4096 by rw [hi']; exact mem_closedBall_zero_iff.mp hy)
  simpa [u,w,hay,hL'] using h

private def scale (o : E) {R : ℝ} (hR : 0 < R) : E ≃ₜ E where
  toFun z := (R:ℂ)⁻¹ • (z-o)
  invFun z := (R:ℂ) • z + o
  left_inv z := by simp [smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hR.ne')]
  right_inv z := by simp only [add_sub_cancel_right, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hR.ne')]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Uniform shrinkage on any sufficiently small target ball. -/
theorem shrink (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (c : OpenPartialHomeomorph X E) (hc : MDifferentiableOn IC IC c c.source)
    {o : E} {R : ℝ} (hR : 0 < R) (hs : closedBall o R ⊆ c.target)
    {T : X → V} (ht : T (c.symm o) = 0)
    {C M : ℝ} (hC : 0 < C) (hM : 0 < M) (hsmall : C*M ≤ 1/4096)
    (hb : ∀ z ∈ closedBall o R, HasBarriers D T C (c.symm z))
    (hbound : ∀ z ∈ closedBall o R, ‖T (c.symm z)‖ ≤ M)
    {y : E} (hy : y ∈ closedBall o (R/4096)) : ‖T (c.symm y)‖ ≤ M/128 := by
  let e := scale o hR
  let c' := c.trans e.toOpenPartialHomeomorph
  have he : Differentiable ℂ e := by
    change Differentiable ℂ (fun z => (R:ℂ)⁻¹ • (z-o))
    fun_prop
  have hc' : MDifferentiableOn IC IC c' c'.source :=
    (he.mdifferentiable.comp_mdifferentiableOn hc).mono (fun _ hz => hz.1)
  have hr (z : E) (hz : z ∈ closedBall (0:E) 1) : e.symm z ∈ closedBall o R := by
    change (R:ℂ) • z + o ∈ closedBall o R
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le (mem_closedBall_zero_iff.mp hz)
  have hs' : closedBall (0:E) 1 ⊆ c'.target :=
    fun z hz => ⟨mem_univ _,hs (hr z hz)⟩
  have ht' : T (c'.symm 0) = 0 := by
    change T (c.symm ((R:ℂ) • 0 + o)) = 0
    simpa using ht
  have hy' : e y ∈ closedBall (0:E) (1/4096) := by
    change (R:ℂ)⁻¹ • (y-o) ∈ closedBall (0:E) (1/4096)
    rw [mem_closedBall,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hR,inv_mul_le_iff₀ hR]
    rw [mem_closedBall,dist_eq_norm] at hy
    linarith
  have h := normalized_shrink K ha hdim c' hc' hs' ht' hC hM hsmall
    (fun z hz => hb _ (hr z hz)) (fun z hz => hbound _ (hr z hz)) hy'
  change ‖T (c.symm (e.symm (e y)))‖ ≤ M/128 at h
  rwa [e.symm_apply_apply] at h

/-- The inverse chart decays strictly faster than the square root
of the target radius, on a geometric sequence of closed balls. -/
theorem inverse_decay (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (c : OpenPartialHomeomorph X E) (hc : MDifferentiableOn IC IC c c.source)
    {p : X} (hp : p ∈ c.source) :
    let d := extChartAt IR p
    ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ ∀ k : ℕ, ∀ z ∈ closedBall (c p) (R*(1/4096)^k),
      ‖d (c.symm z) - d p‖ ≤ M*(1/128)^k := by
  intro d
  let T := fun x => d x - d p
  have hT : T (c.symm (c p)) = 0 := by simp [T,c.left_inv hp]
  obtain ⟨C,hC,hb⟩ := real_barriers D p
  change ∀ᶠ y in 𝓝 p, HasBarriers D T C y at hb
  let M := (1/4096)/C
  have hM : 0 < M := by unfold M; positivity
  have hsmall : C*M ≤ 1/4096 := by unfold M; exact le_of_eq (mul_div_cancel₀ _ hC.ne')
  have ht := c.map_source hp
  have hct : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    simpa only [ContinuousAt,c.left_inv hp] using c.continuousAt_symm ht
  have hb' : ∀ᶠ z in 𝓝 (c p), z ∈ c.target ∧ HasBarriers D T C (c.symm z) ∧
      ‖T (c.symm z)‖ ≤ M := by
    apply (c.open_target.eventually_mem ht).and
    apply (hct.eventually hb).and
    have hu : ContinuousAt (T ∘ c.symm) (c p) := by
      have h := hb.self_of_nhds.1
      rw [ContinuousAt,Function.comp_apply,c.left_inv hp]
      exact h.tendsto.comp hct
    exact (hu.norm.eventually_lt continuousAt_const (by simpa [hT] using hM)).mono
      (fun _ h => h.le)
  obtain ⟨R,hR,hinit⟩ := nhds_basis_closedBall.mem_iff.mp hb'
  refine ⟨R,M,hR,hM,?_⟩
  intro k
  change ∀ z ∈ closedBall (c p) (R*(1/4096)^k), ‖T (c.symm z)‖ ≤ M*(1/128)^k
  induction k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact fun z hz => (hinit hz).2.2
  | succ k ih =>
    have hsub : closedBall (c p) (R*(1/4096)^k) ⊆ closedBall (c p) R :=
      closedBall_subset_closedBall
        (mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num)))
    have hs : C*(M*(1/128)^k) ≤ 1/4096 := by
      rw [← mul_assoc]
      exact le_trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))) hsmall
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc M]
    simp only [mul_one_div]
    intro z hz
    exact shrink K ha hdim c hc (by positivity) (fun _ h => (hinit (hsub h)).1)
      hT hC (by positivity) hs (fun _ h => (hinit (hsub h)).2.1) ih hz

end KahlerRigidity.RealInverse
