import KahlerRigidity.VectorBochnerProduct
import KahlerRigidity.VectorBochnerSmooth
import KahlerRigidity.ContactUnitVectors

/-!
# Coefficients of the localized vector equation

The first-order part of the product formula has a uniform operator
bound on compact sets, including where the tangent frame changes.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

variable {f : X → ℝ}


theorem compact_pair_upper {S : Set X} (hS : IsCompact S)
    {Q : (x : X) → TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ} (hQ : ∀ x ∈ S, PairRegular Q x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ v, Q x v v ≤ C * g.inner x v v := by
  have hu : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ v, g.inner x v v = 1 → Q x v v ≤ C := by
    by_contra! hn
    choose y hy w hw he using fun j : ℕ => hn (j:ℝ) (by positivity)
    obtain ⟨z,hz,φ,hφ,hz'⟩ := hS.tendsto_subseq hy
    obtain ⟨v,ψ,hv,hψ,hlim⟩ := unit_vector_subseq g hz' (fun i => w (φ i)) (fun i => hw (φ i))
    have h₁ := hlim Q (hQ z hz)
    have h₂ := (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).comp (hφ.comp hψ).tendsto_atTop
    obtain ⟨i,hi,hi'⟩ := ((h₁.eventually (Iio_mem_nhds
      (lt_add_one (Q z v v)))).and (h₂.eventually (eventually_gt_atTop (Q z v v + 1)))).exists
    exact (he (φ (ψ i))).not_ge (le_trans (le_of_lt hi) (le_of_lt hi'))
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC, fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hp := g.pos x v hv
  let c := (Real.sqrt (g.inner x v v))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hn : c ^ 2 * g.inner x v v = 1 := by
    unfold c
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have hw : g.inner x (c • v) (c • v) = 1 := by
    simp only [map_smul,smul_apply,smul_eq_mul]
    linarith only [hn]
  have hh := h x hx _ hw
  simp only [map_smul,smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  rw [mul_left_comm _ C,hn,mul_one,pow_two,mul_assoc]
  exact hh

/-- The first-order part in the vector product formula. -/
def testDrift (θ : X → ℝ) (Z : TM) (x : X) : TX x →ₗ[ℝ] TX x :=
  { toFun := fun v =>
      g.inner x (D.gradient θ x) v • Z x +
        g.inner x v (K.J x (D.gradient θ x)) • K.J x (Z x) -
      (2:ℝ) • D.connection Z x v
    map_add' := by
      intro a b
      simp only [map_add,add_apply,add_smul,smul_add]
      abel
    map_smul' := by
      intro t a
      simp only [map_smul,smul_apply,smul_eq_mul,RingHom.id_apply,smul_add,smul_sub,
        mul_smul]
      rw [smul_comm (2:ℝ) t] }

theorem testDrift_reg (hθ : ContMDiff Iᵣ R ∞ θ) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hA : SmoothField A x) : SmoothField (fun y => testDrift K θ V y (A y)) x := by
  have hθ' : SmoothField (D.gradient θ) x := Eventually.of_forall (D.contMDiff_gradient hθ)
  filter_upwards [hA,inner_reg g hθ' hA,inner_reg g hA (K.rotate_reg hθ')]
    with y hy h₁ h₂
  exact ((h₁.smul_section (hV y)).add_section (h₂.smul_section (K.smooth V y (hV y)))).sub_section
    ((contMDiffAt_const (c:=(2:ℝ))).smul_section
      (D.contMDiffAt_covariantDerivativeOnFields hy (hV y)))

def driftPair (θ : X → ℝ) (Z : TM) (x : X) : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w =>
    g.inner x (testDrift K θ Z x v) (testDrift K θ Z x w) * Real.exp (-θ x))
    (by intros; simp only [map_add,add_apply,add_mul])
    (by intros; simp only [map_smul,smul_apply,smul_eq_mul,mul_assoc])
    (by intros; simp only [map_add,add_mul])
    (by intros; simp only [map_smul,smul_eq_mul,mul_assoc])

theorem driftPair_reg (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) : PairRegular (driftPair K θ V) x := by
  intro A B hA hB
  exact (inner_reg g (testDrift_reg K hθ hV hA) (testDrift_reg K hθ hV hB)).self_of_nhds.continuousAt.mul
    hθ.continuous.neg.rexp.continuousAt



theorem drift_bound (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (cV : HasCompactSupport V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v, g.inner x (testDrift K θ V x v) (testDrift K θ V x v) *
      Real.exp (-θ x) ≤ C * g.inner x v v := by
  obtain ⟨C,hC,h⟩ := compact_pair_upper (g:=g) cV.isCompact (fun x _ => driftPair_reg K hθ hV x)
  refine ⟨C,hC, fun x v => ?_⟩
  by_cases hx : x ∈ tsupport V
  · exact h x hx v
  have hz := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hV x).mdifferentiableAt (by simp)) (Bundle.mdifferentiableAt_zeroSection ..)
    (by simp) (notMem_tsupport_iff_eventuallyEq.mp hx)
  have hz' := hz.trans (D.connection.isCovariantDerivativeOnUniv.zero (x := x))
  have he : testDrift K θ V x v = 0 := by
    simp [testDrift,image_eq_zero_of_notMem_tsupport hx,hz']
  rw [he,map_zero,zero_mul]
  exact mul_nonneg hC (by by_cases hv : v = 0; · simp [hv]
                          exact (g.pos _ _ hv).le)

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
