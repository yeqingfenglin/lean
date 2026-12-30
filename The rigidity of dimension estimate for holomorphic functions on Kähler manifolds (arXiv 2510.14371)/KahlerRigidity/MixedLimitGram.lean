import KahlerRigidity.MixedLimit

/-!
# Limiting Gram matrices and Cauchy–Riemann equations

Take a subsequence of a single array of almost orthonormal frames. Only
the ordinary and rotated Gram matrices of this array enter the differential
equations, so the same coordinates apply to every function.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter Metric MvPolynomial
open scoped Topology InnerProductSpace

namespace KahlerRigidity.CheegerColding.MixedLimit

variable {k n a b : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "H" => EuclideanSpace ℂ (Fin n)
local notation "Pₖ" => MvPolynomial (Fin k) ℂ
local notation "e" => EuclideanSpace.basisFun (Fin k) ℝ


/-- Obtain a fixed compression by sampling all the columns at one point
of each approximating manifold, in a unitary tangent frame. -/
theorem subseq_embedding (v : ℕ → Fin k → H) {C : ℝ}
    (hb : ∀ i j, ‖v i j‖ ≤ C)
    (hg : ∀ a b, Tendsto (fun i => ⟪v i a, v i b⟫_ℝ) atTop
      (𝓝 (if a = b then 1 else 0))) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (S : E →ₗᵢ[ℝ] H), ∀ a b,
      Tendsto (fun i => ⟪Complex.I • v (φ i) a, v (φ i) b⟫_ℝ) atTop
        (𝓝 ⟪Complex.I • S (e a), S (e b)⟫_ℝ) := by
  have hc := isCompact_univ_pi (fun _ : Fin k => isCompact_closedBall (0 : H) C)
  obtain ⟨w,_,φ,hφ,ht⟩ := hc.tendsto_subseq (x := v) (by
    intro i j _
    simpa only [mem_closedBall,dist_zero_right] using hb i j)
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro a b
    exact tendsto_nhds_unique ((tendsto_pi_nhds.mp ht a).inner (𝕜 := ℝ) (tendsto_pi_nhds.mp ht b))
      ((hg a b).comp hφ.tendsto_atTop)
  let L := (e).toBasis.constr ℝ w
  have hL (j) : L (e j) = w j := (e).toBasis.constr_basis ℝ w j
  have hL' : L ∘ (e).toBasis = w := funext hL
  let S := L.isometryOfOrthonormal (v := (e).toBasis) (e).orthonormal (hL'.symm ▸ hw)
  refine ⟨φ,hφ,S,fun a b => ?_⟩
  have hs (j) : S (e j) = w j := hL j
  rw [hs,hs]
  exact ((tendsto_pi_nhds.mp ht a).const_smul Complex.I).inner (𝕜 := ℝ) (tendsto_pi_nhds.mp ht b)

/-- It suffices to test the compressed Cauchy–Riemann equation on the
coordinate vectors. -/
theorem cr_of_columns (S : E →ₗᵢ[ℝ] H) (D : E →L[ℝ] ℂ)
    (h : ∀ a, (∑ b, ⟪Complex.I • S (e a), S (e b)⟫_ℝ • D (e b)) =
      Complex.I * D (e a)) (v : E) :
    D (compression S v) = Complex.I * D v := by
  have he (a) : D (compression S (e a)) = Complex.I * D (e a) := by
    change D (∑ j, ⟪Complex.I • S (e a), S (e j)⟫_ℝ • e j) = _
    simpa only [map_sum,map_smul] using h a
  rw [← (e).sum_repr' v]
  simp only [map_sum,map_smul,he,Finset.mul_sum,mul_smul_comm]

/-- Convergence of the error in the directional derivative of the affine
approximation implies convergence of the derivative itself. -/
theorem derivative_limit (D : E →L[ℝ] ℂ) {u : ℕ → ℂ} {A : ℕ → Fin k → ℝ}
    {c : Fin k → ℝ} (hc : ∀ b, Tendsto (fun i => A i b) atTop (𝓝 (c b)))
    (hu : Tendsto (fun i => u i - ∑ b, A i b • D (e b)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 (∑ b, c b • D (e b))) := by
  have hs : Tendsto (fun i => ∑ b, A i b • D (e b)) atTop (𝓝 (∑ b, c b • D (e b))) :=
    tendsto_finsetSum _ fun b _ => (hc b).smul_const (D (e b))
  simpa only [sub_add_cancel, zero_add] using hu.add hs

/-- Ordinary and rotated Gram convergence transport the source equations.
Here `u` consists of the directional derivatives along the chosen columns.
The rotated derivatives are `I * u` by holomorphicity on the source. -/
theorem cr_of_limits (S : E →ₗᵢ[ℝ] H) (D : E →L[ℝ] ℂ)
    (G A : ℕ → Fin k → Fin k → ℝ) (u : ℕ → Fin k → ℂ)
    (hG : ∀ a b, Tendsto (fun i => G i a b) atTop
      (𝓝 (if a = b then 1 else 0)))
    (hA : ∀ a b, Tendsto (fun i => A i a b) atTop
      (𝓝 ⟪Complex.I • S (e a), S (e b)⟫_ℝ))
    (hu : ∀ a, Tendsto (fun i => u i a - ∑ b, G i a b • D (e b)) atTop (𝓝 0))
    (hJu : ∀ a, Tendsto (fun i => Complex.I * u i a - ∑ b, A i a b • D (e b)) atTop (𝓝 0)) :
    ∀ v : E, D (compression S v) = Complex.I * D v := by
  apply cr_of_columns
  intro a
  have ht : Tendsto (fun i => u i a) atTop (𝓝 (D (e a))) := by
    simpa [ite_smul] using derivative_limit D (A := fun i => G i a)
      (u := fun i => u i a) (c := fun b => if a = b then 1 else 0) (hG a) (hu a)
  exact tendsto_nhds_unique (derivative_limit D (A := fun i => A i a)
    (u := fun i => Complex.I * u i a) (c := fun b => ⟪Complex.I • S (e a), S (e b)⟫_ℝ)
    (hA a) (hJu a)) (ht.const_mul Complex.I)

end KahlerRigidity.CheegerColding.MixedLimit
