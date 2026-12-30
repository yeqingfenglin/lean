import KahlerRigidity.JacobianTuple
import KahlerRigidity.UniformWeightGrowth
import KahlerRigidity.ChengYau

/-!
# Polynomial growth of the real volume Jacobian

The interior gradient estimate on a ball centered at the base point
reduces the growth order by one for each real coordinate derivative.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 (m+1)) y
local notation "IT" => ((𝓡 (m+1)).prod (𝓡 (m+1)))
local notation "TX" => TangentSpace (𝓡 (m+1))

local notation "Iᵣ" => 𝓡 (m+1)
local notation "R" => 𝓘(ℝ, ℝ)
variable {n : ℕ} {x : X} (K : ParallelComplexStructure D)
open scoped Matrix.Norms.Operator Matrix
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)
variable {F : X → (Fin n → ℂ)}
open UniformWeight

variable {p : X} {d : ℕ}

theorem parts_growth (hf : ∀ j, HasGrowth p d (fun x => F x j)) (i : Idx) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |parts F i x| ≤ C * (1 + dist p x)^d := by
  rcases i with i|i
  · obtain ⟨C,hC,h⟩ := hf i
    refine ⟨C+1,by positivity,fun x => (Complex.abs_re_le_norm _).trans ((h x).trans ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  · obtain ⟨C,hC,h⟩ := hf i
    refine ⟨C+1,by positivity,fun x => (Complex.abs_im_le_norm _).trans ((h x).trans ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem frame_growth [PreconnectedSpace X] (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hr : ∀ z v, 0 ≤ D.ricci z v v)
    (hf : HolomorphicTuple K F) (he : ∀ j, HasGrowth p d (fun x => F x j)) (i : Idx) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, g.tangentNorm x (frame D F i x) ≤ C * (1 + dist p x)^(d-1) := by
  have hu := parts_smooth K hf i
  have hΔ (z : X) := K.laplacian_zero_of_pair (hu z) (parts_trace K hf i z)
  obtain ⟨C,hC,h⟩ := parts_growth he i
  have hp := ChengYau.C_pos m
  refine ⟨ChengYau.C m * (C*3^d),by positivity,fun x => ?_⟩
  let r := 1 + dist p x
  have h1 : 1 ≤ r := le_add_of_nonneg_right dist_nonneg
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one h1
  have hb (z : X) (hz : (g.edist p z).toReal < 2*r) :
      |parts F i z| ≤ C * (3*r)^d := by
    rw [← hd] at hz
    exact (h z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) d) hC.le)
  refine (ChengYau.gradient_le_of_abs_le D hm hc hr hr' (by positivity)
    hu.contMDiffOn (fun z _ => hΔ z) hb (x := x) (by rw [← hd]; dsimp [r]; linarith)).trans ?_
  rw [div_le_iff₀ hr',mul_pow]
  change ChengYau.C m * (C*(3^d * r^d)) ≤ ChengYau.C m * (C*3^d)*r^(d-1)*r
  rw [← mul_assoc C,← mul_assoc, mul_assoc _ (r^(d-1)),← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (by positivity)

theorem inner_bound (g : RiemannianMetric (m+1) X) (x : X) (u v : TX x) :
    |g.inner x u v| ≤ g.tangentNorm x u * g.tangentNorm x v := by
  let _ : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  have h := abs_real_inner_le_norm u v
  rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner] at h
  exact h

theorem det_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} {B : ℝ} (hb : ∀ i j, |G i j| ≤ B) :
    G.det ≤ (Fintype.card (Equiv.Perm ι) : ℝ) * B^(Fintype.card ι) := by
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, B^(Fintype.card ι) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have h : |∏ i, G (σ i) i| ≤ B^(Fintype.card ι) := by
        rw [Finset.abs_prod]
        simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun i => |G (σ i) i|)
          (g := fun _ => B) (fun _ _ => abs_nonneg _) fun i _ => hb (σ i) i
      refine (le_abs_self _).trans ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e] using h
    _ = _ := by simp

theorem jacSq_growth [PreconnectedSpace X] (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hr : ∀ z v, 0 ≤ D.ricci z v v)
    (hf : HolomorphicTuple K F) (he : ∀ j, HasGrowth p d (fun x => F x j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, jacSq D F x ≤ C * (1 + dist p x)^(4*n*(d-1)) := by
  choose B hB hb using frame_growth K hm hc hd hr hf he
  let A := ∑ i, B i
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => (hB i).le)
  let M := A + 1
  have hp : 0 < M := add_pos_of_nonneg_of_pos hA zero_lt_one
  refine ⟨(Fintype.card (Equiv.Perm Idx) : ℝ) * (M^2) ^ Fintype.card Idx,by positivity,fun x => ?_⟩
  let r := (1 + dist p x)^(d-1)
  have hnorm (i : Idx) : g.tangentNorm x (frame D F i x) ≤ M * r := by
    have h : B i ≤ A := Finset.single_le_sum (f := B) (fun j _ => (hB j).le) (Finset.mem_univ i)
    exact (hb i x).trans (mul_le_mul_of_nonneg_right
      (h.trans (le_add_of_nonneg_right zero_le_one)) (by positivity))
  have hpoint (i j : Idx) : |gram g (frame D F) x i j| ≤ (M*r)^2 := by
    rw [pow_two]
    apply le_trans (inner_bound g x (frame D F i x) (frame D F j x))
    exact mul_le_mul (hnorm i) (hnorm j) (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans (hnorm i))
  refine (det_bound hpoint).trans_eq ?_
  rw [mul_pow,mul_pow,mul_assoc]
  have hw : (r^2)^Fintype.card Idx = (1 + dist p x)^(4*n*(d-1)) := by
    simp only [r, ← pow_mul,Fintype.card_sum,Fintype.card_fin]
    congr 1
    ring
  rw [hw]

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
