import KahlerRigidity.ConjugateSpace
import KahlerRigidity.MixedLimitSlices
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Passing from harmonic slices to the polynomial Laplacian

The coordinate substitution is affine in each real direction. Hence
the diagonal terms of the analytic Hessian are the evaluations of the
formal second derivatives, with no contribution from the complex axes.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open InnerProductSpace Set Filter MvPolynomial
open scoped Laplacian ContDiff Topology

namespace KahlerRigidity.CheegerColding.MixedLimit

variable {σ : Type*} [DecidableEq σ] {k n a b : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "e" => EuclideanSpace.basisFun (Fin k) ℝ
local notation "Poly" => MvPolynomial σ ℂ
local notation "V" => EuclideanSpace ℂ (Fin a)
local notation "R" => EuclideanSpace ℝ (Fin b)
local notation "Q" => MvPolynomial (Fin a ⊕ Fin b) ℂ

private theorem along_real_axis {ι : Fin k ↪ σ} {z : E → σ → ℂ}
    (hz : ∀ (x : E) (i : Fin k) (t : ℝ),
      z (x + t • e i) = KahlerRigidity.axis (z x) (ι i) 1 t)
    (P : Poly) (x : E) (i : Fin k)
    (hd : DifferentiableAt ℝ (fun y => eval (z y) P) x) :
    fderiv ℝ (fun y => eval (z y) P) x (e i) = eval (z x) (pderiv (ι i) P) := by
  rw [← hd.lineDeriv_eq_fderiv,lineDeriv]
  simp_rw [hz]
  have h0 : KahlerRigidity.axis (z x) (ι i) 1 0 = z x := by
    ext j
    simp [KahlerRigidity.axis]
  rw [(axis_deriv (z x) (ι i) 1 P 0).deriv,h0,one_mul]

private theorem lap_of_harmonic_axes {ι : Fin k ↪ σ} {z : E → σ → ℂ}
    (hz : ∀ (x : E) (i : Fin k) (t : ℝ),
      z (x + t • e i) = KahlerRigidity.axis (z x) (ι i) 1 t)
    (P : Poly) (h : HarmonicOnNhd (fun x => eval (z x) P) univ) (x : E) :
    eval (z x) (lap (Finset.univ.map ι) P) = 0 := by
  let F := fun y => eval (z y) P
  have hF : ContDiff ℝ 2 F := contDiffOn_univ.mp h.contDiffOn
  have hd := (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hΔ : Δ F x = 0 := (h x (mem_univ x)).2.eq_of_nhds
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis F e] at hΔ
  rw [lap,Finset.sum_map,map_sum]
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans hΔ
  rw [iteratedFDeriv_two_apply]
  have he : (fun y => eval (z y) (pderiv (ι i) P)) = fun y => fderiv ℝ F y (e i) :=
    funext fun y => (along_real_axis hz P y i (hF.differentiable (by norm_num) y)).symm
  have hd' : DifferentiableAt ℝ (fun y => eval (z y) (pderiv (ι i) P)) x := by
    rw [he]
    exact (hd x).clm_apply (differentiableAt_const _)
  rw [← along_real_axis hz (pderiv (ι i) P) x i hd',he,
    fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp

/-- The real model in Lemma 4.1. -/
theorem LocalCR.real_lap {S : E →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n)}
    {P : MvPolynomial (Fin k) ℂ} (h : LocalCR S P) : lap Finset.univ P = 0 := by
  let z := fun (y : E) (j : Fin k) => (y j : ℂ)
  have hz (x : E) (i : Fin k) (t : ℝ) :
      z (x + t • e i) = KahlerRigidity.axis (z x) i 1 t := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [z,KahlerRigidity.axis]
    · simp [z,KahlerRigidity.axis,hji]
  have hh : HarmonicOnNhd (fun x => eval (z x) P) univ :=
    harmonic_of_compression S (analytic_realEval P).contDiff h.global
  apply eq_zero_of_realEval
  intro y
  have he := lap_of_harmonic_axes (ι := Function.Embedding.refl _) hz P hh y
  rw [Finset.map_refl] at he
  exact he

def realVariables (a b : ℕ) : Finset (Fin a ⊕ Fin b) :=
  Finset.univ.map (Function.Embedding.inr)

@[simp] theorem card_realVariables : (realVariables a b).card = b := by
  simp [realVariables]

/-- The formal polynomial identity for the mixed model in Lemma 4.1. -/
theorem lap_of_mixed_harmonic (P : Q)
    (h : ∀ v : V, HarmonicOnNhd (fun y : R => mixedEval v y P) univ) :
    lap (realVariables a b) P = 0 := by
  apply eq_of_eval_real
  intro w hw
  let v : V := WithLp.toLp 2 (fun i => w (.inl i))
  let y : R := WithLp.toLp 2 (fun i => (w (.inr i)).re)
  let z (x : R) := Sum.elim (fun i => v i) (fun j => (x j : ℂ))
  have hw' : z y = w := by
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact Complex.ext rfl (hw (.inr i)).symm
  have hz (x : R) (i : Fin b) (t : ℝ) :
      z (x + t • EuclideanSpace.basisFun (Fin b) ℝ i) =
        KahlerRigidity.axis (z x) (.inr i) 1 t := by
    funext j
    cases j with
    | inl l => simp [z,KahlerRigidity.axis]
    | inr l =>
      by_cases hli : l = i
      · subst l
        simp [z,KahlerRigidity.axis]
      · simp [z,KahlerRigidity.axis,hli]
  rw [map_zero,← hw']
  exact lap_of_harmonic_axes (ι := Function.Embedding.inr) hz P (h v) y

/-- Lemma 4.3 in the mixed coordinates. Both compression equations
come from the same rescaled sequence and the same real plane. -/
theorem mixed_lap_square {S : E →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n)}
    (T : SplitSpace a b ≃ₗᵢ[ℝ] E)
    (hT : ∀ v, S (T (axis a b (Complex.I • v))) = Complex.I • S (T (axis a b v)))
    (P : MvPolynomial (Fin k) ℂ) (h : LocalCR S P) (hs : LocalCR S (P^2)) :
    lap (realVariables a b) (mixedPolynomial T P) = 0 ∧
      lap (realVariables a b) ((mixedPolynomial T P)^2) = 0 := by
  have ha (q : MvPolynomial (Fin k) ℂ) (hq : LocalCR S q) :
      lap (realVariables a b) (mixedPolynomial T q) = 0 := by
    apply lap_of_mixed_harmonic
    intro v
    simp_rw [(hq.entire T hT).mixed_eval]
    exact hq.harmonic T hT v
  exact ⟨ha _ h,by rw [← map_pow]; exact ha _ hs⟩

/-- Both cases of the dimension contradiction in Section 4.2.
The zero-dimensional real limit is included. -/
theorem compressed_space_bound {d : ℕ} {S : E →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n)}
    {W : Submodule ℂ (MvPolynomial (Fin k) ℂ)} (hkn : k < 2*n)
    (hd : ∀ P ∈ W, P.totalDegree ≤ d)
    (hc : ∀ P ∈ W, LocalCR S P ∧ LocalCR S (P^2)) :
    Module.finrank ℂ W ≤ (n - 1 + d).choose d := by
  by_cases hk : k ≤ n
  · by_cases hk0 : k = 0
    · have hw := Submodule.finrank_mono (space_le_degree hd)
      rw [finrank_degree_le,Fintype.card_fin] at hw
      exact hw.trans (Nat.choose_le_choose _ (by omega))
    have hs : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
    have hw := section_four_bound hs hd (fun P hp => (hc P hp).1.real_lap)
      (fun P hp => (hc P hp).2.real_lap)
    rw [Fintype.card_fin] at hw
    exact hw.trans (Nat.choose_le_choose d (by omega))
  obtain ⟨T,hT⟩ := adapted_coordinates S (by omega) hkn
  rw [← finrank_mixedImage T W (fun P hP => (hc P hP).1.entire T hT)]
  have hs : (realVariables (k-n) (2*n-k)).Nonempty :=
    Finset.card_pos.mp (by rw [card_realVariables]; omega)
  have hm (q) (hQ : q ∈ mixedImage T W) :
      q.totalDegree ≤ d ∧ lap (realVariables (k-n) (2*n-k)) q = 0 ∧
        lap (realVariables (k-n) (2*n-k)) (q^2) = 0 := by
    obtain ⟨P,hQ⟩ := hQ
    change mixedPolynomial T P.val = q at hQ
    subst q
    exact ⟨(mixedPolynomial_degree T _).trans (hd _ P.property),
      mixed_lap_square T hT _ (hc _ P.property).1 (hc _ P.property).2⟩
  have hw := section_four_bound («V» := mixedImage T W) hs (fun q hQ => (hm q hQ).1)
    (fun q hQ => (hm q hQ).2.1) (fun q hQ => (hm q hQ).2.2)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    show k-n+(2*n-k) = n by omega] at hw
  exact hw

end KahlerRigidity.CheegerColding.MixedLimit
