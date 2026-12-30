import KahlerRigidity.HighGrowthField

/-!
# Simple algebraic equations for all extra coordinates

A relation of minimal degree has a derivative which does not vanish
identically. By a second algebraic dependence argument all zeros of
that derivative project into a single polynomial divisor.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter Set
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.CheegerColding

variable {n k d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ,E)

namespace GrowthFieldGenerators

open MvPolynomial

local notation "A" => MvPolynomial (Fin n) ℂ

/-- Evaluation of a polynomial in one extra variable with coefficients
polynomial in the n base variables. -/
def relation (P : Fin (k+1) → A) (z : E) (t : ℂ) : ℂ :=
  ∑ i, eval z (P i) * t ^ i.val

def diffQuot (P : Fin (k+1) → A) (z : E) (t s : ℂ) : ℂ :=
  ∑ i, eval z (P i) * ∑ j ∈ Finset.range i.val, t^j * s^(i.val - 1 - j)

theorem diffQuot_mul (P : Fin (k+1) → A) (z : E) (t s : ℂ) :
    diffQuot P z t s * (t-s) = relation P z t - relation P z s := by
  rw [diffQuot,relation,relation,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,geom_sum₂_mul,mul_sub]

theorem continuous_diffQuot (P : Fin (k+1) → A) :
    Continuous (fun y : E × ℂ × ℂ => diffQuot P y.1 y.2.1 y.2.2) := by
  unfold diffQuot
  refine continuous_finsetSum _ fun i _ =>
    (((MvPolynomial.continuous_eval _).comp continuous_fst).mul ?_)
  fun_prop

theorem relation_continuous (P : Fin (k+1) → A) :
    Continuous (fun y : E × ℂ => relation P y.1 y.2) := by
  unfold relation
  exact continuous_finsetSum _ fun i _ =>
    (((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow _))

def derivCoeffs (P : Fin (k+2) → A) (i : Fin (k+1)) : A :=
  (↑(i.val+1) : A) * P i.succ

theorem diffQuot_diag (P : Fin (k+2) → A) (z : E) (t : ℂ) :
    diffQuot P z t t = relation (derivCoeffs P) z t := by
  rw [diffQuot,Fin.sum_univ_succ,relation]
  simp only [Fin.val_zero,Finset.range_zero,Finset.sum_empty,mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  have he : (∑ j ∈ Finset.range (i.val+1), t^j * t^(i.val+1-1-j)) =
      (↑(i.val+1) : ℂ) * t^i.val := by
    rw [← nsmul_eq_mul,← Finset.card_range (i.val+1),← Finset.sum_const]
    simp only [Finset.card_range]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← pow_add]
    have := Finset.mem_range.mp hj
    congr 1
    omega
  rw [Fin.val_succ,he,derivCoeffs,map_mul,map_natCast]
  ring

variable (B : GrowthFieldGenerators n d p)

omit [IsManifold Iₙ 1 X] in
theorem relation_growth {v : X → ℂ} {b : ℕ} (hv : v ∈ O n p b) (P : Fin (k+1) → A) :
    ∃ l, (fun x => relation P (B.f x) (v x)) ∈ O n p l := by
  let m (i : Fin (k+1)) := d * (P i).totalDegree + b * i.val
  refine ⟨Finset.univ.sup m,?_⟩
  have he : (fun x => relation P (B.f x) (v x)) =
      ∑ i, fun x => eval (B.f x) (P i) * v x ^ i.val := by
    ext x
    rw [Finset.sum_apply]
    rfl
  rw [he]
  refine Submodule.sum_mem _ fun i _ => ?_
  let Q : restrictTotalDegree (Fin n) ℂ (P i).totalDegree :=
    ⟨P i,(mem_restrictTotalDegree ..).mpr le_rfl⟩
  exact growth_mono (Finset.le_sup (f := m) (Finset.mem_univ i))
    (growth_product (polynomial_growth B.coordinates Q) (growth_power hv _))

theorem nonzero_dense [ConnectedSpace X] {v : X → ℂ}
    (hv : MDifferentiable Iₙ 𝓘(ℂ,ℂ) v) (hne : ∃ x, v x ≠ 0) :
    Dense {x | v x ≠ 0} := by
  apply dense_iff_closure_eq.mpr
  apply IsClopen.eq_univ _ (Set.Nonempty.mono subset_closure hne)
  refine ⟨isClosed_closure,isOpen_iff_mem_nhds.mpr ?_⟩
  intro x hx
  let e := chartAt E x
  have hs : x ∈ e.source := mem_chart_source _ _
  have ha := (Liu.analytic_chart x hv).eventually_analyticAt
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ha
  have hu : AnalyticOnNhd ℂ (v ∘ e.symm) (Metric.ball (e x) r) := fun _ h => hb h
  have hv' : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ Metric.ball (e x) r :=
    (e.open_source.eventually_mem hs).and
      ((e.continuousAt hs).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  obtain ⟨a,⟨ha,ha'⟩,ha''⟩ := mem_closure_iff_nhds.mp hx _ hv'
  filter_upwards [hv'] with y hy
  by_contra hn
  have hz : (v ∘ e.symm) =ᶠ[𝓝 (e y)] fun _ => 0 := by
    have hh : e.symm (e y) ∈ (closure {z | v z ≠ 0})ᶜ := by rw [e.left_inv hy.1]; exact hn
    filter_upwards [(e.symm.continuousAt (e.map_source hy.1)).preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds hh)] with z hz
    exact not_ne_iff.mp fun he => hz (subset_closure he)
  have hzero := hu.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (e x) r).isPreconnected hy.2 hz
  exact ha'' (by simpa only [Function.comp_apply,e.left_inv ha] using hzero ha')

/-- The growth space dimension estimate implies algebraic dependence
of every growth function. -/
def AlgebraicOverBase : Prop :=
  ∀ l, ∀ v ∈ O n p l, ∃ k, ∃ P : Fin (k+1) → A, P ≠ 0 ∧
    ∀ x, relation P (B.f x) (v x) = 0

omit [IsManifold Iₙ 1 X] in
theorem algebraicOverBase_of_bound
    (hfin : ∀ l : ℕ, FiniteDimensional ℂ (O n p l))
    (hbound : ∀ l : ℕ, Module.finrank ℂ (O n p l) ≤ N₁ n l) : B.AlgebraicOverBase := by
  intro l v hv
  exact ⟨d^n,algebraic_over_tuple B.coordinates hv hfin hbound⟩

theorem algebraicOverBase : B.AlgebraicOverBase := by
  classical
  intro b v hv
  let l := b * B.k
  have hpow (i : Fin (B.k+1)) : v^i.val ∈ O n p l :=
    growth_mono (Nat.mul_le_mul_left b (Nat.le_of_lt_succ i.isLt)) (growth_power hv _)
  choose P hP using fun i => B.represents l _ (hpow i)
  have hdep : ¬LinearIndependent (MvPolynomial (Fin n) ℂ) P := by
    intro hi
    have h := hi.fintype_card_le_finrank
    simp at h
  obtain ⟨Q,hQ,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨B.k,Q,fun he => hi (congrFun he _),?_⟩
  have hc := (relation_continuous Q).comp
    ((differentiable_of_coordinates B.coordinates).continuous.prodMk
      (show MDifferentiable Iₙ 𝓘(ℂ,ℂ) v from hv.1).continuous)
  intro x
  refine closure_minimal ?_ (isClosed_eq hc (continuous_const (y := 0)))
    ((B.denominator_dense l).2 x)
  intro y hy
  change relation Q (B.f y) (v y) = 0
  apply mul_left_cancel₀ (show eval (B.f y) (B.denominator l) ≠ 0 from hy)
  have hv' (j : Fin B.k) : (∑ i, eval (B.f y) (Q i) * eval (B.f y) (P i j)) = 0 := by
    have h' := congrArg (eval (B.f y)) (congrFun hQ j)
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,map_zero,map_mul,
      map_sum] using h'
  rw [relation,Finset.mul_sum,mul_zero]
  have he (i) : eval (B.f y) (B.denominator l) *
        (eval (B.f y) (Q i) * v y ^ i.val) =
      ∑ j, eval (B.f y) (Q i) * eval (B.f y) (P i j) * B.u j y := by
    rw [mul_left_comm,← Pi.pow_apply,hP i,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  simp_rw [he]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,hv',zero_mul,Finset.sum_const_zero]

theorem nonconstant_relation {v : X → ℂ} {P : Fin (k+1) → A}
    (hp : P ≠ 0) (he : ∀ x, relation P (B.f x) (v x) = 0) :
    ∃ i : Fin k, P i.succ ≠ 0 := by
  by_contra! hn
  have hc : P 0 ≠ 0 := by
    intro h0
    apply hp
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact hn j
  have h := (dense_nonzero_polynomial (differentiable_of_coordinates B.coordinates)
    B.regular hc).2
  obtain ⟨x,hx,_⟩ := h.inter_nhds_nonempty (univ_mem : (univ : Set X) ∈ 𝓝 p)
  apply hx
  simpa [relation,Fin.sum_univ_succ,hn] using he x

theorem minimal_relation (h : B.AlgebraicOverBase) {v : X → ℂ} {l : ℕ} (hv : v ∈ O n p l) :
    ∃ r, ∃ P : Fin (r+2) → A, P ≠ 0 ∧ (∀ x, relation P (B.f x) (v x) = 0) ∧
      ∀ Q : Fin (r+1) → A, (∀ x, relation Q (B.f x) (v x) = 0) → Q = 0 := by
  classical
  let S (r : ℕ) := ∃ P : Fin (r+1) → A, P ≠ 0 ∧ ∀ x, relation P (B.f x) (v x) = 0
  have hs : ∃ r, S r := h l v hv
  generalize he : Nat.find hs = k
  have hmin : S k := he ▸ Nat.find_spec hs
  obtain ⟨P,hP,heq⟩ := hmin
  cases k with
  | zero =>
    obtain ⟨i,_⟩ := B.nonconstant_relation hP heq
    exact Fin.elim0 i
  | succ r =>
    refine ⟨r,P,hP,heq,fun Q hQ => ?_⟩
    by_contra hn
    exact Nat.find_min hs (by omega : r < Nat.find hs) ⟨Q,hn,hQ⟩

theorem divisor_of_zeros [ConnectedSpace X] (h : B.AlgebraicOverBase)
    {v : X → ℂ} {l : ℕ} (hv : v ∈ O n p l) (hne : ∃ x, v x ≠ 0) :
    ∃ R : A, R ≠ 0 ∧ ∀ x, eval (B.f x) R ≠ 0 → v x ≠ 0 := by
  obtain ⟨r,P,hP,heq,hmin⟩ := B.minimal_relation h hv
  let Q : Fin (r+1) → A := fun i => P i.succ
  have hj (x) : eval (B.f x) (P 0) + relation Q (B.f x) (v x) * v x = 0 := by
    have h' := heq x
    rw [relation,Fin.sum_univ_succ] at h'
    simpa only [relation,Fin.val_zero,pow_zero,mul_one,
      Fin.val_succ,pow_succ,Finset.sum_mul,Q,mul_assoc] using h'
  refine ⟨P 0,?_,fun x hx h' => hx (by simpa [h'] using hj x)⟩
  intro h0
  have hd := nonzero_dense (n := n) hv.1 hne
  have hc := (relation_continuous Q).comp
    ((differentiable_of_coordinates B.coordinates).continuous.prodMk
      (show MDifferentiable Iₙ 𝓘(ℂ,ℂ) v from hv.1).continuous)
  have hR : ∀ x, relation Q (B.f x) (v x) = 0 := by
    intro x
    refine closure_minimal ?_ (isClosed_eq hc (continuous_const (y := 0))) (hd x)
    intro y hy
    have h' := hj y
    rw [h0,map_zero,zero_add] at h'
    exact (mul_eq_zero.mp h').resolve_right hy
  obtain ⟨i,hi⟩ := B.nonconstant_relation hP heq
  exact hi (congrFun (hmin Q hR) i)

theorem simple_relation [ConnectedSpace X] (h : B.AlgebraicOverBase)
    {v : X → ℂ} {l : ℕ} (hv : v ∈ O n p l) :
    ∃ r, ∃ P : Fin (r+2) → A, ∃ R : A, R ≠ 0 ∧
      (∀ x, relation P (B.f x) (v x) = 0) ∧
      ∀ x, eval (B.f x) R ≠ 0 → diffQuot P (B.f x) (v x) (v x) ≠ 0 := by
  obtain ⟨r,P,hP,heq,hmin⟩ := B.minimal_relation h hv
  have hne : ∃ x, relation (derivCoeffs P) (B.f x) (v x) ≠ 0 := by
    by_contra! hn
    obtain ⟨i,hi⟩ := B.nonconstant_relation hP heq
    have h' : (↑(i.val+1) : A) * P i.succ = 0 := congrFun (hmin (derivCoeffs P) hn) i
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hi h'
  obtain ⟨l',hl⟩ := B.relation_growth hv (derivCoeffs P)
  obtain ⟨R,hR,hr⟩ := B.divisor_of_zeros h hl hne
  exact ⟨r,P,R,hR,heq,fun x hx => by rw [diffQuot_diag]; exact hr x hx⟩

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
