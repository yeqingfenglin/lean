import KahlerRigidity.CheegerColding.LinearUniformization
import KahlerRigidity.CheegerColding.Amplification
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Algebraic dependence above the dimension threshold

A fixed tuple of n holomorphic functions of growth at most d gives
independent polynomial coordinates. Over these coordinates, an arbitrary
polynomial-growth function satisfies a relation of degree at most d^n.
The degree bound is uniform in the growth order of the extra function.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter MeasureTheory Metric Set MvPolynomial
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.CheegerColding

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
local notation "E" => Fin n → ℂ

/-- Compare the top coefficients of the two Hilbert bounds.
The additive growth loss b is independent of the polynomial degree l. -/
theorem bound_of_amplification {k b : ℕ}
    (h : ∀ l : ℕ, k * N₁ n l ≤ N₁ n (d*l+b)) : k ≤ d^n := by
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hh (l : ℕ) (hl : 0 < l) :
      (k : ℝ) ≤ ((d : ℝ) + ((n:ℝ) + b) / l)^n := by
    have ht : (k : ℝ) * ((l:ℝ)^n / n.factorial) ≤
        ((↑(n+(d*l+b)) : ℝ)^n) / n.factorial := by
      have hu := (Nat.choose_le_pow_div (α := ℝ) n (n+(d*l+b)))
      have hv := (Nat.pow_le_choose (α := ℝ) n (n+l))
      rw [Nat.choose_symm_add, show n+l+1-n = l+1 by omega] at hv
      rw [Nat.choose_symm_add] at hu
      refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ hv) (Nat.cast_nonneg k))
        (le_trans ?_ hu)
      · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (Nat.cast_le.mpr (Nat.le_succ _)) _) hfac.le
      · exact_mod_cast h l
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right hfac] at ht
    have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
    rw [← mul_le_mul_iff_left₀ (pow_pos hl' n), ← mul_pow, add_mul,
      div_mul_cancel₀ _ hl'.ne']
    push_cast at ht
    simpa only [add_left_comm] using ht
  have hz : Tendsto (fun l : ℕ => ((n:ℝ) + b) / l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := ((tendsto_const_nhds (x := (d:ℝ))).add hz).pow n
  rw [add_zero] at hl
  have : (k:ℝ) ≤ (d:ℝ)^n := ge_of_tendsto hl
    ((eventually_gt_atTop 0).mono hh)
  exact_mod_cast this

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
/-- Multiplication adds the two possibly different growth orders. -/
theorem growth_product {e : ℕ} {f g : X → ℂ}
    (hf : f ∈ O n p d) (hg : g ∈ O n p e) : f*g ∈ O n p (d+e) := by
  obtain ⟨ha,M,hM,hb⟩ := mem_growthSpace.mp hf
  obtain ⟨ha',N,hN,hb'⟩ := mem_growthSpace.mp hg
  refine mem_growthSpace.mpr ⟨(holomorphicAlgebra n).mul_mem ha ha',M*N,
    mul_nonneg hM hN,fun y => ?_⟩
  rw [Pi.mul_apply,norm_mul,pow_add,mul_mul_mul_comm M N]
  exact mul_le_mul (hb y) (hb' y) (norm_nonneg _) (by positivity)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem growth_power {g : X → ℂ} (hg : g ∈ O n p d) (i : ℕ) :
    g^i ∈ O n p (d*i) := by
  induction i with
  | zero =>
    rw [pow_zero, mul_zero]
    exact mem_growthSpace.mpr ⟨(holomorphicAlgebra n).one_mem,1,one_pos.le,by simp⟩
  | succ i hi =>
    rw [pow_succ, Nat.mul_succ]
    exact growth_product hi hg

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
/-- The polynomial part of a coefficient in the growth filtration. -/
theorem polynomial_growth {f : X → E}
    (hf : ∀ j, (fun y => f y j) ∈ O n p d)
    {l : ℕ} (P : restrictTotalDegree (Fin n) ℂ l) :
    (fun y => eval (f y) P.val) ∈ O n p (d*l) := by
  obtain ⟨M,hM,hb⟩ := growth_of_polynomial ((mem_restrictTotalDegree ..).mp P.property)
  have hu (j : Fin n) : HasGrowth p d (fun y => f y j) := (hf j).2
  unfold HasGrowth at hu
  choose C hC hbound using hu
  let B := ∑ j, C j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hC j
  refine mem_growthSpace.mpr ⟨?_,M*(1+B)^l,by positivity,?_⟩
  · exact (mdifferentiable_iff_differentiable.mpr
      ((AnalyticOnNhd.eval_mvPolynomial P.val).contDiff (n := 1) |>.differentiable one_ne_zero)).comp
        (differentiable_of_coordinates hf)
  intro y
  refine (hb (f y)).trans ?_
  rw [dist_zero_left,pow_mul,mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hM
  rw [add_mul,one_mul]
  refine add_le_add (one_le_pow₀ (by simp)) ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_)
  intro j
  exact (hbound j y).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ j)) (by positivity))

/-- At one regular point a fixed tuple already provides n algebraically
independent polynomial-growth functions on the whole manifold. -/
theorem independent_of_regular {f : X → E}
    (hf : ∀ j, (fun y => f y j) ∈ O n p d)
    {x : X} (hreg : x ∈ HolomorphicImage.regular f) :
    AlgebraicIndependent ℂ (fun j y => f y j) := by
  rw [algebraicIndependent_iff_injective_aeval]
  intro P Q he
  have ho : f '' univ ∈ 𝓝 (f x) :=
    HolomorphicImage.image_mem_nhds (differentiable_of_coordinates hf) hreg univ_mem
  have he' : (fun z => eval z P) =ᶠ[𝓝 (f x)] fun z => eval z Q := by
    filter_upwards [ho] with z hz
    obtain ⟨y,_,rfl⟩ := hz
    have hy := congrArg (Pi.evalAlgHom ℂ (fun _ : X => ℂ) y) he
    rw [← AlgHom.comp_apply,← AlgHom.comp_apply,comp_aeval] at hy
    exact hy
  have hall := (AnalyticOnNhd.eval_mvPolynomial P).eq_of_eventuallyEq
    (AnalyticOnNhd.eval_mvPolynomial Q) he'
  exact MvPolynomial.funext fun z => congrFun hall z

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
/-- More than d^n polynomial-growth functions always admit a nontrivial
linear relation with polynomial coefficients in the fixed tuple f. -/
theorem dependence_over_tuple {b k : ℕ} {f : X → E} {u : Fin k → X → ℂ}
    (hf : ∀ j, (fun y => f y j) ∈ O n p d)
    (hu : ∀ i, u i ∈ O n p b) (hk : d^n < k)
    (hfin : ∀ l : ℕ, FiniteDimensional ℂ (O n p l))
    (hbound : ∀ l : ℕ, Module.finrank ℂ (O n p l) ≤ N₁ n l) :
    ∃ P : Fin k → MvPolynomial (Fin n) ℂ, P ≠ 0 ∧
      ∀ y, ∑ i, eval (f y) (P i) * u i y = 0 := by
  classical
  by_contra! hn
  apply hk.not_ge
  apply bound_of_amplification (b := b)
  intro l
  let := hfin (d*l+b)
  let T : (Fin k → restrictTotalDegree (Fin n) ℂ l) →ₗ[ℂ] O n p (d*l+b) :=
    { toFun := fun P => ⟨∑ i, (fun y => eval (f y) (P i).val) * u i,
        Submodule.sum_mem _ fun i _ => growth_product (polynomial_growth hf (P i)) (hu i)⟩
      map_add' := by
        intro P Q
        apply Subtype.ext
        funext y
        simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_apply, Pi.mul_apply,
          map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c P
        apply Subtype.ext
        funext y
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
          Finset.sum_apply, Pi.mul_apply, smul_eval, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro P he
    have hz : (fun i => (P i).val) = 0 := by
      by_contra hne
      obtain ⟨y,hy⟩ := hn _ hne
      apply hy
      have hh := congrFun (congrArg Subtype.val he) y
      simpa only [T,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.mul_apply,
        Submodule.coe_zero,Pi.zero_apply] using hh
    exact funext fun i => Subtype.ext (congrFun hz i)
  have h := (LinearMap.finrank_le_finrank_of_injective hinj).trans (hbound _)
  simpa only [Module.finrank_pi_fintype, finrank_degree_le, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, N₁] using h

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
/-- Applying the dimension comparison to powers gives a polynomial
equation of uniformly bounded degree in the last variable. -/
theorem algebraic_over_tuple {b : ℕ} {f : X → E} {g : X → ℂ}
    (hf : ∀ j, (fun y => f y j) ∈ O n p d)
    (hg : g ∈ O n p b)
    (hfin : ∀ l : ℕ, FiniteDimensional ℂ (O n p l))
    (hbound : ∀ l : ℕ, Module.finrank ℂ (O n p l) ≤ N₁ n l) :
    ∃ P : Fin (d^n+1) → MvPolynomial (Fin n) ℂ, P ≠ 0 ∧
      ∀ y, ∑ i, eval (f y) (P i) * g y ^ i.val = 0 := by
  let u := fun i : Fin (d^n+1) => g^i.val
  have hu (i : Fin (d^n+1)) : u i ∈ O n p (b*d^n) := by
    apply growth_mono (Nat.mul_le_mul_left b (Nat.le_of_lt_succ i.isLt))
    exact growth_power hg _
  obtain ⟨P,hP,he⟩ := dependence_over_tuple hf hu (Nat.lt_succ_self _) hfin hbound
  exact ⟨P,hP,by simpa only [u,Pi.pow_apply] using he⟩

/-- A polynomial relation bounds the number of distinct values of g on
the regular sheets of *every* fiber.  Even if every coefficient vanishes
over the specified value, the regular sheets persist under perturbation. -/
theorem regular_fiber_bound {k r : ℕ} {f : X → E} {g : X → ℂ} {a : Fin k → X}
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) f) (hg : Continuous g)
    {P : Fin (r+1) → MvPolynomial (Fin n) ℂ} (hP : P ≠ 0)
    (he : ∀ y, ∑ i, eval (f y) (P i) * g y ^ i.val = 0)
    {z : E} (hz : ∀ i, f (a i) = z) (hr : ∀ i, a i ∈ HolomorphicImage.regular f)
    (hinj : Function.Injective (g ∘ a)) : k ≤ r := by
  classical
  let U := fun i => {x : X | ∀ j, i ≠ j →
    dist (g (a i)) (g x) < dist (g (a i)) (g (a j)) / 2}
  have hU (i : Fin k) : U i ∈ 𝓝 (a i) := by
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => False.elim (h hij)
    have hne : g (a i) ≠ g (a j) := hinj.ne hij
    have hpos := half_pos (dist_pos.mpr hne)
    filter_upwards [hg.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hpos)] with x hx
    intro _
    exact (dist_comm _ _).trans_lt (mem_ball.mp hx)
  have hv : ∀ᶠ w in 𝓝 z, ∀ i, w ∈ f '' U i := by
    refine eventually_all.mpr fun i => ?_
    rw [← hz i]
    exact HolomorphicImage.image_mem_nhds hf (hr i) (hU i)
  by_contra! hkr
  apply hP
  funext j
  have hh : (fun w => eval w (P j)) =ᶠ[𝓝 z] fun w => eval w (0 : MvPolynomial (Fin n) ℂ) := by
    filter_upwards [hv] with w hw
    choose x hx hx' using hw
    let Q : Polynomial ℂ :=
      ∑ i, Polynomial.C (eval w (P i)) * Polynomial.X ^ i.val
    have hcoeff : Q.coeff j.val = eval w (P j) := by
      simp only [Q,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Fin.val_inj]
      simp
    have hdeg : Q.natDegree ≤ r := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      exact Nat.le_of_lt_succ i.isLt
    have hQ : Q = 0 := by
      by_contra hn
      have hroot (i : Fin k) : g (x i) ∈ Q.roots.toFinset := by
        rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot.def]
        have hi := he (x i)
        rw [hx' i] at hi
        simpa only [Q,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
          Polynomial.eval_pow,Polynomial.eval_X] using hi
      have hsep : Function.Injective (fun i => g (x i)) := by
        intro i j hij
        by_contra hne
        have hi := hx i j hne
        have hj := hx j i (Ne.symm hne)
        change g (x i) = g (x j) at hij
        rw [hij] at hi
        rw [dist_comm (g (a j)) (g (a i)),dist_comm (g (a j)) (g (x j))] at hj
        linarith only [hi,hj,dist_triangle (g (a i)) (g (x j)) (g (a j))]
      have hc := Fintype.card_le_of_injective
        (fun i => (⟨g (x i), hroot i⟩ : ↥Q.roots.toFinset))
        (fun i j h => hsep (congrArg Subtype.val h))
      rw [Fintype.card_fin,Fintype.card_coe] at hc
      exact hkr.not_ge (hc.trans (Q.roots.toFinset_card_le.trans
        ((Polynomial.card_roots' Q).trans hdeg)))
    rw [← hcoeff,hQ,Polynomial.coeff_zero,map_zero]
  have hall := (AnalyticOnNhd.eval_mvPolynomial (P j)).eq_of_eventuallyEq
    (AnalyticOnNhd.eval_mvPolynomial 0) hh
  exact MvPolynomial.funext fun w => congrFun hall w

/-- One element of a complex linear space suffices to distinguish any
finite tuple already distinguished pairwise by that space. -/
theorem separating_element {Y : Type*} {k : ℕ} {a : Fin k → Y} {V : Submodule ℂ (Y → ℂ)}
    (hsep : ∀ i j, i ≠ j → ∃ g ∈ V, g (a i) ≠ g (a j)) :
    ∃ g ∈ V, Function.Injective (g ∘ a) := by
  let I := {u : Fin k × Fin k // u.1 ≠ u.2}
  let L : I → Module.Dual ℂ (Y → ℂ) := fun u =>
    LinearMap.proj (R := ℂ) (φ := fun _ : Y => ℂ) (a u.val.1) - LinearMap.proj (R := ℂ) (φ := fun _ : Y => ℂ) (a u.val.2)
  have hL (u : I) : ∃ g ∈ V, L u g ≠ 0 := by
    obtain ⟨g,hg,hn⟩ := hsep u.val.1 u.val.2 u.property
    exact ⟨g,hg,sub_ne_zero.mpr hn⟩
  obtain ⟨g,hg,hg'⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists V L hL
  refine ⟨g,hg,?_⟩
  intro i j he
  by_contra hn
  exact hg' ⟨(i,j),hn⟩ (sub_eq_zero.mpr he)

namespace HolomorphicImage

set_option backward.isDefEq.respectTransparency false in
/-- On a chart the regular set is the nonvanishing locus of a single
analytic function. The determinant itself need not be global. -/
private theorem chart_equation {f : X → E} (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) f)
    (p : X) :
    ∃ u : E → ℂ, AnalyticOnNhd ℂ u (chartAt E p).target ∧
      ∀ x ∈ (chartAt E p).source, x ∈ regular f ↔ u (chartAt E p x) ≠ 0 := by
  let e := chartAt E p
  let F := f ∘ e.symm
  let A := fun z => fderiv ℂ F z
  refine ⟨fun z => LinearMap.det (A z).toLinearMap,?_,?_⟩
  · have hdet : (fun z => LinearMap.det (A z).toLinearMap) = fun z =>
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ j, A z (Pi.single j 1) (σ j) := by
      funext z
      rw [← LinearMap.det_toMatrix', Matrix.det_apply]
      simp only [Units.smul_def, zsmul_eq_mul, LinearMap.toMatrix'_apply]
      rfl
    rw [hdet]
    intro z hz
    refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
    refine Finset.analyticAt_fun_prod _ fun j _ => ?_
    let L : E →L[ℂ] ℂ := ContinuousLinearMap.proj (σ j)
    let T : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E (Pi.single j 1)
    exact (L.analyticAt _).comp
      ((T.analyticAt _).comp (analytic_in_chart hf p z hz).fderiv)
  intro x hx
  have hy := e.map_source hx
  have hi : (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) e.symm (e x)).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℂ,E)) (x := p)
      ((extChartAt 𝓘(ℂ,E) p).map_source (by simpa only [extChartAt_source] using hx :
        x ∈ (extChartAt 𝓘(ℂ,E) p).source))
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact h
  have hm := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ,E)) (e := e) (chart_mem_atlas _ _) hy
  let L := (A (e x)).toLinearMap
  have hinv : LinearMap.det L ≠ 0 ↔ (A (e x)).IsInvertible := by
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
    exact ⟨fun h => ⟨(LinearEquiv.ofBijective L
      ⟨h,LinearMap.injective_iff_surjective.mp h⟩).toContinuousLinearEquiv,rfl⟩,
      fun h => h.injective⟩
  change x ∈ regular f ↔ LinearMap.det L ≠ 0
  rw [hinv]
  change _ ↔ (fderiv ℂ (f ∘ e.symm) (e x)).IsInvertible
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hf _) hm]
  obtain ⟨B,hB⟩ := hi
  rw [← hB, ContinuousLinearMap.isInvertible_comp_equiv]
  change _ ↔ (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) f (e.symm (e x))).IsInvertible
  rw [e.left_inv hx]
  rfl

/-- A fixed holomorphic tuple regular at one point is regular on a dense
open set. In particular, the tuple does not depend on the test open set. -/
theorem regular_dense [ConnectedSpace X] {f : X → E}
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) f)
    (hne : (regular f).Nonempty) : Dense (regular f) := by
  apply dense_iff_closure_eq.mpr
  apply IsClopen.eq_univ _ (hne.mono subset_closure)
  refine ⟨isClosed_closure, isOpen_iff_mem_nhds.mpr ?_⟩
  intro p hp
  obtain ⟨u,hu,he⟩ := chart_equation hf p
  let e := chartAt E p
  have hs : p ∈ e.source := mem_chart_source _ _
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hs))
  have hv : ∀ᶠ y in 𝓝 p, y ∈ e.source ∧ e y ∈ ball (e p) r :=
    (e.open_source.eventually_mem hs).and
      ((e.continuousAt hs).preimage_mem_nhds (ball_mem_nhds _ hr))
  obtain ⟨a,⟨ha,ha'⟩,ha''⟩ := mem_closure_iff_nhds.mp hp _ hv
  filter_upwards [hv] with y hy
  by_contra hn
  have hz : u =ᶠ[𝓝 (e y)] fun _ => 0 := by
    have hh : e.symm (e y) ∈ (closure (regular f))ᶜ := by rw [e.left_inv hy.1]; exact hn
    filter_upwards [e.open_target.mem_nhds (e.map_source hy.1),
      (e.symm.continuousAt (e.map_source hy.1)).preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hh)] with z hz hz'
    by_contra hu'
    apply hz'
    apply subset_closure
    rw [he _ (e.map_target hz)]
    rwa [e.right_inv hz]
  have hzero := (hu.mono hb).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (e p) r).isPreconnected hy.2 hz
  exact ((he a ha).mp ha'') (hzero ha')

end HolomorphicImage

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
/-- Finitely many pairs require only one growth order and a single
separating function, even if their individual orders are unrelated. -/
theorem separating_polynomial {k : ℕ} {a : Fin k → X}
    (hsep : ∀ i j, i ≠ j → ∃ l : ℕ, ∃ g ∈ O n p l, g (a i) ≠ g (a j)) :
    ∃ b : ℕ, ∃ g ∈ O n p b, Function.Injective (g ∘ a) := by
  classical
  let I := {u : Fin k × Fin k // u.1 ≠ u.2}
  choose b g hg hn using fun u : I => hsep u.val.1 u.val.2 u.property
  refine ⟨Finset.univ.sup b, separating_element ?_⟩
  intro i j hij
  let u : I := ⟨(i,j),hij⟩
  exact ⟨g u,growth_mono (Finset.le_sup (Finset.mem_univ u)) (hg u),hn u⟩

end KahlerRigidity.CheegerColding

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/-- Under the hypotheses of Theorem 1.9 a single tuple of growth order d
gives algebraically independent coordinates with the following bounds.
Every polynomial-growth function satisfies a polynomial relation of degree
at most d^n over these coordinates. On each fiber, polynomial-growth
functions distinguish at most d^n regular sheets, including fibers over
exceptional values of the coefficients. -/
theorem high_growth_coordinates
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ f : X → Fin n → ℂ, (∀ j, (fun y => f y j) ∈ O n p d) ∧
      IsOpen (HolomorphicImage.regular f) ∧ Dense (HolomorphicImage.regular f) ∧
      AlgebraicIndependent ℂ (fun j y => f y j) ∧
      (∀ b : ℕ, ∀ u ∈ O n p b, ∃ P : Fin (d^n+1) → MvPolynomial (Fin n) ℂ, P ≠ 0 ∧
        ∀ y, ∑ i, eval (f y) (P i) * u y ^ i.val = 0) ∧
      ∀ (k : ℕ) (a : Fin k → X) (z : Fin n → ℂ),
        (∀ i, f (a i) = z) → (∀ i, a i ∈ HolomorphicImage.regular f) →
        (∀ i j, i ≠ j → ∃ b : ℕ, ∃ u ∈ O n p b, u (a i) ≠ u (a j)) → k ≤ d^n := by
  let _ := noncompact_of_threshold hsize
  have ht := (K.estimates ha (by omega) hc hd hb).1
  obtain ⟨x,f,_,hf,hreg⟩ := full_source_rank ht
    (fun z => smooth_control hd z (ha z).1) hsize isOpen_univ ⟨p,Set.mem_univ p⟩
  have hfin := K.finite_O ha hc hd (fun x u _ => K.sectional_nonneg hb x u) p
  have hbound := K.dimension_le ha hc hd (fun x u _ => K.sectional_nonneg hb x u) p
  have hdiff := differentiable_of_coordinates hf
  refine ⟨f,hf,HolomorphicImage.regular_open hdiff,
    HolomorphicImage.regular_dense hdiff ⟨x,hreg⟩,independent_of_regular hf (x := x) hreg,
    fun _ _ hu => algebraic_over_tuple hf hu hfin hbound,?_⟩
  intro k a z hz hr hsep
  obtain ⟨b,u,hu,hi⟩ := separating_polynomial hsep
  obtain ⟨P,hP,he⟩ := algebraic_over_tuple hf hu hfin hbound
  exact regular_fiber_bound hdiff
    (show MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) u from hu.1).continuous hP he hz hr hi

end KahlerRigidity.Liu.ParallelComplexStructure
