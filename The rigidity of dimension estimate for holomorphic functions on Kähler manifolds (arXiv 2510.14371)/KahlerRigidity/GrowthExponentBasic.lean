import KahlerRigidity.GrowthNormal
import KahlerRigidity.LiuRatios
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Filtration by real polynomial growth orders

The maximum modulus inequality at the infimum makes the degree an
attained exponent. Consequently every jump of the filtration raises
the dimension of a subspace of the fixed integer growth space.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter Real
open scoped Topology

namespace KahlerRigidity.Liu.GrowthApproximation
open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}

/-- Polynomial growth with a prescribed real exponent. -/
def realGrowth (A : Subalgebra ℂ (X → ℂ)) (p : X) (α : ℝ) :
    Submodule ℂ (X → ℂ) where
  carrier := {f | f ∈ A ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖f y‖ ≤ M * (1 + dist p y) ^ α}
  zero_mem' := ⟨A.zero_mem,0,le_rfl,by simp⟩
  add_mem' := by
    rintro f g ⟨hf,M,hM,hf'⟩ ⟨hg,N,hN,hg'⟩
    refine ⟨A.add_mem hf hg,M+N,add_nonneg hM hN,fun y => ?_⟩
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf' y) (hg' y))
  smul_mem' := by
    rintro c f ⟨hf,M,hM,hf'⟩
    refine ⟨A.smul_mem hf c,‖c‖*M,mul_nonneg (norm_nonneg _) hM,fun y => ?_⟩
    rw [Pi.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf' y) (norm_nonneg _)

theorem mem_realGrowth (ha : 0 ≤ α) :
    f ∈ realGrowth A p α ↔ f ∈ A ∧ α ∈ exponents p f :=
  ⟨fun h => ⟨h.1,ha,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem realGrowth_nat (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) :
    realGrowth A p d = growthSpace A p d := by
  ext f
  rw [mem_realGrowth (Nat.cast_nonneg _),mem_growthSpace]
  simp only [exponents,mem_ofPred_eq,Nat.cast_nonneg,true_and,rpow_natCast,HasGrowth]

theorem realGrowth_mono (A : Subalgebra ℂ (X → ℂ)) (p : X) :
    Monotone (realGrowth A p) := by
  rintro a b hab f ⟨hf,M,hM,hf'⟩
  refine ⟨hf,M,hM,fun y => (hf' y).trans (mul_le_mul_of_nonneg_left ?_ hM)⟩
  exact rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right dist_nonneg) hab

theorem degree_le (ha : α ∈ exponents p f) : sInf (exponents p f) ≤ α :=
  csInf_le ⟨0,fun _ h => h.1⟩ ha

theorem degree_nonneg (hg : (exponents p f).Nonempty) : 0 ≤ sInf (exponents p f) :=
  le_csInf hg (fun _ h => h.1)

/-- Exactly the jumps of the real filtration up through integer order d. -/
def growthSpectrum (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) : Set ℝ :=
  {α | ∃ f ∈ growthSpace A p d, f ≠ 0 ∧ sInf (exponents p f) = α}

theorem growthSpectrum.range (h : α ∈ growthSpectrum A p d) :
    0 ≤ α ∧ α ≤ (d:ℝ) := by
  obtain ⟨f,hf,_,rfl⟩ := h
  have hg := HasGrowth.mem_exponents hf.2
  exact ⟨degree_nonneg ⟨_,hg⟩,degree_le hg⟩

theorem zero_mem_growthSpectrum (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) :
    0 ∈ growthSpectrum A p d := by
  have hc : (0:ℝ) ∈ exponents p (1 : X → ℂ) := ⟨le_rfl,1,zero_le_one,by simp⟩
  refine ⟨1,?_,fun h => one_ne_zero (congrFun h p : (1:ℂ) = 0),
    le_antisymm (degree_le hc) (degree_nonneg ⟨_,hc⟩)⟩
  rw [← realGrowth_nat]
  exact realGrowth_mono A p (Nat.cast_nonneg _) ((mem_realGrowth le_rfl).mpr ⟨A.one_mem,hc⟩)

theorem realGrowth_zero (hg : UniformGradient A) (hf : f ∈ realGrowth A p 0) :
    ∀ x, f x = f p := by
  obtain ⟨C,hC,h⟩ := hg
  obtain ⟨ha,M,hM,hf⟩ := hf
  simp only [rpow_zero,mul_one] at hf
  intro x
  apply dist_le_zero.mp
  have ht : Tendsto (fun r : ℝ => C * (M+1) * (dist x p / r)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ))
      (a := dist x p)).const_mul (C*(M+1))
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (dist p x)] with r hr hx
  exact h p f ha r _ hr (by positivity) (fun y _ => (hf y).trans (le_add_of_nonneg_right
    zero_le_one)) x p hx (by simpa using hr.le)

variable [ProperSpace X]

theorem degree_mem (ht : ThreeCircle p A) (hf : f ∈ A) (hc : Continuous f)
    (hn : f ≠ 0) (hg : (exponents p f).Nonempty) :
    sInf (exponents p f) ∈ exponents p f := by
  refine ⟨degree_nonneg hg,maxModulus p f 1,modulus_nonneg p hc zero_lt_one,fun y => ?_⟩
  have hr : 1 ≤ 1+dist p y := le_add_of_nonneg_right dist_nonneg
  have hr' := zero_lt_one.trans_le hr
  refine ((maxModulus_spec p hc hr').2 y (le_add_of_nonneg_left zero_le_one)).trans ?_
  have hb := ratio_antitone_degree ht hf hc hn hg (mem_Ioi.mpr zero_lt_one)
    (mem_Ioi.mpr hr') hr
  dsimp only at hb
  rw [one_rpow,div_one,div_le_iff₀ (rpow_pos_of_pos hr' _)] at hb
  exact hb

theorem growth_rank_lt [FiniteDimensional ℂ (growthSpace A p d)]
    (ht : ThreeCircle p A) (hc : ∀ g ∈ A, Continuous g)
    (ha : 0 ≤ α) (hb : β ∈ growthSpectrum A p d) (hab : α < β) :
    Module.finrank ℂ (realGrowth A p α) < Module.finrank ℂ (realGrowth A p β) := by
  have hle : realGrowth A p β ≤ growthSpace A p d := by
    rw [← realGrowth_nat]
    exact realGrowth_mono A p (growthSpectrum.range hb).2
  let _ := Submodule.finiteDimensional_of_le hle
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (realGrowth_mono A p hab.le) ?_
  obtain ⟨f,hf,hn,rfl⟩ := hb
  have he := degree_mem ht hf.1 (hc _ hf.1) hn ⟨_,HasGrowth.mem_exponents hf.2⟩
  intro hh
  exact hab.not_ge (degree_le ((mem_realGrowth ha).mp
    (hh ((mem_realGrowth he.1).mpr ⟨hf.1,he⟩))).2)

theorem finite_growthSpectrum [FiniteDimensional ℂ (growthSpace A p d)]
    (ht : ThreeCircle p A) (hc : ∀ g ∈ A, Continuous g) :
    (growthSpectrum A p d).Finite := by
  let N := fun a => Module.finrank ℂ (realGrowth A p a)
  have hs : StrictMonoOn N (growthSpectrum A p d) :=
    fun _ ha _ hb hab => growth_rank_lt ht hc (growthSpectrum.range ha).1 hb hab
  refine Set.Finite.of_injOn ?_ hs.injOn (finite_Iic (Module.finrank ℂ (growthSpace A p d)))
  intro a ha
  apply Submodule.finrank_mono
  rw [← realGrowth_nat]
  exact realGrowth_mono A p (growthSpectrum.range ha).2

/-- The summands are indexed by the finite, ordered set of real degrees.
The estimate in the last field is simultaneous over each entire summand. -/
structure GrowthSplitting (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) where
  degrees : Finset ℝ
  space : ℝ → Submodule ℂ (X → ℂ)
  proj : ℝ → growthSpace A p d →ₗ[ℂ] (X → ℂ)
  proj_mem : ∀ α ∈ degrees, ∀ f, proj α f ∈ space α
  sum_proj : ∀ f, ∑ α ∈ degrees, proj α f = (f : X → ℂ)
  le : ∀ α ∈ degrees, space α ≤ growthSpace A p d
  nonneg : ∀ α ∈ degrees, 0 ≤ α
  bounded : ∀ α ∈ degrees, α ≤ (d:ℝ)
  spectrum : ∀ α, α ∈ degrees ↔ α ∈ growthSpectrum A p d
  zero_mem : 0 ∈ degrees
  zero_space : ∀ f, f ∈ space 0 ↔ ∀ x, f x = f p
  degree : ∀ α ∈ degrees, ∀ f ∈ space α, f ≠ 0 → sInf (exponents p f) = α
  filtered : ∀ α : ℝ, 0 ≤ α → α ≤ (d:ℝ) →
    realGrowth A p α = ⨆ β ∈ degrees, ⨆ (_ : β ≤ α), space β
  independent : ∀ v : ℝ → X → ℂ, (∀ α ∈ degrees, v α ∈ space α) →
    ∑ α ∈ degrees, v α = 0 → ∀ α ∈ degrees, v α = 0
  uniform : ∀ α ∈ degrees, ∀ t : ℝ, 0 < t → ∀ᶠ R : ℝ in atTop,
    ∀ f ∈ space α, maxModulus p f (t*R) ≤ 2 * t^α * maxModulus p f R

end KahlerRigidity.Liu.GrowthApproximation
