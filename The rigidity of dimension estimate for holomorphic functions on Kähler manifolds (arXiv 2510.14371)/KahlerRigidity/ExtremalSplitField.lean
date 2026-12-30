import KahlerRigidity.ExtremalSplitContinuation
import KahlerRigidity.ExtremalSplitKernel

/-!
# A nonzero global parallel field from an extremal

Each jet at a point where the function is nonzero has a nonzero
contraction, by Euler's identity. At the top degree the covariant
derivative vanishes. The image of this parallel tensor has locally
parallel extensions and hence admits continuation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit

open PoincareMT PoincareMT.LeviCivitaData MeasureTheory
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 m)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 m)


open Liu Liu.ParallelComplexStructure

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y

open Bundle

theorem Potential.nonzero_jet (P : Potential D)
    {u : X → ℝ} (hu : ContMDiff IR R ∞ u)
    (hn : ∀ x, P.Local (D.gradient u) x) {d : ℕ}
    (he : ∀ x, mvfderiv IR u x (P.W x) = d * u x)
    {x : X} (hx : u x ≠ 0) (k : ℕ) (hk : k ≤ d) :
    ∃ v, jet D u k x v ≠ 0 := by
  induction k with
  | zero => exact ⟨Fin.elim0,hx⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih (by omega)
    have hpos : (k:ℝ) < d := by exact_mod_cast Nat.lt_of_succ_le hk
    refine ⟨Fin.cons (P.W x) v,?_⟩
    rw [jet,P.homogeneous_jet hu hn he k x v]
    exact mul_ne_zero (sub_pos.mpr hpos).ne' hv

theorem admissible_nonzero {k : ℕ} {T : CovariantTensorEvaluation m X (k+1)}
    (hT : IsSmoothCovariantTensor T) {x : X} {v : Fin (k+1) → TX x}
    (hv : T x v ≠ 0) :
    ∃ w : TX x, Admissible (g := g) T x w ∧ w ≠ 0 := by
  let : FiniteDimensional ℝ (TX x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : X → Type _) x
  let L : TX x →L[ℝ] ℝ := (firstLinear hT x (Fin.tail v)).toContinuousLinearMap
  obtain ⟨w,hw⟩ := (g.inner_isInvertible x).surjective L
  have he (a : TX x) : g.inner x w a = T x (Fin.cons a (Fin.tail v)) :=
    DFunLike.congr_fun hw a
  refine ⟨w,⟨Fin.tail v,he⟩,fun hz => hv ?_⟩
  have he' := he (v 0)
  rwa [Fin.cons_self_tail,hz,map_zero,zero_apply,eq_comm] at he'

theorem Potential.nonzero_field [SimplyConnectedSpace X] (P : Potential D)
    (hc : P.Coercive) {u : X → ℝ} (hu : ContMDiff IR R ∞ u)
    (hn : ∀ x, P.Local (D.gradient u) x) {d : ℕ} (hd : 0 < d)
    (he : ∀ x, mvfderiv IR u x (P.W x) = d * u x)
    {x : X} (hx : u x ≠ 0) :
    ∃ W : TM, ContMDiff IR ((IR).prod IR) ∞ (T% W) ∧
      (∀ y a, D.connection W y a = 0) ∧ W x ≠ 0 := by
  obtain _|k := d
  · exact (Nat.lt_irrefl 0 hd).elim
  obtain ⟨v,hv⟩ := P.nonzero_jet hu hn he hx _ le_rfl
  have hT := jet_smooth D hu (k+1)
  obtain ⟨w,hw,hw'⟩ := admissible_nonzero (g := g) hT hv
  obtain ⟨W,hW,hpar,hWx⟩ := Admissible.exists_parallel P hc hT
    (P.supported_jet hu hn _) (P.parallel_top_jet hc hu hn he) x w hw
  exact ⟨W,hW,hpar,by rwa [hWx]⟩

section Sharp

variable {r : ℕ} {Y : Type*} [MetricSpace Y] [ConnectedSpace Y] [NoncompactSpace Y]
  [SimplyConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin (r+1))) Y] [IsManifold (𝓡 (r+1)) ∞ Y]
  {G : RiemannianMetric (r+1) Y} {A : LeviCivitaData G}

theorem parallel_of_sharp (K : ParallelComplexStructure A)
    (hb : K.NonnegativeBisectional) (hm : 0 < r) (hc : MetricComplete G)
    (hd : ∀ x y, dist x y = (G.edist x y).toReal)
    {u v : Y → ℝ} (hu : ContMDiff (𝓡 (r+1)) R ∞ u) (hv : ContMDiff (𝓡 (r+1)) R ∞ v)
    (hcr : K.IsCR u v) {d : ℕ} (hd' : 0 < d) {C : ℝ} (hC : 0 < C)
    {p : Y} (hbu : ∀ x, |u x| ≤ C * dist p x ^ d)
    (hbv : ∀ x, |v x| ≤ C * dist p x ^ d)
    {x : Y} (hx : u x ≠ 0 ∨ v x ≠ 0) :
    ∃ W : (y : Y) → TangentSpace (𝓡 (r+1)) y,
      ContMDiff (𝓡 (r+1)) ((𝓡 (r+1)).prod (𝓡 (r+1))) ∞ (T% W) ∧
      (∀ y a, A.connection W y a = 0) ∧ W x ≠ 0 := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨f,hf,hl,⟨M,hM⟩,he⟩ := exists_log_density K hb hm hc hd hu hv hcr hC hbu hbv
  let P : Potential A := ⟨K,hb,f,hf,hl⟩
  have hco := P.coercive hc hd hM
  rcases hx with h|h
  · refine P.nonzero_field hco hu (fun y => ⟨gradient_reg A (Eventually.of_forall hu),
      Eventually.of_forall fun z => (he z).1⟩) hd' (fun y => ?_) h
    rw [P.W_eq]
    exact (he y).2.1
  · refine P.nonzero_field hco hv (fun y => ⟨gradient_reg A (Eventually.of_forall hv),
      Eventually.of_forall fun z => ?_⟩) hd' (fun y => ?_) h
    · rw [K.gradient_im hcr]
      exact null_rotate K hf hl one_pos (he z).1
    · rw [P.W_eq]
      exact (he y).2.2

end Sharp

end KahlerRigidity.ExtremalSplit
