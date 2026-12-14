import KahlerRigidity.CheegerColding.Nets
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Sequences

/-!
# Existence of a pointed limit at infinity

A countable family of uniformly finite nets is enough. Extract a common
subsequence of the distance matrices, complete the limiting pseudometric
space of labels, and transfer finite nets to the completion. The construction
proves properness and yields pointed approximations with the original
basepoint fixed. It uses no regular-point or volume convergence theorem.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter MeasureTheory Metric UniformSpace
open scoped Topology

variable {X Z : Type*} [MetricSpace X] [MetricSpace Z] {ι : Type}

/-- A diagonal limit of countably many uniformly bounded rescaled distances.
The label set may have zero limiting distances, so we take the separated
completion of the resulting pseudometric space. -/
private theorem matrix_model [Countable ι] (p : X) (u : ℕ → ι → X) (r : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hb : ∀ a, ∃ C : ℝ, ∀ i, dist (u i a) p / r i ≤ C) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompleteSpace Z) (v : ι → Z),
      DenseRange v ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a b,
        Tendsto (fun i => dist (u (φ i) a) (u (φ i) b) / r (φ i)) atTop
          (𝓝 (dist (v a) (v b))) := by
  choose C hC using hb
  let M := fun (i : ℕ) (a : ι × ι) => dist (u i a.1) (u i a.2) / r i
  have hK := isCompact_univ_pi (fun a : ι × ι => isCompact_closedBall (0 : ℝ) (C a.1 + C a.2))
  obtain ⟨D,_,φ,hφ,ht⟩ := hK.tendsto_subseq (x := M) (by
    intro i a _
    have hle := div_le_div_of_nonneg_right (dist_triangle (u i a.1) p (u i a.2)) (hr i).le
    rw [add_div,dist_comm p] at hle
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg dist_nonneg (hr i).le)]
    exact hle.trans (add_le_add (hC a.1 i) (hC a.2 i)))
  have hd (a b : ι) : Tendsto (fun i => dist (u (φ i) a) (u (φ i) b) / r (φ i))
      atTop (𝓝 (D (a,b))) := tendsto_pi_nhds.mp ht (a,b)
  let : PseudoMetricSpace ι := {
    dist := fun a b => D (a,b)
    dist_self := fun a => tendsto_nhds_unique (hd a a) (by simp)
    dist_comm := fun a b => tendsto_nhds_unique (hd a b) (by simpa only [dist_comm] using hd b a)
    dist_triangle := fun a b c => le_of_tendsto_of_tendsto' (hd a c) ((hd a b).add (hd b c))
      (fun i => by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (hr _).le) }
  refine ⟨Completion ι,inferInstance,inferInstance,(↑),Completion.denseRange_coe,φ,hφ,fun a b => ?_⟩
  rw [Completion.dist_eq]
  exact hd a b

/-- A net in all approximating spaces gives a net in the completion. -/
private theorem net_in_limit {J : Type} [Finite J] {u : ℕ → ι → X} {r : ℕ → ℝ}
    {v : ι → Z} {o : ι} {R δ : ℝ} (hv : DenseRange v)
    (hlim : ∀ a b, Tendsto (fun i => dist (u i a) (u i b) / r i) atTop
      (𝓝 (dist (v a) (v b))))
    (hδ : 0 < δ) (hd : δ ≤ 1) (e : J → ι)
    (hnet : ∀ i x, dist x (u i o) / r i ≤ R+1 →
      ∃ a, dist x (u i (e a)) / r i ≤ δ) :
    ∀ z, dist z (v o) ≤ R → ∃ a, dist z (v (e a)) ≤ 2*δ := by
  intro z hz
  obtain ⟨b,hb⟩ := Metric.denseRange_iff.mp hv z δ hδ
  have hb' : dist (v b) (v o) < R+1 := by
    rw [dist_comm] at hb
    linarith only [dist_triangle (v b) z (v o),hb,hz,hd]
  by_contra! hn
  have hfar : ∀ᶠ i in atTop, ∀ a, δ < dist (u i b) (u i (e a)) / r i := by
    refine eventually_all.mpr fun a => (hlim b (e a)).eventually (lt_mem_nhds ?_)
    linarith only [dist_triangle z (v b) (v (e a)),hb,hn a]
  obtain ⟨i,hi,hfar'⟩ := (((hlim b o).eventually (gt_mem_nhds hb')).and hfar).exists
  obtain ⟨a,ha⟩ := hnet i (u i b) hi.le
  exact (hfar' a).not_ge ha

/-- Turn closeness of finite distance matrices, with nets on both sides,
into a pointed approximation. The label of the basepoint is prescribed. -/
private theorem net_approx {J : Type} (u : J → X) (v : J → Z) (o : J)
    {r R δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hmat : ∀ a b, |dist (u a) (u b) / r - dist (v a) (v b)| ≤ δ)
    (hsrc : ∀ x, dist x (u o) / r ≤ R → ∃ a, dist x (u a) / r ≤ δ)
    (htgt : ∀ z, dist z (v o) ≤ R+2*δ → ∃ a, dist z (v a) ≤ 2*δ) :
    ∃ f : Z → X, f (v o) = u o ∧ BallApprox (v o) f r R (5*δ) := by
  have hex (z : Z) : ∃ a, (z = v o → a = o) ∧
      (dist z (v o) ≤ R+2*δ → dist z (v a) ≤ 2*δ) := by
    by_cases he : z = v o
    · exact ⟨o,fun _ => rfl,fun _ => by rw [he,dist_self]; positivity⟩
    by_cases hz : dist z (v o) ≤ R+2*δ
    · obtain ⟨a,ha⟩ := htgt z hz
      exact ⟨a,fun h => (he h).elim,fun _ => ha⟩
    exact ⟨o,fun _ => rfl,fun h => (hz h).elim⟩
  choose a ha hb using hex
  have h₀ : (u ∘ a) (v o) = u o := congrArg u (ha _ rfl)
  refine ⟨u ∘ a,h₀,?_,?_⟩
  · intro z w hz hw
    have hz' := hb z (by linarith)
    have hw' := hb w (by linarith)
    have hu := abs_le.mp (hmat (a z) (a w))
    simp only [Function.comp_apply]
    rw [abs_le]
    constructor <;> linarith only [hz',hw',hu,dist_triangle4_left z w (v (a z)) (v (a w)),
      dist_triangle4_right z w (v (a z)) (v (a w))]
  · intro x hx
    rw [h₀] at hx ⊢
    obtain ⟨b,hxb⟩ := hsrc x hx
    have hrad : dist (v b) (v o) ≤ dist x (u o) / r + 2*δ := by
      have hu := div_le_div_of_nonneg_right (dist_triangle (u b) x (u o)) hr.le
      rw [add_div,dist_comm (u b) x] at hu
      linarith only [hu,hxb,(abs_le.mp (hmat b o)).1]
    refine ⟨v b,by linarith,?_⟩
    have hnear := hb (v b) (by linarith only [hrad,hx])
    have hu := div_le_div_of_nonneg_right (dist_triangle x (u b) (u (a (v b)))) hr.le
    rw [add_div] at hu
    simp only [Function.comp_apply]
    linarith only [hu,hnear,hxb,(abs_le.mp (hmat b (a (v b)))).2,hδ]

/-- Pointed approximations with scales constrained by a filter. -/
def ScaleLimit (l : Filter ℝ) (p : X) (o : Z) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ U : Set ℝ, U ∈ l →
    ∃ (r : ℝ) (f : Z → X), 0 < r ∧ r ∈ U ∧ f o = p ∧ BallApprox o f r R ε

/-- A complete limit of distance matrices is proper and admits pointed
approximations if every bounded ball has finite nets with common labels. -/
private theorem pointed_model [CompleteSpace Z] {l : Filter ℝ} (u : ℕ → ι → X) (r : ℕ → ℝ)
    (v : ι → Z) (o : ι) (p : X) (ho : ∀ i, u i o = p)
    (hr : ∀ i, 0 < r i) (hg : Tendsto r atTop l) (hv : DenseRange v)
    (hlim : ∀ a b, Tendsto (fun i => dist (u i a) (u i b) / r i) atTop
      (𝓝 (dist (v a) (v b))))
    (hnets : ∀ R δ : ℝ, 0 < δ → ∃ (N : ℕ) (e : Fin N → ι),
      ∀ i x, dist x (u i o) / r i ≤ R → ∃ a, dist x (u i (e a)) / r i ≤ δ) :
    ProperSpace Z ∧ ScaleLimit l p (v o) := by
  constructor
  · constructor
    intro z R
    refine isCompact_iff_totallyBounded_isComplete.mpr ⟨totallyBounded_iff.mpr ?_,
      isClosed_closedBall.isComplete⟩
    intro ε hε
    let δ := min 1 (ε/4)
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    obtain ⟨N,e,hnet⟩ := hnets (R + dist z (v o) + 1) δ hδ
    have hcover := net_in_limit hv hlim hδ (show δ ≤ 1 from min_le_left ..) e hnet
    refine ⟨Set.range (v ∘ e),Set.finite_range _,fun w hw => ?_⟩
    obtain ⟨a,ha⟩ := hcover w ((dist_triangle w z (v o)).trans
      (add_le_add_left (mem_closedBall.mp hw) _))
    exact Set.mem_iUnion₂.mpr ⟨_,Set.mem_range_self a,mem_ball.mpr
      (show dist w (v (e a)) < ε by linarith only [ha,hε,show δ ≤ ε/4 from min_le_right ..])⟩
  · intro R _ ε hε U hU
    let δ := min 1 (ε/5)
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    obtain ⟨N,e,hnet⟩ := hnets (R+2*δ+1) δ hδ
    have hcover := net_in_limit hv hlim hδ (show δ ≤ 1 from min_le_left ..) e hnet
    let l : Option (Fin N) → ι := fun a => a.elim o e
    have hmat : ∀ᶠ i in atTop, ∀ a b,
        |dist (u i (l a)) (u i (l b)) / r i - dist (v (l a)) (v (l b))| ≤ δ := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      filter_upwards [Metric.tendsto_nhds.mp (hlim (l a) (l b)) δ hδ] with i hi
      exact (Real.dist_eq .. ▸ hi : |dist (u i (l a)) (u i (l b)) / r i -
        dist (v (l a)) (v (l b))| < δ).le
    obtain ⟨i,hi,hlarge⟩ := (hmat.and (hg.eventually (eventually_mem_set.mpr hU))).exists
    have hsrc (x : X) (hx : dist x (u i (l none)) / r i ≤ R) :
        ∃ a, dist x (u i (l a)) / r i ≤ δ := by
      obtain ⟨a,ha⟩ := hnet i x (hx.trans (by linarith only [hδ]))
      exact ⟨some a,ha⟩
    have htgt (z : Z) (hz : dist z (v (l none)) ≤ R+2*δ) :
        ∃ a, dist z (v (l a)) ≤ 2*δ := by
      obtain ⟨a,ha⟩ := hcover z hz
      exact ⟨some a,ha⟩
    obtain ⟨f,hf,ha⟩ := net_approx (u i ∘ l) (v ∘ l) none (hr i) hδ hi hsrc htgt
    refine ⟨r i,f,hr i,hlarge,hf.trans (ho i),?_⟩
    exact ha.mono le_rfl (by linarith only [show δ ≤ ε/5 from min_le_right ..])

/-- Pointed precompactness along positive scales approaching an arbitrary filter.
The net mesh and radius are chosen independently of the dilation sequence. -/
theorem exists_scaleLimit_of_nets {l : Filter ℝ} (p : X) (r : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hg : Tendsto r atTop l)
    (hnets : ∀ R δ : ℝ, 0 < R → 0 < δ → δ ≤ R → ∃ N : ℕ, ∀ r : ℝ, 0 < r →
      ∃ z : Fin N → X, (∀ a, dist (z a) p / r ≤ R) ∧
        ∀ x, dist x p / r ≤ R → ∃ a, dist x (z a) / r ≤ δ) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : ProperSpace Z) (o : Z), ScaleLimit l p o := by
  let R := fun i : ℕ => (i : ℝ) + 1
  have hR (i : ℕ) : 0 < R i := by unfold R; positivity
  have hup : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hδ (j : ℕ) : 1 / R j ≤ R j := by
    have h₁ : 1 ≤ R j := le_add_of_nonneg_left (Nat.cast_nonneg j)
    exact (div_le_iff₀ (hR j)).mpr (one_le_mul_of_one_le_of_one_le h₁ h₁)
  choose N hN using fun j => hnets (R j) (1 / R j) (hR j) (one_div_pos.mpr (hR j)) (hδ j)
  choose b hb he using fun j i => hN j (r i) (hr i)
  let I := Option (Σ j : ℕ, Fin (N j))
  let u : ℕ → I → X := fun i a => a.elim p (fun x => b x.1 i x.2)
  have hu (a : I) : ∃ C : ℝ, ∀ i, dist (u i a) p / r i ≤ C := by
    rcases a with _|⟨j,a⟩
    · exact ⟨0,fun i => by simp [u]⟩
    · exact ⟨R j,fun i => hb j i a⟩
  obtain ⟨Z,m,complete,v,hv,φ,hφ,hlim⟩ := matrix_model p u r hr hu
  have hcover (B δ : ℝ) (hd : 0 < δ) : ∃ (K : ℕ) (e : Fin K → I),
      ∀ i x, dist x (u (φ i) none) / r (φ i) ≤ B →
        ∃ a, dist x (u (φ i) (e a)) / r (φ i) ≤ δ := by
    have hzero : Tendsto (fun j => 1 / R j) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨j,hj,hj'⟩ := ((hup.eventually (eventually_ge_atTop B)).and
      (hzero.eventually (gt_mem_nhds hd))).exists
    refine ⟨N j,fun a => some ⟨j,a⟩,fun i x hx => ?_⟩
    obtain ⟨a,ha⟩ := he j (φ i) x (hx.trans hj)
    exact ⟨a,ha.trans hj'.le⟩
  obtain ⟨proper,hpoint⟩ := pointed_model (u ∘ φ) (r ∘ φ) v none p (fun _ => rfl)
    (fun i => hr (φ i)) (hg.comp hφ.tendsto_atTop) hv hlim hcover
  exact ⟨Z,m,proper,v none,hpoint⟩

/-- Pointed precompactness at infinity from uniform finite nets. -/
theorem exists_atInfinity_of_nets (p : X)
    (hnets : ∀ R δ : ℝ, 0 < R → 0 < δ → δ ≤ R → ∃ N : ℕ, ∀ r : ℝ, 0 < r →
      ∃ z : Fin N → X, (∀ a, dist (z a) p / r ≤ R) ∧
        ∀ x, dist x p / r ≤ R → ∃ a, dist x (z a) / r ≤ δ) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : ProperSpace Z) (o : Z), AtInfinity p o := by
  let r := fun i : ℕ => (i : ℝ) + 1
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  have hg : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨Z,m,proper,o,hs⟩ := exists_scaleLimit_of_nets p r hr hg hnets
  exact ⟨Z,m,proper,o,fun R hR ε hε L => hs R hR ε hε (Set.Ioi L) (eventually_gt_atTop L)⟩

/-- Bishop–Gromov comparison and positive finite volumes of open balls
imply existence of a proper pointed Gromov–Hausdorff limit at infinity. -/
theorem exists_atInfinity [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {n : ℕ} (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (Metric.ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (Metric.ball x r))
    (p : X) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : ProperSpace Z) (o : Z), AtInfinity p o :=
  exists_atInfinity_of_nets p (uniform_nets bg hf hpos p)

end KahlerRigidity.CheegerColding
