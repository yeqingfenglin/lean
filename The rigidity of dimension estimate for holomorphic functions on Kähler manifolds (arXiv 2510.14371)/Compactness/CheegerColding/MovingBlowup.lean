import CheegerColding.FlatPatterns

/-!
# Moving blow-ups with finitely many marked points

Choose one subsequence for all labels. Uniform packing at the
moving origins gives a proper limit, and the smooth diagonal proves
splitting along each line in that limit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {o : Y}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
  {m N : ℕ} {k : ℕ → ℝ} {K R : ℝ}

theorem PointedLimit.finite_marks [ProperSpace Y] (L : PointedLimit o X p)
    (hR : 0 < R) (u : ∀ i, Fin N → X i) (hu : ∀ i a, dist (u i a) (p i) ≤ R) :
    ∃ (φ : ℕ → ℕ) (f : Fin N → Y), StrictMono φ ∧
      ∀ a, Tendsto (fun i => dist (u (φ i) a) (L.sample (φ i) (f a))) atTop (𝓝 0) := by
  induction N with
  | zero => exact ⟨id,Fin.elim0,strictMono_id,fun a => Fin.elim0 a⟩
  | succ n ih =>
    obtain ⟨φ,f,hφ,hf⟩ := ih (fun i a => u i a.succ) (fun i a => hu _ _)
    obtain ⟨x,ψ,hψ,hx⟩ := (L.subseq hφ).exists_convergent_subseq
      (fun i => u (φ i) 0) hR (Eventually.of_forall fun i => mem_closedBall.mpr (hu _ _))
    refine ⟨φ ∘ ψ,Fin.cons x f,hφ.comp hψ,?_⟩
    intro a
    cases a using Fin.cases with
    | zero => exact hx
    | succ a => rw [Fin.cons_succ]; exact (hf a).comp hψ.tendsto_atTop

theorem PointedLimit.dist_of_marks (L : PointedLimit o X p)
    {x y : Y} {u v : ∀ i, X i}
    (hu : Tendsto (fun i => dist (u i) (L.sample i x)) atTop (𝓝 0))
    (hv : Tendsto (fun i => dist (v i) (L.sample i y)) atTop (𝓝 0)) :
    Tendsto (fun i => dist (u i) (v i)) atTop (𝓝 (dist x y)) := by
  apply (L.dist_tendsto x y).congr_dist
  have ht := hu.add hv
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [
    dist_triangle4 (L.sample i x) (u i) (v i) (L.sample i y),
    dist_triangle4 (u i) (L.sample i x) (L.sample i y) (v i),
    dist_comm (L.sample i x) (u i),dist_comm (L.sample i y) (v i)]

variable {T : Type*} [MetricSpace T] {v : T} {z : ℕ → Y}

def MovingBlowup.subseq (A : MovingBlowup z v) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    MovingBlowup (z ∘ φ) v :=
  ⟨A.scale ∘ φ,A.vanishes.comp hφ.tendsto_atTop,A.limit.subseq hφ⟩

theorem PointedLimit.moving_blowup (L : PointedLimit o X p)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (z : ℕ → Y) (r : ℕ → Ioi (0:ℝ)) (hr : ∀ i, (r i).val ≤ 1)
    (ht : Tendsto (fun i => (r i).val) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (T : Type) (_ : MetricSpace T) (v : T), StrictMono φ ∧
      ProperSpace T ∧ ∃ A : MovingBlowup (z ∘ φ) v, A.scale = r ∘ φ := by
  obtain ⟨φ,T,d,v,hφ,hT,⟨H⟩⟩ := exists_pointed_limit_of_nets (L.moving_rescaling_nets M hk z r hr)
  exact ⟨φ,T,d,v,hφ,hT,⟨r ∘ φ,ht.comp hφ.tendsto_atTop,H⟩,rfl⟩

theorem MovingBlowup.splits [ProperSpace T] (A : MovingBlowup z v)
    (L : PointedLimit o X p) (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i))
    (hk : ∀ i, k i ≤ K) : SplitsLines T := by
  obtain ⟨Z,d,q,κ,N,hκ,⟨P⟩⟩ := L.smooth_blowup M hk z A.scale A.vanishes A.limit
  intro γ hγ
  obtain ⟨e,he,_⟩ := P.splitting hm N hκ hγ
  exact ⟨e,he⟩

end CheegerColding