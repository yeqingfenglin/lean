import KahlerRigidity.CheegerColding.StableLimit

/-!
# Varying subspaces on one sequence of rescalings

Real-coordinate conclusions of Lemmas 4.1 and 4.3. A single subsequence
serves the whole limit space and its products. Each approximant belongs
to the prescribed subspace at its own scale.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter MeasureTheory Metric MvPolynomial
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n k d r : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Poly" => MvPolynomial (Fin k) ℂ

private theorem span_mean (P : Fin r → Poly) (T : Poly →ₗ[ℂ] Poly)
    (h : ∀ a, BallMeanValue (fun z => realEval z (T (P a))))
    {Q : Poly} (hP : Q ∈ Submodule.span ℂ (Set.range P)) : BallMeanValue (fun z => realEval z (T Q)) := by
  induction hP using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨a,rfl⟩ := hx
    exact h a
  | zero =>
    simp only [map_zero]
    exact ⟨continuous_const,by simp⟩
  | add P Q _ _ hp hq =>
    simpa only [map_add,Pi.sub_def,neg_one_mul,sub_neg_eq_add] using hp.sub (hq.const_mul (-1))
  | smul c P _ hp =>
    simpa only [map_smul,smul_eq_mul] using hp.const_mul c

/-- The source subspaces need not be nested. The same subsequence
works for every member and its square. -/
theorem varying_holomorphic_limit (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (B : BlowDown X (0 : Flat k)) (p : X)
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ O n p d)
    (hr : ∀ i, r ≤ Module.finrank ℂ (V i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : Submodule ℂ Poly,
      Module.finrank ℂ W = r ∧
      (∀ P ∈ W, ∀ Q ∈ W, BallMeanValue (fun z => realEval z (P * Q))) ∧
      ∀ P ∈ W, P.totalDegree ≤ d ∧ BallMeanValue (fun z => realEval z P) ∧
        BallMeanValue (fun z => realEval z (P^2)) ∧
        ∃ f : ℕ → X → ℂ, (∀ i, f i ∈ V (φ i)) ∧ (∀ i, (f i)^2 ∈ O n p (2*d)) ∧
          TendstoLocallyUniformly (fun i z => f i (B.sample (φ i) z))
            (fun z => realEval z P) atTop ∧
          TendstoLocallyUniformly (fun i z => (f i (B.sample (φ i) z))^2)
            (fun z => realEval z (P^2)) atTop := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have hm : 0 < m := by omega
  obtain ⟨ht,hg⟩ := K.estimates ha hm hc hd hb
  obtain ⟨φ,hφ,f,P,hi,hf,hdeg,hlim,hmean,hpair,_,_⟩ :=
    varying_limit_polynomials B hg ht (K.mean_stable ha hm hdim hc hd hb B p (2*d)) V hV hr
  let W := Submodule.span ℂ (Set.range P)
  have hprod : ∀ R ∈ W, ∀ S ∈ W, BallMeanValue (fun z => realEval z (R * S)) := by
    intro R hR S hS
    refine span_mean P (LinearMap.mul ℂ Poly R) (fun a => ?_) hS
    change BallMeanValue (fun z => realEval z (R * P a))
    rw [mul_comm]
    exact span_mean P (LinearMap.mul ℂ Poly (P a)) (hpair a) hR
  have hlow : W ≤ restrictTotalDegree _ ℂ d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact (mem_restrictTotalDegree ..).mpr (hdeg a)
  refine ⟨φ,hφ,W,by simpa only [W,Fintype.card_fin] using finrank_span_eq_card hi,
    hprod,fun Q hP => ?_⟩
  have approx : ∃ u : ℕ → X → ℂ, (∀ i, u i ∈ V (φ i)) ∧
      TendstoLocallyUniformly (fun i z => u i (B.sample (φ i) z))
        (fun z => realEval z Q) atTop := by
    change Q ∈ Submodule.span ℂ (Set.range P) at hP
    induction hP using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a,rfl⟩ := hx
      exact ⟨f a,hf a,hlim a⟩
    | zero =>
      refine ⟨0,fun i => (V (φ i)).zero_mem,?_⟩
      simp only [Pi.zero_apply,map_zero]
      exact (tendsto_const_nhds.tendstoUniformly_const).tendstoLocallyUniformly
    | add P Q _ _ h₁ h₂ =>
      obtain ⟨f,hf,ha⟩ := h₁
      obtain ⟨g,hg,hb⟩ := h₂
      refine ⟨f+g,fun i => (V (φ i)).add_mem (hf i) (hg i),?_⟩
      simpa only [map_add,Pi.add_def] using ha.add hb
    | smul c P _ h₁ =>
      obtain ⟨f,hf,ha⟩ := h₁
      refine ⟨c • f,fun i => (V (φ i)).smul_mem c (hf i),?_⟩
      have h : TendstoLocallyUniformly (fun _ : ℕ => fun _ : Flat k => c) (fun _ => c) atTop :=
        tendsto_const_nhds.tendstoUniformly_const.tendstoLocallyUniformly
      simpa only [map_smul,Pi.smul_def,smul_eq_mul,Pi.mul_def] using
        h.mul₀ ha continuous_const (continuous_realEval P)
  obtain ⟨u,hu,hlim'⟩ := approx
  refine ⟨(mem_restrictTotalDegree ..).mp (hlow hP),span_mean P LinearMap.id hmean hP,
    by rw [pow_two]; exact hprod Q hP Q hP,u,hu,?_,hlim',?_⟩
  · intro i
    rw [pow_two]
    exact growth_mul (hV _ (hu i)) (hV _ (hu i))
  · simpa only [pow_two,map_mul,Pi.mul_def] using
      hlim'.mul₀ hlim' (continuous_realEval Q) (continuous_realEval Q)

end KahlerRigidity.Liu.ParallelComplexStructure
