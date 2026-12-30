import KahlerRigidity.VectorCaccioppoli
import KahlerRigidity.VectorHolomorphicBasic
import PoincareLib.Geometry.Riemannian.Heat.Energy.Cutoff

/-!
# Weakly harmonic square-integrable fields are holomorphic

Fix a compactly supported test which factors continuously through
the antiholomorphic derivative. The cutoff is one near that test and
has gradient tending to zero. The energy approximation need only
hold on a compact set that depends on this cutoff.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open UniformSpace PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod (𝓡 m))

variable {V W A : ∀ x : X, TangentSpace (𝓡 m) x} {θ : X → ℝ} {x : X}


variable {Ω : Set X} {C : ℝ}
variable (B : MeasurableFrame g)
  {U Z : (x : X) → TangentSpace (𝓡 m) x} {χ : X → ℝ} {b ε : ℝ}

variable [ConnectedSpace X]

theorem cutoff_test_bound (hm : 0 < m)
    (hθ : ContMDiff Iᵣ R ∞ θ) (hV : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hw : WeakField K θ V)
    (hχ : ContMDiff Iᵣ R ∞ χ) (cχ : HasCompactSupport χ)
    (hx : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hb : 0 ≤ b)
    (hg : ∀ x, g.inner x (D.gradient χ x) (D.gradient χ x) ≤ b)
    (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) (cZ : HasCompactSupport Z)
    (hz : ∀ x ∈ tsupport Z, χ x = 1)
    {M : ℝ} (hM : 0 ≤ M)
    (ht : ∀ A : TM, ContMDiff Iᵣ IT ∞ (T% A) → HasCompactSupport A →
      massPair g θ A Z ^ 2 ≤ M * dirPair K θ A A)
    (hε : 0 < ε) :
    massPair g θ V Z ^ 2 ≤ 2*ε*massPair g θ Z Z +
      2*(M*(8*ε + 6*(2*b*(massPair g θ V V + ε)))) := by
  obtain ⟨U,hU,he⟩ := approximable_near K B hm hθ hV hw cχ.isCompact
  obtain ⟨A,hA,cA,hL,hD⟩ := hU.2 ε hε
  have h := localized_dirPair K B hθ hχ hb hx hg hV hw hU.1 he hA cA hε hL hD
  obtain ⟨hh,ch⟩ := section_localize hχ hA cA
  refine (approximating_pair_bound B hθ hU.1 he hA cA hL hZ cZ hz).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((ht _ hh ch).trans (mul_le_mul_of_nonneg_left h hM)) (by norm_num))

theorem weak_holomorphic (hm : 0 < m) (hc : MetricComplete g)
    (hθ : ContMDiff Iᵣ R ∞ θ) (hV : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hw : WeakField K θ V) : WeakHolomorphic K θ V := by
  intro Z hZ cZ M hM ht
  obtain ⟨o⟩ := (inferInstance : Nonempty X)
  obtain ⟨r₀,h₀⟩ := cZ.isCompact.exists_bound_of_continuousOn
    (g.continuous_toReal_edist o).continuousOn
  have h₁ : Tendsto (fun r : ℝ => 1/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₂ : Tendsto (fun r : ℝ => heatCutoffConstant/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun r : ℝ => 2*(1/r)*massPair g θ Z Z +
      2*(M*(8*(1/r) + 6*(2*(heatCutoffConstant/r)^2*(massPair g θ V V + 1/r))))) atTop (𝓝 0) := by
    have h₃ := ((h₂.pow 2).const_mul 2).mul (h₁.const_add (massPair g θ V V))
    simpa using (((h₁.const_mul 2).mul_const (massPair g θ Z Z)).add
      ((((h₁.const_mul 8).add (h₃.const_mul 6)).const_mul M).const_mul 2))
  refine eq_zero_of_pow_eq_zero (le_antisymm ?_ (sq_nonneg _))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop r₀] with r h h'
  obtain ⟨χ,hχ,cχ,hx,hone,_,hg⟩ := D.exists_intrinsic_ball_cutoff hc o h
  have hr := zero_lt_one.trans_le h
  apply cutoff_test_bound K B hm hθ hV hw hχ cχ hx (sq_nonneg _) hg hZ cZ _ hM ht
    (by positivity)
  intro x hx
  exact hone x ((le_abs_self _).trans ((h₀ x hx).trans h'))

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
