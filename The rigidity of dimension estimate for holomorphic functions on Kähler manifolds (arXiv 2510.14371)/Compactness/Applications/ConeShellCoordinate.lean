import Applications.ConeShellBound
import Applications.ConeShell

/-!
# Uniform holomorphic approximation of a real frame coordinate

At each point of the smaller ball, sample the squared error on a
neighboring ball of fixed relative radius. The Cheng–Yau bound on the
holomorphic approximant and the gradient bound on the frame then
transport the estimate back to the given point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {q x : X} {R δ ε s a c : ℝ} {u : X → ℝ} {b : Fin k → X → ℝ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))

variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X]

local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "Iℂ" => 𝓘(ℂ, ℂ)

open KahlerRigidity
variable [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

omit [MeasurableSpace X] [BorelSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X]
    [IsManifold (𝓡 (m+1)) ∞ X] [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem normalize_coordinate {f : X → ℂ} {M : ℝ} (hR : 0 < R)
    (hf : MDifferentiableOn Iₙ Iℂ f (ball q (R/2)))
    (hbnd : ∀ y ∈ ball q (R/2), ‖f y‖ ≤ M*R)
    (happ : ∀ y, dist q y ≤ R/3 → |(f y).re - (u y - u q)| ≤ (a/2)*R) :
    ∃ F : X → ℂ, MDifferentiableOn Iₙ Iℂ F (ball q (R/2)) ∧
      F q = 0 ∧ (∀ y ∈ ball q (R/2), ‖F y‖ ≤ 2*M) ∧
      ∀ y ∈ ball q (R/3), |(F y).re - (u y - u q)/R| ≤ a := by
  refine ⟨fun y => ((R⁻¹ : ℝ) : ℂ) * (f y - f q),
    mdifferentiableOn_const.mul (hf.sub mdifferentiableOn_const),by simp,?_,?_⟩
  · intro y hy
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hR]
    exact (norm_sub_le _ _).trans ((add_le_add (hbnd y hy)
      (hbnd q (mem_ball_self (by positivity)))).trans_eq (by ring))
  intro y hy
  have hq := happ q (by rw [dist_self]; positivity)
  simp only [sub_self,sub_zero] at hq
  rw [mem_ball,dist_comm] at hy
  have h := happ y hy.le
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]
  rw [show R⁻¹ * ((f y).re - (f q).re) - (u y-u q)/R =
    ((f y).re - (u y-u q) - (f q).re)/R by ring,abs_div,abs_of_pos hR,div_le_iff₀ hR]
  exact (abs_sub _ _).trans ((add_le_add h hq).trans_eq (by ring))

theorem coordinate_approximation (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (hsolve : BallSolve K n) : CoordinateApproximation K n := by
  intro a ha₀
  obtain ⟨C,hC,hL2⟩ := shell_coordinate_L2 K hc hd hsolve
  obtain ⟨M,hM,hbound⟩ := shell_uniform_bound K ha hm hdim hc hd hb hvol hC
  obtain ⟨L,U,hL,hU,hl,hu⟩ := cone_volume_bounds K hdim hc hd hb hvol
  let η := a/4
  have hη : 0 < η := by unfold η; positivity
  let r := min (1/20) (η/(shellSlope m M + 2))
  have hsl := shellSlope_pos m hM
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/20 := min_le_left _ _
  have hrL : (shellSlope m M + 2)*r ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let δ := min (1/1000) ((η^2*L*r^(2*n))/(2*C*U))
  have hp : 0 < δ := by unfold δ; positivity
  have hδ : δ ≤ 1/1000 := min_le_left _ _
  have hsmall : C*δ*U < η^2 * L * r^(2*n) := by
    have hd' : δ ≤ (η^2*L*r^(2*n))/(2*C*U) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp hd',show 0 < C*δ*U by positivity]
  refine ⟨δ,2*M,hp,by positivity,?_⟩
  intro q R hR k b u hSharp hFrame i
  let F := frameCoordinate K q u (b i)
  obtain ⟨f,hf,hi,he,hF⟩ := hL2 q R δ hR hp hδ b u hSharp hFrame i
  have hM' := hbound q R δ hR (by linarith) f F hf hi he hF
  have hf' := hf.mono (ball_subset_ball (show R/2 ≤ 3*R/5 by linarith))
  have hfin := KahlerRigidity.CheegerColding.volume_ball_ne_top hc hd q R hR
  apply normalize_coordinate hR hf' hM'
  intro x hx
  obtain ⟨z,hz,herr⟩ := sample_small_error hl hu hC hR hp hr hr' hη hsmall hfin hi he hx
  have hxz : dist x z ≤ r*R := by rw [dist_comm]; exact (mem_ball.mp hz).le
  have hxz' : dist x z ≤ R/20 := by linarith only [hxz,mul_le_mul_of_nonneg_right hr' hR.le]
  have hw := hFrame.difference hc hd i x z (by linarith)
  have hs := shell_lipschitz K ha hm hc hd hb hR (mul_pos hM hR) hf' hM' hx hxz'
  have hfz : |(f x).re - (f z).re| ≤ shellSlope m M * (r*R) := by
    rw [← Complex.sub_re]
    apply (Complex.abs_re_le_norm _).trans
    rw [← dist_eq_norm]
    refine hs.trans ((mul_le_mul_of_nonneg_left ((div_le_iff₀ hR).mpr hxz)
      (shellSlope_pos m (mul_pos hM hR)).le).trans_eq ?_)
    unfold shellSlope
    ring
  have herr' := (Complex.abs_re_le_norm (f z - F z)).trans herr
  rw [Complex.sub_re] at herr'
  change |(f z).re - (b i z - b i q)| ≤ η*R at herr'
  have hc' := mul_le_mul_of_nonneg_right hrL hR.le
  unfold η at herr' hc'
  rw [abs_le] at hw hfz herr' ⊢
  constructor <;> linarith only [hw.1,hw.2,hfz.1,hfz.2,herr'.1,herr'.2,hc',hxz]

theorem shell_family_of_solve (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (hsolve : BallSolve K n) (hprom : ShellPromotion K n) :
    ∃ (δ : ℝ) (N : ℕ) (B : ℝ), 0 < δ ∧ 0 < N ∧ 0 < B ∧
      ∀ (q : X) (R : ℝ), 0 < R → ∀ u, Sharp K q R δ u → ShellFamily n q R N B :=
  shell_family K ha hm hdim hc hd hb hvol
    (coordinate_approximation K ha hm hdim hc hd hb hvol hsolve) hprom

end CheegerColding.ConePotential
