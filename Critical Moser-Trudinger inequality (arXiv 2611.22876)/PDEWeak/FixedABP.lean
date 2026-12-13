import PDEWeak.FixedReference
import KEBall.DirichletComplexABP

/-! # A power rate for the initial Dirichlet solves

Compare a solve for a quantitative L² mollification with a second solve
for a uniformly close reference density. Only the first solve will need
derivative estimates. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal NNReal Topology
open KEBall KEBall.BedfordTaylor KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {γ : ℝ} {w v q : E n → ℝ}

private theorem exp_upper {a b M : ℝ} (ha : a ≤ M) :
    Real.exp a - Real.exp b ≤ Real.exp M * |a-b| := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rw [← Real.exp_add,add_sub_cancel] at hh
  exact (show Real.exp a - Real.exp b ≤ Real.exp a * (a-b) by linarith).trans
    ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (abs_nonneg _)))

private theorem frozen_lip {Z M : ℝ} (hγ : 0 < γ) (hZ : 0 < Z)
    {s : E n → ℝ} {x : E n} (hq : |q x| ≤ M) (hs : |s x| ≤ M) :
    |frozen γ Z q x - frozen γ Z s x| ≤ (Real.exp (γ*M)*γ/Z)*|q x-s x| := by
  have h1 : -γ*q x ≤ γ*M := by nlinarith only [mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hq) hγ.le]
  have h2 : -γ*s x ≤ γ*M := by nlinarith only [mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hs) hγ.le]
  have h3 : |Real.exp (-γ*q x) - Real.exp (-γ*s x)| ≤
      Real.exp (γ*M) * |(-γ)*q x-(-γ)*s x| := by
    apply abs_sub_le_iff.mpr
    refine ⟨exp_upper h1,?_⟩
    rw [abs_sub_comm]
    exact exp_upper h2
  rw [← mul_sub,abs_mul,abs_neg,abs_of_pos hγ,← mul_assoc] at h3
  rw [frozen,frozen,← sub_div,abs_div,abs_of_pos hZ,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h3 hZ.le

theorem FixedDatum.seed_error (hn : 2 ≤ n) (hw : FixedDatum γ w)
    {B M : ℝ} (hB : 0 < B) (hM : 0 < M) (hb : ∀ x ∈ closedUnitBall n, |w x| ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ r v : E n → ℝ,
      ContDiff ℝ ∞ r → SmoothBall v →
      (∀ x ∈ unitBall n, (complexHessian v x).det.re = frozen γ (normalizingIntegral γ w) r x) →
      (∀ x ∈ closedUnitBall n, |r x| ≤ M) →
      (∫ x in unitBall n, (r x - w x)^2 ∂volume0 n) ≤ M * δ →
      ∀ x ∈ closedUnitBall n, |v x - w x| ^ (2*n) ≤ A*δ := by
  have hn0 : 0 < n := by omega
  let : NeZero n := ⟨hn0.ne'⟩
  have hγ := hw.pos
  let Z := normalizingIntegral γ w
  have hZ : 0 < Z := normalizingIntegral_pos_of_continuousOn hn0 hw.cont.continuousOn γ
  let L := Real.exp (γ*(M+B+1))*γ/Z
  have hL : 0 < L := by unfold L; positivity
  let C := (4:ℝ)^(2*n) * (2*L^2*(M+1))
  have hC : 0 < C := by unfold C; positivity
  refine ⟨4^(2*n)*C + (4*B)^(2*n),by positivity,?_⟩
  intro δ hd hd' r v hr hv he hm hi
  obtain ⟨s,p,hs,hp,he',hsw,hpw⟩ := hw.reference hn hb hd hd'
  have hf {q : E n → ℝ} (hq : ContDiff ℝ ∞ q) :
      Continuous (frozen γ Z q) := (Real.continuous_exp.comp
    (continuous_const.mul hq.continuous)).div_const _
  have hbound (y : E n) (hy : y ∈ unitBall n) :
      (frozen γ Z r y - frozen γ Z s y)^2 ≤ 2*L^2*((r y-w y)^2 + δ) := by
    have hc := ball_subset_closedBall hy
    have hsh := (abs_sub_abs_le_abs_sub (s y) (w y)).trans (hsw y hc)
    have hl : |frozen γ Z r y - frozen γ Z s y| ≤ L*|r y-s y| :=
      frozen_lip (M := M+B+1) hγ hZ (by linarith [hm y hc]) (by linarith [hb y hc])
    have hδ : (s y-w y)^2 ≤ δ := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hsw y hc) 2
      rw [sq_abs] at hh
      nlinarith only [hh,hd,hd']
    have ht : (r y-s y)^2 ≤ 2*((r y-w y)^2+δ) := by
      nlinarith only [hδ,sq_nonneg ((r y-w y)+(s y-w y))]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs,mul_pow,sq_abs] at hsq
    exact hsq.trans ((mul_le_mul_of_nonneg_left ht (sq_nonneg L)).trans_eq (by ring))
  let μ := (volume0 n).restrict (unitBall n)
  have hint {g : E n → ℝ} (hc : Continuous g) : Integrable g μ :=
    hc.continuousOn.integrableOn_of_subset_isCompact (isCompact_closedBall _ _)
      measurableSet_ball ball_subset_closedBall (by rw [volume0_unitBall n hn0]; exact ENNReal.one_ne_top)
  have hI : (∫ y in unitBall n, (frozen γ Z r y - frozen γ Z s y)^2 ∂volume0 n) ≤
      2*L^2 * ((M+1)*δ) := by
    have hInt := hint ((hr.continuous.sub hw.cont).pow 2)
    refine (integral_mono_ae (hint (((hf hr).sub (hf hs)).pow 2))
      (((hInt.add (integrable_const δ))).const_mul (2*L^2))
      ((ae_restrict_mem (μ := volume0 n) (show MeasurableSet (unitBall n) from measurableSet_ball)).mono
        hbound)).trans ?_
    rw [integral_const_mul,integral_add' hInt (integrable_const δ),integral_const,probReal_univ,one_smul]
    exact mul_le_mul_of_nonneg_left (by change (∫ y in unitBall n, (r y - w y)^2 ∂volume0 n) + δ ≤ (M+1)*δ; linarith only [hi]) (by positivity)
  intro x hx
  have ha := dirichlet_abp_difference hn0
    (⟨univ,isOpen_univ,subset_univ _,hv.smooth.contDiffOn⟩ : SmoothNear (closedUnitBall n) v)
    (⟨univ,isOpen_univ,subset_univ _,hp.smooth.contDiffOn⟩ : SmoothNear (closedUnitBall n) p)
    (hf hr).continuousOn (hf hs).continuousOn hv.zero hp.zero hv.pos hp.pos he he' hx
  have ha' : (|v x-p x|/2)^(2*n) ≤ C*δ :=
    ha.trans ((mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq (by unfold C; ring))
  have htri := abs_sub_le (v x) (p x) (w x)
  rw [add_mul]
  rcases le_total |p x-w x| |v x-p x| with hl|hl
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ ≤ (4*(|v x-p x|/2))^(2*n) := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
      _ ≤ _ := by rw [mul_pow,mul_assoc]; gcongr
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ (4*B*δ)^(2*n) := pow_le_pow_left₀ (abs_nonneg _) (by linarith [hpw x hx]) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hd.le hd' (by omega)) (by positivity)

end PDEWeak
