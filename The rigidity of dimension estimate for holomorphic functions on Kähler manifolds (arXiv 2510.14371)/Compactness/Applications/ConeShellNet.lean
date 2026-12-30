import Applications.ConeShellSlope
import KahlerRigidity.CheegerColding.Nets
import KahlerRigidity.CheegerColding.RicciTransport

/-!
# A uniform finite family from pointwise shell separation

We cover the closed annulus by small metric balls, and select a
representative of the shell in every ball that meets it. A local
Lipschitz estimate propagates separation to the entire patch.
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

open KahlerRigidity.CheegerColding

variable [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

omit [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem shell_net (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ (q : X) (R : ℝ), 0 < R →
      ∃ z : Fin N → X, ∀ y, dist q y ≤ R/4 → ∃ j, dist y (z j) ≤ δ*R := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((6/δ)^(2*n))
  have hp : 0 < (N:ℝ) := lt_trans (by positivity) hN
  refine ⟨N,by exact_mod_cast hp,fun q R hR => ?_⟩
  have hf := volume_ball_ne_top hc hd
  have hbg := (KahlerRigidity.CheegerColding.measureContraction_of_ricci D (by omega) hdim hc hd (K.ricci_nonneg hb)).bishopGromov hf
  by_contra hn
  have h : ¬∃ z : Fin N → X, (∀ a, dist (z a) q / R ≤ 1) ∧
      ∀ y, dist y q / R ≤ 1 → ∃ a, dist y (z a) / R ≤ δ := by
    rintro ⟨z,_,hz⟩
    apply hn
    refine ⟨z,fun y hy => ?_⟩
    obtain ⟨j,hj⟩ := hz y ((div_le_iff₀ hR).mpr (by rw [dist_comm]; linarith))
    exact ⟨j,(div_le_iff₀ hR).mp hj⟩
  obtain ⟨z,hz,hsep⟩ := separated_of_no_net q zero_lt_one h
  have hpack := KahlerRigidity.CheegerColding.packing_bound hbg hf (volume_ball_pos (g := g)) q z
    (by positivity : 0 < δ*R/2) (show δ*R/2 ≤ R by nlinarith)
    (fun i => by simpa using (div_le_iff₀ hR).mp (hz i))
    (fun i j hij => by rw [add_halves]; exact ((lt_div_iff₀ hR).mp (hsep i j hij)).le)
  rw [Fintype.card_fin,show 3*R / (δ*R/2) = 6/δ by field_simp; ring] at hpack
  exact hN.not_ge hpack

theorem shell_finite (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) {B : ℝ} (hB : 0 < B) :
    ∃ N : ℕ, 0 < N ∧ ∀ (q : X) (R : ℝ), 0 < R →
      (∀ x, R/10 ≤ dist q x → dist q x ≤ R/4 →
        ∃ f : X → ℂ, MDifferentiableOn Iₙ Iℂ f (ball q (R/2)) ∧
          f q = 0 ∧ (∀ y ∈ ball q (R/2), ‖f y‖ ≤ B) ∧ 1 ≤ ‖f x‖) →
      ShellFamily n q R N (2*B) := by
  let L := shellSlope m B
  have hp : 0 < L := shellSlope_pos _ hB
  let η := min (1/40 : ℝ) (1/(4*L))
  have hη : 0 < η := by unfold η; positivity
  have h₁ : η ≤ 1/40 := min_le_left _ _
  have h₂ : η * (4*L) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨N,hN,hn⟩ := shell_net K hdim hc hd hb hη (by linarith)
  refine ⟨N,hN,fun q R hR h => ?_⟩
  obtain ⟨z,hz⟩ := hn q R hR
  have haux (i : Fin N) :
      ∃ f : X → ℂ, MDifferentiableOn Iₙ Iℂ f (ball q (R/2)) ∧ f q = 0 ∧
        (∀ y ∈ ball q (R/2), ‖f y‖ ≤ B) ∧
        ∀ y, R/10 ≤ dist q y → dist q y ≤ R/4 → dist y (z i) ≤ η*R → 1/2 ≤ ‖f y‖ := by
    by_cases hi : ∃ x, R/10 ≤ dist q x ∧ dist q x ≤ R/4 ∧ dist x (z i) ≤ η*R
    · obtain ⟨x,hx,hx',hxz⟩ := hi
      obtain ⟨f,hf,h₀,hbnd,hx₁⟩ := h x hx hx'
      refine ⟨f,hf,h₀,hbnd,fun y _ _ hy => ?_⟩
      have hxy : dist x y ≤ 2*η*R := by linarith only [hxz,hy,dist_triangle_right x y (z i)]
      have hxy' : dist x y ≤ R/20 := by nlinarith
      have he := shell_lipschitz K ha hm hc hd hb hR hB hf hbnd (by linarith : dist q x ≤ R/3) hxy'
      have hle : L * (dist x y / R) ≤ 1/2 :=
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ hR).mpr hxy) hp.le).trans (by linarith)
      have h' := (norm_sub_norm_le (f x) (f y)).trans
        ((dist_eq_norm _ _).symm.le.trans (he.trans hle))
      linarith
    · refine ⟨fun _ => 0,mdifferentiableOn_const,rfl,fun _ _ => by simpa using hB.le,?_⟩
      exact fun y hy hy' hz' => (hi ⟨y,hy,hy',hz'⟩).elim
  choose f hf h₀ hbnd hsep using haux
  refine ⟨fun i y => (2:ℂ) * f i y,fun i => mdifferentiableOn_const.mul (hf i),
    fun i => by simp [h₀],fun i y hy => ?_,fun y hy hy' => ?_⟩
  · rw [norm_mul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hbnd i y hy) (by norm_num)
  obtain ⟨i,hi⟩ := hz y hy'
  refine ⟨i,?_⟩
  rw [norm_mul,Complex.norm_ofNat]
  linarith [hsep i y hy hy' hi]

end CheegerColding.ConePotential
