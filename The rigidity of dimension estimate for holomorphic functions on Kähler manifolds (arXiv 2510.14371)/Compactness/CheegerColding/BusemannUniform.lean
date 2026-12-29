import CheegerColding.Busemann
import Mathlib.Topology.UniformSpace.Dini

/-! # Uniform approximation of Busemann heights on compact subsets -/

noncomputable section
set_option autoImplicit false

namespace CheegerColding

open Filter

variable {X : Type*} [MetricSpace X] {γ : ℝ → X}

/-- The translated distance functions converge uniformly on compact sets
by monotonicity of the approximants and continuity of their limit. -/
theorem tendstoUniformlyOn_busemann (hγ : Isometry γ) {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun t : ℝ => fun x => t - dist x (γ t)) (busemann γ) atTop K :=
  Monotone.tendstoUniformlyOn_of_forall_tendsto hK
    (fun _ => (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn)
    (fun x _ => busemann_monotone hγ x) (busemann_lipschitz hγ).continuous.continuousOn
    (fun x _ => tendsto_busemann hγ x)

end CheegerColding
