import HessianEstimates.Operator
import HessianEstimates.Tails
import HessianEstimates.Capacity
import HessianEstimates.BrezisMerle
import HessianEstimates.Classical
import HessianEstimates.Maximum
import HessianEstimates.Estimates
import HessianEstimates.DeGiorgi
import HessianEstimates.ABP
import HessianEstimates.Moments
import HessianEstimates.MeanField
import HessianEstimates.Energy
import HessianEstimates.Concentration
import HessianEstimates.Endpoint
import HessianEstimates.Boundary

/-!
# Uniform estimates and Brezis–Merle type inequalities for the k-Hessian equation

Lean results related to [Deng, Wang and Zhou, arXiv:2603.25511v2](https://arxiv.org/abs/2603.25511v2).

* `Classical.subcritical` and `Classical.critical` use comparison and isocapacity.
* `Classical.abp_of_barriers` treats the boundary-relative formulation.
* `Classical.G_mono` and `Classical.MeanField.functional_identity` concern Section 4.
* `Classical.MeanField.energy_of_partition_bound` and `concentration` treat separate
  parts of Section 5, with explicit inputs.
* `Endpoint.no_strong_endpoint` and `Boundary.exp_counterexample` test two
  statements under the exact parameter and boundary conventions of v2.

All namespaces above are relative to `HessianEstimates`.
-/

