import ISDE.StateTopology
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! The usual compact-open path space over a Polish state space is Polish.
Its compatible complete uniformity is compact convergence. -/

open TopologicalSpace

namespace ISDE

theorem polishSpace_path (E : Type*) [TopologicalSpace E] [PolishSpace E] :
    PolishSpace (Path E) := by
  letI := upgradeIsCompletelyMetrizable E
  infer_instance

end ISDE
