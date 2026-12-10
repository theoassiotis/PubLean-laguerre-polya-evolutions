module

public import GLNSpde.Finite.HuaPickrellAdapterTrace
public import HuaPickrell.Prerequisites

/-! The receiving finite weak-law consequence of the native singular-start input. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace GLNSpde
open Draft

/-- A checked native all-basis singular-start theorem suffices for the exact
finite dynamical Cauchy weak laws at every closed ordered starting row.
This uses the receiving constructed full Brownian basis, not an assumed
upgrade from native vector-increment independence. -/
theorem exists_finiteHP_law_of_singularStartInput
    (hInput : HuaPickrell.SingularStartInput.{0})
    (n : ℕ) (hn : 0 < n) (s : ℂ) (x : W n) :
    ∃ μ : PathLaw (W n), startsAt μ x ∧
      solvesSDE μ (fun y i => y.1 i) (fun y i => hpFiniteDiffusion y.1 i)
        (fun y i => hpFiniteDrift s y.1 i) := by
  let Ω := ConstructedLogBrownianSpace n
  let P : Measure Ω := constructedLogBrownianMeasure n
  let F := constructedLogBrownianFiltration n
  let B := LogBrownianDrivers n
  have hB : isBrownianFamily P F B := logBrownianFamily n
  haveI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (constructedLogBrownianMeasure n))
  obtain ⟨X, hX⟩ := hInput s n hn Ω P (huaPickrellBasisOfBrownianFamily hB) (huaPickrellChamberOfW x)
  obtain ⟨μ, hμ0, hμ⟩ := huaPickrell_exists_weakLaw_of_native_trajectory F B hB s
    (huaPickrellChamberOfW x) X hX
  refine ⟨μ, ?_, hμ⟩
  change startsAt μ ((huaPickrellChamberHomeomorph n) ((huaPickrellChamberHomeomorph n).symm x)) at hμ0
  simpa only [Homeomorph.apply_symm_apply] using hμ0

end GLNSpde
