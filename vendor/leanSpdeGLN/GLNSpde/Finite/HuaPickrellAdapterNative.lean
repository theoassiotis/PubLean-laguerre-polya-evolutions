module

public import GLNSpde.Finite.HuaPickrellAdapterExistence
public import HuaPickrell.AdditiveRestart

/-! Actual finite Cauchy weak existence from the pinned native HP theorem. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace GLNSpde
open Draft

/-- The raw dynamical Cauchy equation (14) has an actual continuous weak
law from every closed decreasing row, for every complex parameter. -/
theorem exists_finiteHP_law (n : ℕ) (hn : 0 < n) (s : ℂ) (x : W n) :
    ∃ μ : PathLaw (W n), startsAt μ x ∧
      solvesSDE μ (fun y i => y.1 i) (fun y i => hpFiniteDiffusion y.1 i)
        (fun y i => hpFiniteDrift s y.1 i) :=
  exists_finiteHP_law_of_singularStartInput HuaPickrell.singularStartInput n hn s x

end GLNSpde
