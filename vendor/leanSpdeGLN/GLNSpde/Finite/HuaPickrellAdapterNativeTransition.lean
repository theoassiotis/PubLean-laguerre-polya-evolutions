module

public import GLNSpde.Finite.HuaPickrellAdapterNative
public import HuaPickrell.FiniteLawIdentification

/-! The native Lemma 4.2 supplies a transition-law witness for the process
whose full raw law is represented by the receiving weak law. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace GLNSpde
open Draft

def huaPickrellConstructedBasis (n : ℕ) :
    HuaPickrell.BrownianBasis n (ConstructedLogBrownianSpace n) (constructedLogBrownianMeasure n) :=
  huaPickrellBasisOfBrownianFamily (logBrownianFamily n)

/-- Native finite semigroup and actual transition law, coupled to the exact
receiving continuous weak law through equality of their entire raw path
laws. This retains every finite cylinder for later law-identification work. -/
theorem exists_finiteHP_law_with_native_transition (n : ℕ) (hn : 0 < n) (s : ℂ) (x : W n) :
    ∃ K : HuaPickrell.MarkovSemigroup (HuaPickrell.Chamber n),
      HuaPickrell.IsFiniteHPSemigroup.{0} s n K ∧
      ∃ X : Time → ConstructedLogBrownianSpace n → HuaPickrell.Chamber n,
        HuaPickrell.IsStrongHPPath s (huaPickrellConstructedBasis n) (huaPickrellChamberOfW x) X ∧
        HuaPickrell.HasTransitionLaw (huaPickrellConstructedBasis n) K X ∧
        ∃ μ : PathLaw (W n), startsAt μ x ∧
          solvesSDE μ (fun y i => y.1 i) (fun y i => hpFiniteDiffusion y.1 i)
            (fun y i => hpFiniteDrift s y.1 i) ∧
          (μ : Measure (Path (W n))).map (fun p : Path (W n) => fun t => p t) =
            (constructedLogBrownianMeasure n).map (fun ω t => huaPickrellChamberToW (X t ω)) := by
  obtain ⟨K, hK, _⟩ := HuaPickrell.lemma42.{0} s n hn
  have hK' := hK
  obtain ⟨p, S, _, _, hR⟩ := hK
  obtain ⟨X, hX, hLaw⟩ := hR (ConstructedLogBrownianSpace n) (constructedLogBrownianMeasure n)
    (huaPickrellConstructedBasis n) (huaPickrellChamberOfW x)
  obtain ⟨μ, hμ0, hSDE, hRaw⟩ := huaPickrell_exists_weakLawWithRawLaw_of_native_trajectory
    (constructedLogBrownianFiltration n) (LogBrownianDrivers n) (logBrownianFamily n) s
      (huaPickrellChamberOfW x) X hX
  refine ⟨K, hK', X, hX, hLaw, μ, ?_, hSDE, hRaw⟩
  change startsAt μ ((huaPickrellChamberHomeomorph n) ((huaPickrellChamberHomeomorph n).symm x)) at hμ0
  simpa only [Homeomorph.apply_symm_apply] using hμ0

end GLNSpde
