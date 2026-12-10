module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCoalescingRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorTransport

/-! Exact local-(R) physical realization of the free input to the priority
system on each compact interval. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- One regular scale and one global canonical path family per driver
realize the actual local physical free SDEs on a compact interval. The same
literal paths feed the first-collision and restart results. -/
theorem exists_fixedAnchor_compactFreeScalePaths
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l u C c : ℝ) (hAl : A < l) (hlu : l < u) (huC : u < C) (hc : c ∈ I)
    (hI : Icc A C ⊆ I) (T : ℝ≥0) (hT : 0 < T) :
    ∃ M : RegularScaleModel a b I A C c,
      ∃ Z : ∀ i z, GlobalScalarSolution P (B i) (hB i) ℱ (hBa i) (hind i)
        M.noise M.lip.continuous z,
      ∀ (x : Fin (n+1) → Ioo l u) (i : Fin (n+1)),
        ∃ S : ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
            (fun y => Real.sqrt (2 * a y)) b l u (x i).val T,
          S.path = transformedGlobalScalarPaths M.lip Z M.inverse
            (fun j => scalarScalePrimitive a b c 1 (x j).val) i ∧
          (∀ ω, scalarInteriorExit (Z i (scalarScalePrimitive a b c 1 (x i).val)).path
              (scalarScalePrimitive a b c 1 l) (scalarScalePrimitive a b c 1 u) T ω =
            scalarInteriorExit S.path l u T ω) ∧
          ∃ N : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (N : ℝ) := by
  obtain ⟨M⟩ := exists_regular_scale_model R A C c (hAl.trans (hlu.trans huC)) hI hc
  let Z (i : Fin (n+1)) (z : ℝ) :=
    (exists_global_scalar_bounded (hB i) ℱ (hBa i) (hind i) hNull
      M.noise M.L M.D M.lip M.bound z).some
  refine ⟨M,Z,?_⟩
  intro x i
  exact M.toStoppedAtAnchor R A l (x i).val u C c hc hAl (x i).property.1
    (x i).property.2 huC hI T hT (Z i (scalarScalePrimitive a b c 1 (x i).val))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
