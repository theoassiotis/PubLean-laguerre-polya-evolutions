module

public import GLNSpde.Finite.HuaPickrellAdapterSDE
public import GLNSpde.Finite.ClosedPositiveSDE
public import GLNSpde.Finite.MatrixGLTrace

/-! Full-measure continuous-path realization of native HP trajectories.
Only the receiving full Brownian family and native strong trajectory are
inputs; no stronger production dependency pin or equilibrium result is used. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde
open Draft

/-- Any actual native strong HP trajectory on the supplied full Brownian
basis gives a continuous weak law for the exact paper equation (14), from
any closed-chamber initial row. A full-measure trace bundles the paths and
preserves the original filtration and whole-future independence. -/
theorem huaPickrell_exists_weakLawWithRawLaw_of_native_trajectory
    {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration Time mΩ) (B : Fin n → Ω → Path ℝ)
    (hB : isBrownianFamily P F B) (s : ℂ) (x : HuaPickrell.Chamber n)
    (X : Time → Ω → HuaPickrell.Chamber n)
    (hX : HuaPickrell.IsStrongHPPath s (huaPickrellBasisOfBrownianFamily hB) x X) :
    ∃ μ : PathLaw (W n), startsAt μ (huaPickrellChamberToW x) ∧
      solvesSDE μ (fun y i => y.1 i) (fun y i => hpFiniteDiffusion y.1 i)
        (fun y i => hpFiniteDrift s y.1 i) ∧
      (μ : Measure (Path (W n))).map (fun p : Path (W n) => fun t => p t) =
        P.map (fun ω t => huaPickrellChamberToW (X t ω)) := by
  have hTraj := hX.1.1
  have hRaw := huaPickrell_native_trajectory_dyadic F B hB s x X hX
  obtain ⟨G, hG, hfull, hprops⟩ := exists_measurable_full_set hTraj.continuous
  let Q : Measure G := P.comap Subtype.val
  haveI : IsProbabilityMeasure Q := fullMeasureTrace_probability G hG hfull
  have hMP : MeasurePreserving (Subtype.val : G → Ω) Q P := fullMeasureTrace_inclusion P G hG hfull
  let Ft := traceFiltration F G
  let C : Fin n → G → Path ℝ := fun i ω => B i ω.val
  have hC : isBrownianFamily Q Ft C := isBrownianFamily_trace hB G hG hfull
  let Y : G → Path (W n) := fun ω =>
    ⟨fun t => huaPickrellChamberToW (X t ω),
      (huaPickrellChamberHomeomorph n).continuous.comp (hprops ω ω.property)⟩
  have hXm (t : Time) : Measurable (X t) := ((hTraj.adapted t).mono (F.le t)).measurable
  have hY : Measurable Y := ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((huaPickrellChamberHomeomorph n).continuous.measurable.comp (hXm t)).comp measurable_subtype_coe
  have hYa (t : Time) : Measurable[Ft t] (fun ω => Y ω t) :=
    (huaPickrellChamberHomeomorph n).continuous.measurable.comp
      ((hTraj.adapted t).measurable.comp (comap_measurable Subtype.val))
  let μ : PathLaw (W n) := Q.toProbabilityMeasure.map Y
  refine ⟨μ, ?_, ?_, ?_⟩
  · change ∀ᵐ p ∂Q.map Y, p 0 = huaPickrellChamberToW x
    rw [ae_map_iff hY.aemeasurable]
    · exact (hMP.quasiMeasurePreserving.ae hTraj.initial).mono fun ω h =>
        congrArg huaPickrellChamberToW h
    · exact measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
  · refine ⟨G, inferInstance, Q.toProbabilityMeasure, Ft, Y, (fun i => C i.rev), hY, rfl,
      ?_, ?_, isBrownianFamily_precomp hC Fin.rev Fin.rev_injective, ?_, ?_⟩
    · intro t
      rw [← BorelSpace.measurable_eq (α := W n)]
      exact hYa t
    · intro i t
      exact ((continuous_apply i).comp continuous_subtype_val).measurable.comp (hYa t)
    · exact hMP.quasiMeasurePreserving.ae hRaw.1
    · intro i T
      have hHm (t : Time) : Measurable
          (fun ω => hpFiniteDiffusion (huaPickrellChamberToW (X t ω)).1 i) := by
        simp_rw [huaPickrell_sigma_eq]
        exact ((hTraj.integrandAdapted i.rev t).mono (F.le t)).measurable
      have hBm (t : Time) : Measurable (fun ω => B i.rev ω t) :=
        (ContinuousMap.measurable_eval t).comp (hB.1 i.rev)
      have hmesh (k : ℕ) : Measurable
          (itoSum (fun t ω => hpFiniteDiffusion (huaPickrellChamberToW (X t ω)).1 i)
            (fun t ω => B i.rev ω t) T k) := by
        unfold itoSum
        apply Finset.measurable_sum
        intro j _
        exact (hHm _).mul ((hBm _).sub (hBm _))
      have hp := matrix_tendstoInMeasure_pullback (Subtype.val : G → Ω) hMP
        (fun k => itoSum (fun t ω => hpFiniteDiffusion (huaPickrellChamberToW (X t ω)).1 i)
          (fun t ω => B i.rev ω t) T k) _ (fun k => (hmesh k).aestronglyMeasurable) (hRaw.2 i T)
      exact hp
  · have hE : Measurable (fun p : Path (W n) => fun t => p t) :=
      Measurable.of_eval fun t => ContinuousMap.measurable_eval t
    have hU : Measurable (fun ω t => huaPickrellChamberToW (X t ω)) :=
      Measurable.of_eval fun t => (huaPickrellChamberHomeomorph n).continuous.measurable.comp (hXm t)
    change (Q.map Y).map (fun p : Path (W n) => fun t => p t) = _
    rw [Measure.map_map hE hY]
    change Q.map ((fun ω t => huaPickrellChamberToW (X t ω)) ∘ Subtype.val) = _
    rw [← Measure.map_map hU measurable_subtype_coe, hMP.map_eq]

/-- The receiving weak law, with the full original raw-path-law bridge
available in the stronger declaration above. -/
theorem huaPickrell_exists_weakLaw_of_native_trajectory
    {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration Time mΩ) (B : Fin n → Ω → Path ℝ)
    (hB : isBrownianFamily P F B) (s : ℂ) (x : HuaPickrell.Chamber n)
    (X : Time → Ω → HuaPickrell.Chamber n)
    (hX : HuaPickrell.IsStrongHPPath s (huaPickrellBasisOfBrownianFamily hB) x X) :
    ∃ μ : PathLaw (W n), startsAt μ (huaPickrellChamberToW x) ∧
      solvesSDE μ (fun y i => y.1 i) (fun y i => hpFiniteDiffusion y.1 i)
        (fun y i => hpFiniteDrift s y.1 i) := by
  obtain ⟨μ, h0, hSDE, _⟩ := huaPickrell_exists_weakLawWithRawLaw_of_native_trajectory F B hB s x X hX
  exact ⟨μ, h0, hSDE⟩

end GLNSpde
