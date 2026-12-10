module

public import GLNSpde.Finite.MatrixGLSpectralReferenceProbability

/-! Exact probability estimate for the actual compact exit from a checked
same-driver local coupling. This separates the deterministic comparison,
full-trace law transport, and reference-law compact exhaustion. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
namespace GLNSpde
open Draft

/-- A local actual/reference coupling bounds the genuine matrix exit
probability by the bad compact-control probability in the reference law. -/
theorem matrix_stratumExit_probability_le_reference_bad
    {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration Time mΩ) (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ ω, Continuous (fun t => M t ω)) (m : ℕ) (T : Time)
    (hzero : ∀ᵐ ω ∂P, glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)
    (μ : Measure (Path (StrictY n))) (G : Set Ω) (hG : MeasurableSet G) (hfull : ∀ᵐ ω ∂P, ω ∈ G)
    (Y : G → Path (StrictY n)) (hYm : Measurable Y)
    (hYlaw : (P.comap (Subtype.val : G → Ω)).map Y = μ)
    (hcmp : ∀ᵐ (ω : G) ∂(P.comap (Subtype.val : G → Ω)), ∀ S : Time,
      S/4 ≤ spectralChartStratumExit M m T ω → spectralChartEdgeLogProcess M S ω = (Y ω S).val) :
    P {ω | spectralChartStratumExit M m T ω < T} ≤ μ (matrixSpectralReferenceGood n m T)ᶜ := by
  have hτtop := boundedClosedExitTime_measurable_of_continuous F _
      (fun t => (continuous_spectralChartStratumSensor n m).comp_stronglyMeasurable
        (glGramCoordinates_adapted F M hMa t))
      (fun ω => (continuous_spectralChartStratumSensor n m).comp
        (spectralChart_continuous_gramCoordinates.comp (hMc ω))) T
  have hτ : Measurable (spectralChartStratumExit M m T) := by
    simpa only [spectralChartStratumExit, WithTop.untopD_coe] using
      ((hτtop.mono (F.le T) le_rfl).untopD 0)
  have hA : MeasurableSet {ω | spectralChartStratumExit M m T ω < T} := measurableSet_lt hτ measurable_const
  have hbad : MeasurableSet (matrixSpectralReferenceGood n m T)ᶜ :=
    (isOpen_matrixSpectralReferenceGood n m T).measurableSet.compl
  have hMP := fullMeasureTrace_inclusion P G hG hfull
  have hcontain : (Subtype.val : G → Ω) ⁻¹' {ω | spectralChartStratumExit M m T ω < T} ≤ᵐ[P.comap Subtype.val]
      Y ⁻¹' (matrixSpectralReferenceGood n m T)ᶜ := by
    filter_upwards [hcmp,hMP.quasiMeasurePreserving.ae hzero] with ω hcmp h0
    intro hlt
    change Y ω ∉ matrixSpectralReferenceGood n m T
    intro hgood
    have he := spectralChartStratumExit_eq_horizon_of_logReference_bounds M m T ω.val (hMc ω.val) h0 (Y ω) hcmp
      (fun t ht => (hgood t ht).1) (fun t ht => (hgood t ht).2.1) (fun t ht => (hgood t ht).2.2)
    have hlt' : spectralChartStratumExit M m T ω.val < T := hlt
    exact hlt'.ne he
  calc
    P {ω | spectralChartStratumExit M m T ω < T} =
        (P.comap Subtype.val) ((Subtype.val : G → Ω) ⁻¹' {ω | spectralChartStratumExit M m T ω < T}) :=
      (hMP.measure_preimage hA.nullMeasurableSet).symm
    _ ≤ (P.comap Subtype.val) (Y ⁻¹' (matrixSpectralReferenceGood n m T)ᶜ) := measure_mono_ae hcontain
    _ = μ (matrixSpectralReferenceGood n m T)ᶜ := by rw [← hYlaw,Measure.map_apply hYm hbad]

/-- Eventual reference bounds imply actual compact-exit probabilities vanish. -/
theorem matrix_stratumExit_probability_tendsto_zero_of_reference_bounds
    {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (M : Process Ω (ComplexMatrix n)) (T : Time)
    (μ : Measure (Path (StrictY n))) [IsFiniteMeasure μ]
    (hbound : ∀ᶠ m in atTop, P {ω | spectralChartStratumExit M m T ω < T} ≤
      μ (matrixSpectralReferenceGood n m T)ᶜ) :
    Tendsto (fun m => P {ω | spectralChartStratumExit M m T ω < T}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  filter_upwards [hbound,ENNReal.tendsto_nhds_zero.mp
    (matrixSpectralReferenceBad_probability_tendsto_zero μ T) δ hδ] with m hm hμ
  exact hm.trans hμ

/-- Vanishing exit probabilities imply an actual finite stratum reaches the
full horizon almost surely, rather than merely clocks converging to it. -/
theorem matrix_stratumExit_ae_exists_horizon_of_probability_tendsto_zero
    {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (M : Process Ω (ComplexMatrix n)) (T : Time)
    (hprob : Tendsto (fun m => P {ω | spectralChartStratumExit M m T ω < T}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∃ m, spectralChartStratumExit M m T ω = T := by
  let A := {ω | ∀ m, spectralChartStratumExit M m T ω < T}
  have hle (m : ℕ) : P A ≤ P {ω | spectralChartStratumExit M m T ω < T} :=
    measure_mono fun ω hω => hω m
  have hz : P A = 0 := le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hprob (Filter.Eventually.of_forall hle)) bot_le
  have hnot : ∀ᵐ ω ∂P, ¬∀ m, spectralChartStratumExit M m T ω < T := by
    apply ae_iff.mpr
    simpa only [not_not] using hz
  filter_upwards [hnot] with ω hω
  by_contra hn
  apply hω
  intro m
  exact lt_of_le_of_ne (boundedClosedExitTime_le _ T ω)
    (fun he => hn ⟨m,he⟩)

end GLNSpde
