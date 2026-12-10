module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallPicardLaw
public import MatrixBougerol.RelativeNullAugmentation

/-! The actual fixed-wall construction from a deterministic initial state is
measurable in the relative completion of the whole driving Brownian path. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection
open MatrixBougerol.RelativeNullAugmentation MatrixBougerol.CanonicalItoLeftSum
open MatrixBougerol.InitiallyKnownItoReversal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem measurable_relativeCompletion_of_ae_eq {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω} {m : MeasurableSpace Ω}
    {f g : Ω → E} (hf : Measurable[relativeCompletion P m] f) (hg : Measurable[mΩ] g)
    (he : f =ᵐ[P] g) : Measurable[relativeCompletion P m] g := by
  intro A hA
  obtain ⟨_,U,hU,hFU⟩ := hf hA
  exact ⟨hg hA,U,hU,(he.preimage A).symm.trans hFU⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}

private theorem continuousLocalIto_measurable_of_relativeCompletion
    (m : MeasurableSpace Ω) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hBm : ∀ t, Measurable[relativeCompletion P m] (B t))
    (hKm : ∀ t, Measurable[relativeCompletion P m] (K t)) (T : ℝ≥0) :
    Measurable[relativeCompletion P m] (continuousLocalIto hB ℱ hBa hind K hKa hKc T) := by
  have hS (n : ℕ) : Measurable[relativeCompletion P m] (randomLeftSum B K T n) := by
    let : MeasurableSpace Ω := relativeCompletion P m
    unfold randomLeftSum simpleItoSum
    exact Finset.measurable_sum _ fun i _ => (hKm _).mul ((hBm _).sub (hBm _))
  have hJm := (((continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).1 T).mono (ℱ.le T)).measurable
  obtain ⟨ns,_,hSeq⟩ := (continuousLocalIto_leftSum_tendstoInMeasure hB ℱ hBa hind
    K hKa hKc T).exists_seq_tendsto_ae
  let J := fun ω => limUnder atTop (fun n => randomLeftSum B K T (ns n) ω)
  have hJ : Measurable[relativeCompletion P m] J := by
    let : MeasurableSpace Ω := relativeCompletion P m
    exact (StronglyMeasurable.limUnder fun n => (hS (ns n)).stronglyMeasurable).measurable
  exact measurable_relativeCompletion_of_ae_eq hJ hJm (hSeq.mono fun _ h => h.limUnder_eq)

/-- A deterministically started genuine fixed-wall Picard limit is
measurable relative to the completed sigma algebra of its whole driver. -/
theorem fixedWallPicardPrefix_measurable_brownian_completion
    [P.IsComplete] {σ b : ℝ → ℝ} {hσ : Continuous σ} {l u x : ℝ} {T : ℝ≥0}
    (X : FixedWallPicardPrefix P B hB ℱ hBa hind σ b hσ l u T (fun _ => x))
    (hb : Continuous b) (hlu : l < u) :
    Measurable[relativeCompletion P (MeasurableSpace.comap (fun ω t => B t ω) inferInstance)]
      (fun ω t => X.solution.path (min t T) ω) := by
  let m := MeasurableSpace.comap (fun ω t => B t ω) inferInstance
  let m' := relativeCompletion P m
  have hBm (t : ℝ≥0) : Measurable[m'] (B t) := by
    have h := (measurable_pi_apply t).comp
      (Measurable.of_comap_le (show MeasurableSpace.comap (fun ω t => B t ω) inferInstance ≤ m from le_rfl))
    have hm : m ≤ mΩ := by
      let : MeasurableSpace Ω := mΩ
      exact (Measurable.of_eval fun t => ((hBa t).mono (ℱ.le t)).measurable).comap_le
    exact h.mono (le_relativeCompletion P m hm) le_rfl
  have hXm (n : ℕ) (t : ℝ≥0) : Measurable[m'] (X.iterate n t) := by
    induction n generalizing t with
    | zero =>
      rw [X.iterate_zero]
      exact measurable_const
    | succ n ih =>
      let K := fun t ω => σ (X.iterate n t ω)
      let D := fun t ω => b (X.iterate n t ω)
      have hKa : StronglyAdapted ℱ K := fun t =>
        hσ.comp_stronglyMeasurable (X.iterate_adapted n t)
      have hDa : StronglyAdapted ℱ D := fun t =>
        hb.comp_stronglyMeasurable (X.iterate_adapted n t)
      have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
        Eventually.of_forall fun ω => hσ.comp (X.iterate_continuous n ω)
      let J := continuousLocalIto hB ℱ hBa hind K hKa hKc
      have hJ (t : ℝ≥0) : Measurable[m'] (J t) :=
        continuousLocalIto_measurable_of_relativeCompletion m K hKa hKc hBm
          (fun s => hσ.measurable.comp (ih s)) t
      have hD (t : ℝ≥0) : Measurable[m'] (adaptedTimePrimitive D t) := by
        let : MeasurableSpace Ω := m'
        apply Measurable.limsup
        intro n
        apply Finset.measurable_fun_sum
        intro i _
        exact (hb.measurable.comp (ih _)).mul_const _
      have hInput (s : ℝ≥0) : Measurable[m'] (fun ω => (X.data n ω).input s) := by
        let v := fun ω => x + adaptedTimePrimitive D s ω + J s ω
        have hv : Measurable[m'] v := ((measurable_const.add (hD s)).add (hJ s))
        have hvAmbient : Measurable[mΩ] v :=
          hv.mono (relativeCompletion_le P m) le_rfl
        have he : v =ᵐ[P] fun ω => (X.data n ω).input s := by
          filter_upwards [X.data_input] with ω he
          dsimp only [v]
          rw [adaptedTimePrimitive_eq_integral D ω (hb.comp (X.iterate_continuous n ω)),
            he n s, X.iterate_initial n ω]
        have hAmbient : Measurable[mΩ] (fun ω => (X.data n ω).input s) := by
          let : MeasurableSpace Ω := mΩ
          exact hvAmbient.congr_ae he
        exact measurable_relativeCompletion_of_ae_eq hv hAmbient he
      have hData : Measurable[m'] (fun ω => X.data n ω) := by
        let : MeasurableSpace Ω := m'
        have hi : Measurable (fun ω => (X.data n ω).input) :=
          ContinuousMap.measurable_iff_eval.mpr hInput
        have hf := (measurable_fixedWallReflectionData l u hlu).comp hi
        convert hf using 1
        funext ω
        exact (fixedWallReflectionData_eq_of_walls _ l u hlu (X.data_walls n ω).1
          (X.data_walls n ω).2).symm
      rw [X.iterate_succ]
      exact (ContinuousMap.measurable_eval t).comp (measurable_globalMap.comp hData)
  let : MeasurableSpace Ω := m'
  apply Measurable.of_eval
  intro t
  let g := fun ω => limUnder atTop (fun n => X.iterate n (min t T) ω)
  have hg : Measurable[m'] g :=
    (StronglyMeasurable.limUnder fun n => (hXm n (min t T)).stronglyMeasurable).measurable
  have he : g =ᵐ[P] X.solution.path (min t T) :=
    X.iterate_limit.mono fun _ h => (h (min t T) (min_le_right _ _)).limUnder_eq
  exact measurable_relativeCompletion_of_ae_eq hg
    (((X.solution.adapted (min t T)).mono (ℱ.le _)).measurable) he

/-- A deterministic-start actual reflected prefix is independent of every
sigma algebra independent of the whole Brownian path. -/
theorem fixedWallPicardPrefix_indep
    [P.IsComplete] {σ b : ℝ → ℝ} {hσ : Continuous σ} {l u x : ℝ} {T : ℝ≥0}
    (X : FixedWallPicardPrefix P B hB ℱ hBa hind σ b hσ l u T (fun _ => x))
    (hb : Continuous b) (hlu : l < u) {m : MeasurableSpace Ω}
    (hI : Indep (MeasurableSpace.comap (fun ω t => B t ω) inferInstance) m P) :
    Indep (MeasurableSpace.comap (fun ω t => X.solution.path (min t T) ω) inferInstance) m P :=
  indep_of_indep_of_le_left (indep_relativeCompletion_left P hI)
    (fixedWallPicardPrefix_measurable_brownian_completion X hb hlu).comap_le

end InterlacingDiffusions.Stochastic.ScalarStartLaw
