module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallCountable
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallStability
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RoundedStart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartMixtureLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PathLaw

/-! Conditional path law from an arbitrary initially measurable
state on an actual fixed compact reflecting interval. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {hσc : Continuous σ} {l u : ℝ} {T : ℝ≥0}
  {Lσ Lb C : ℝ≥0}
  (hlu : l ≤ u) (hσ : LipschitzOnWith Lσ σ (Icc l u))
  (hb : LipschitzOnWith Lb b (Icc l u)) (hσb : ∀ z ∈ Icc l u, ‖σ z‖ ≤ (C : ℝ))
  (Z : ∀ x : Icc l u, FixedWallPicardPrefix P B hB ℱ hBa hind σ b hσc l u T (fun _ => x.1))

include hlu hσ hb hσb

/-- Deterministic initial approximations converge for each observation
of the actual capped reflected solution. -/
theorem fixedWallPicardPrefix_tendstoInMeasure_of_start
    (xs : ℕ → Icc l u) (x : Icc l u) (hx : Tendsto xs atTop (𝓝 x)) (t : ℝ≥0) :
    TendstoInMeasure P (fun n => (Z (xs n)).solution.path (min t T))
      atTop ((Z x).solution.path (min t T)) := by
  apply fixedWallPrefix_tendstoInMeasure_of_initial
    (fun n => (Z (xs n)).solution) (Z x).solution hlu Lσ Lb C hσ hb hσb _ t
  have hc := (continuous_subtype_val.tendsto x).comp hx
  have h := (hc.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => (x : ℝ)) atTop (𝓝 (x : ℝ)))).abs
  simpa only [(Z _).initial, integral_const, probReal_univ, one_smul, sub_self, abs_zero,
    Function.comp_def] using h

/-- The capped law of the actual fixed-wall family is a measurable
function of the initial location inside the interval. -/
theorem measurable_fixedWallPicardPrefix_pathLaw :
    Measurable (fun x => Measure.map (fun ω t => (Z x).solution.path (min t T) ω) P) := by
  apply measurable_path_law_of_coordinate_tendstoInMeasure
  · exact fun x t => (((Z x).solution.adapted (min t T)).mono (ℱ.le (min t T))).measurable
  · exact fixedWallPicardPrefix_tendstoInMeasure_of_start hlu hσ hb hσb Z

/-- Conditioning on any initial event, the entire capped solution
trajectory has the actual mixture of deterministic-start reflected paths. -/
theorem fixedWallPrefix_pathLaw_eq_bind
    [P.IsComplete] (hsep : l < u) (hbc : Continuous b)
    (Y : FixedWallPrefixEquation P B hB ℱ hBa hind σ b l u T)
    (hIndependent : Indep (MeasurableSpace.comap (fun ω t => B t ω) inferInstance) (ℱ 0) P)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    Measure.map (fun ω t => Y.path (min t T) ω) (P.restrict A) =
      (Measure.map (fun ω => projIcc l u hlu (Y.path 0 ω)) (P.restrict A)).bind
        (fun x => Measure.map (fun ω t => (Z x).solution.path (min t T) ω) P) := by
  let η := fun ω => projIcc l u hlu (Y.path 0 ω)
  let i := fun n ω => roundedStartIndex n (Y.path 0 ω)
  let a := fun n j => projIcc l u hlu (roundedStartValue n j)
  let ξ := fun n ω => a n (i n ω)
  have hη₀ : Measurable[ℱ 0] η := continuous_projIcc.measurable.comp (Y.adapted 0).measurable
  have hηm : Measurable η := hη₀.mono (ℱ.le 0) le_rfl
  have hi (n : ℕ) : Measurable[ℱ 0] (i n) :=
    (measurable_roundedStartIndex n).comp (Y.adapted 0).measurable
  have ha (n : ℕ) : Measurable (a n) :=
    continuous_projIcc.measurable.comp (measurable_roundedStartValue n)
  have hξm (n : ℕ) : Measurable (ξ n) :=
    (ha n).comp ((hi n).mono (ℱ.le 0) le_rfl)
  let X := fun n => countableFixedWallPrefix (hi n) (fun j => (Z (a n j)).solution)
  have hX0 (n : ℕ) (ω : Ω) : (X n).path 0 ω = (ξ n ω : ℝ) :=
    (Z (ξ n ω)).initial ω
  have hY0 : ∀ᵐ ω ∂P, (η ω : ℝ) = Y.path 0 ω := by
    filter_upwards [Y.lower_bound,Y.upper_bound] with ω hl hu
    have hmem : Y.path 0 ω ∈ Icc l u := ⟨hl 0 bot_le,hu 0 bot_le⟩
    change (projIcc l u hlu (Y.path 0 ω) : ℝ) = Y.path 0 ω
    rw [projIcc_of_mem hlu hmem]
  have hdiff (n : ℕ) : ∀ᵐ ω ∂P, |(X n).path 0 ω-Y.path 0 ω| ≤ 1/(n+1 : ℝ) := by
    filter_upwards [hY0] with ω hω
    have h := (LipschitzWith.projIcc hlu).dist_le_mul
      (roundedStartValue n (i n ω)) (Y.path 0 ω)
    simp only [NNReal.coe_one,one_mul,Subtype.dist_eq,Real.dist_eq] at h
    rw [hX0,← hω]
    exact h.trans (by
      rw [abs_sub_comm]
      exact abs_sub_roundedStartValue_le n (Y.path 0 ω))
  have hinit (n : ℕ) : (∫ ω, |(X n).path 0 ω-Y.path 0 ω| ∂P) ≤ 1/(n+1 : ℝ) := by
    have hm : AEStronglyMeasurable (fun ω => |(X n).path 0 ω - Y.path 0 ω|) P :=
      (continuous_abs.comp_stronglyMeasurable
        ((((X n).adapted 0).sub (Y.adapted 0)).mono (ℱ.le 0))).aestronglyMeasurable
    have hi := (integrable_const (1/(n+1 : ℝ))).mono' hm (by
      simpa only [Real.norm_eq_abs,abs_abs] using hdiff n)
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae hi (integrable_const (1/(n+1 : ℝ))) (hdiff n)
  have hInitLimit : Tendsto (fun n => ∫ ω, |(X n).path 0 ω-Y.path 0 ω| ∂P) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hinit
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hClose (t : ℝ≥0) : TendstoInMeasure (P.restrict A)
      (fun n => (X n).path (min t T)) atTop (Y.path (min t T)) := by
    have h := fixedWallPrefix_tendstoInMeasure_of_initial X Y hlu Lσ Lb C hσ hb hσb hInitLimit t
    intro ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => bot_le) (fun _ => Measure.restrict_le_self _)
  let K := fun x => Measure.map (fun ω t => (Z x).solution.path (min t T) ω) P
  have hK : Measurable K := measurable_fixedWallPicardPrefix_pathLaw hlu hσ hb hσb Z
  have hMix (n : ℕ) : Measure.map (fun ω t => (X n).path (min t T) ω) (P.restrict A) =
      (Measure.map (ξ n) (P.restrict A)).bind K := by
    have h := countable_select_map_restrict_eq_bind (P := P) (ℱ.le 0) (hi n)
      (X := fun j ω t => (Z (a n j)).solution.path (min t T) ω)
      (fun j => Measurable.of_eval fun t =>
        (((Z (a n j)).solution.adapted (min t T)).mono (ℱ.le (min t T))).measurable)
      (fun j => (fixedWallPicardPrefix_indep (Z (a n j)) hbc hsep hIndependent).symm) hA
    change _ = (Measure.map (a n ∘ i n) (P.restrict A)).bind K
    rw [← Measure.map_map (ha n) ((hi n).mono (ℱ.le 0) le_rfl),
      Measure.bind_map (ha n).aemeasurable hK.aemeasurable]
    exact h
  exact pathLaw_eq_bind_of_coordinate_limit
    (fun x ω t => (Z x).solution.path (min t T) ω)
    (fun x t => (((Z x).solution.adapted (min t T)).mono (ℱ.le (min t T))).measurable) hK
    (fixedWallPicardPrefix_tendstoInMeasure_of_start hlu hσ hb hσb Z)
    ξ η hξm hηm (ae_of_all _ (fun ω =>
      (continuous_projIcc.tendsto (Y.path 0 ω)).comp (roundedStartValue_tendsto (Y.path 0 ω))))
    (fun n ω t => (X n).path (min t T) ω) (fun ω t => Y.path (min t T) ω)
    (fun n t => (((X n).adapted (min t T)).mono (ℱ.le (min t T))).measurable)
    (fun t => ((Y.adapted (min t T)).mono (ℱ.le (min t T))).measurable)
    hClose hMix

end InterlacingDiffusions.Stochastic.ScalarStartLaw
