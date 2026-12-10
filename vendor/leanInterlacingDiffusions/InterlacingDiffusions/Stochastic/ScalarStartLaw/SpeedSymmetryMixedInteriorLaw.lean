module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedInteriorAgreement
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryOccupation

/-! The actual compact killed law is exactly the surviving part of the
mixed law. The complementary measure quantifies the difference when the
artificial walls move outward. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l x u C c : ℝ}
  (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

/-- The mixed compact law splits as the genuine strict-survival compact
law plus a positive measure carrying the entire probability of contact
with either artificial wall by the observation time. -/
theorem mixedPath_law_eq_killedLaw_add_contact (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hseg : Icc A C ⊆ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (V : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x) (reflectLower : Bool) (t : ℝ≥0) :
    ∃ η : Measure ℝ, Measure.map (F.mixedPath reflectLower t) P = V.killedLaw t + η ∧
      η univ = 1 - V.killedLaw t univ := by
  have hlu := hlx.trans hxu
  have hI : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  have hs := R.scalePrimitive_strictMonoOn hc (by norm_num : (0 : ℝ) < 1)
    (hI ⟨le_rfl,hlu.le⟩) (hI ⟨hlu.le,le_rfl⟩) hlu
  obtain ⟨n,hn⟩ := scalarInteriorHorizon_covers t
  let S := V.prefix_data n
  let E := {ω | t < scalarInteriorExit S.path l u (scalarInteriorHorizon n) ω}
  have hE : MeasurableSet E := by
    apply ℱ.le t
    simpa only [compl_ofPred,WithTop.coe_le_coe,not_le] using (S.exit_isStoppingTime t).compl
  have hAgree := F.mixedPath_agrees_with_regular_compact_prefix R hc hAl hlx hxu huC hseg hnull
    (scalarInteriorHorizon_pos n) S (V.noise_cap n) (V.noise_bound n) reflectLower
  obtain ⟨X,hXm,hX⟩ := F.exists_mixedPath_measurable_version hs reflectLower
  have hSame : (P.restrict E).map (X t) = V.killedLaw t := by
    rw [V.killedLaw_eq_prefix_of_lt R hlx hxu hI n t hn]
    change (P.restrict E).map (X t) = (P.restrict E).map (S.path t)
    apply Measure.map_congr
    filter_upwards [ae_restrict_of_ae hAgree, ae_restrict_of_ae hX,
      ae_restrict_mem hE] with ω hAg hXω hω
    exact (hXω t).trans (hAg.2 t (show t < scalarInteriorExit S.path l u (scalarInteriorHorizon n) ω from hω).le)
  let η := (P.restrict Eᶜ).map (X t)
  have hSplit : P.map (X t) = V.killedLaw t + η := by
    calc
      _ = (P.restrict E + P.restrict Eᶜ).map (X t) :=
        congrArg (Measure.map (X t)) (Measure.restrict_add_restrict_compl (μ := P) hE).symm
      _ = _ := by rw [Measure.map_add _ _ (hXm t).measurable,hSame]
  have hSum : V.killedLaw t univ + η univ = 1 := by
    rw [← Measure.add_apply, ← hSplit, Measure.map_apply (hXm t).measurable MeasurableSet.univ,
      preimage_univ, measure_univ]
  have hFinite : V.killedLaw t univ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (V.killedLaw_mass_le_one t)
  refine ⟨η, (Measure.map_congr (hX.mono fun _ h => (h t).symm)).trans hSplit, ?_⟩
  exact ENNReal.eq_sub_of_add_eq hFinite ((add_comm _ _).trans hSum)

end InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily
