import ISDE.Characteristic.MixedFiniteScaling
import ISDE.Characteristic.MixedFiniteResidualMartingales
import ISDE.Characteristic.MixedResidualMartingaleLimit
import ISDE.Characteristic.MixedStrictMass

/-! The coherent random initial laws in the proof of Theorem 1.9
have the same stopped limiting residual identities as strict point laws. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace ISDE

open ISDE.Finite

private theorem measurable_multiplyRow {N : ℕ} :
    Measurable (multiplyFiniteRowByRank : WFin N → WFin N) := by
  have h : Continuous (multiplyFiniteRowByRank : WFin N → WFin N) :=
    (continuous_pi fun i : Fin N =>
      ((continuous_apply i).comp continuous_subtype_val).const_mul (N:ℝ)).subtype_mk _
  exact h.measurable

/-- The embedded finite path kernel, with a scaled finite initial row
as input and the physical path scaled exactly once. -/
noncomputable def embeddedScaledFinitePathKernel (η : ℝ) (n : ℕ) :
    Kernel (WFin (n+1)) (Path OmegaPlus) :=
  (((finiteMatrixSpectralPathFamily η (n+1)).kernel).map embedUnscaledPath).comap
    multiplyFiniteRowByRank measurable_multiplyRow

instance (η : ℝ) (n : ℕ) : IsMarkovKernel (embeddedScaledFinitePathKernel η n) := by
  constructor
  intro x
  rw [embeddedScaledFinitePathKernel, Kernel.comap_apply, Kernel.map_apply _ measurable_embedUnscaledPath]
  exact (Measure.isProbabilityMeasure_map_iff measurable_embedUnscaledPath.aemeasurable).mpr
    (@IsMarkovKernel.isProbabilityMeasure _ _ _ _
      _ (finiteMatrixSpectralPathFamily η (n+1)).markov (multiplyFiniteRowByRank x))

theorem embeddedScaledFinitePathKernel_apply {η : ℝ} (F : FiniteSystem η) (n : ℕ)
    (x : WFin (n+1)) : embeddedScaledFinitePathKernel η n x = (scaledPathLaw F n x).toMeasure := by
  rw [embeddedScaledFinitePathKernel, Kernel.comap_apply, Kernel.map_apply _ measurable_embedUnscaledPath]
  nth_rw 2 [← scale_multiplyFiniteRowByRank (Nat.succ_pos n) x]
  rw [scaledPathLaw_eq_finiteMatrixEmbedded_pointLaw, ProbabilityMeasure.toMeasure_map]
  rfl

theorem coherentFiniteEmbeddedPathLaw_eq_kernel_comp (η : ℝ) (F : FiniteSystem η)
    (m : ProbabilityMeasure OmegaPlus) (n : ℕ) :
    (coherentFiniteEmbeddedPathLaw η m n).toMeasure =
      embeddedScaledFinitePathKernel η n ∘ₘ (coherentFiniteScaledInitialLaw m n).toMeasure := by
  ext A hA
  rw [coherentFiniteEmbeddedPathLaw_apply η F m n A hA]
  let J := embeddedScaledFinitePathKernel η n
  have hm : Measurable (fun x => J x A) := J.measurable_coe hA
  change _ = (((coherentFiniteInitialLaw m n).map scaleFiniteRow).toMeasure.bind J) A
  rw [Measure.bind_apply hA J.aemeasurable, ProbabilityMeasure.toMeasure_map,
    lintegral_map hm continuous_scaleFiniteRow.measurable]
  simp only [J, embeddedScaledFinitePathKernel_apply F n]

/-- The coherent finite SDEs, with their actual untruncated random initial
laws, yield all stopped first and second martingale identities of §4.2. -/
theorem hasExhaustingLocalResidualMartingales_of_coherentScaling {η : ℝ}
    (F : FiniteSystem η) {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P)
    (hScale : IsScalingLimit F Q) (m : ProbabilityMeasure OmegaPlus)
    (hm : ∀ᵐ a ∂m.toMeasure, IsStrict (particles a)) (K : ℕ) :
    HasExhaustingLocalResidualMartingales η K (pathLaw Q m).toMeasure := by
  let ν := coherentFiniteEmbeddedPathLaw η m
  let J (n : ℕ) := embeddedScaledFinitePathKernel η n
  let ρ (n : ℕ) := coherentFiniteScaledInitialLaw m n
  have hν (n : ℕ) : (ν n).toMeasure = J n ∘ₘ (ρ n).toMeasure :=
    coherentFiniteEmbeddedPathLaw_eq_kernel_comp η F m n
  have hs := ae_strict_surplusZero_pathLaw_of_ae_strict_start F Q hScale m hm
  apply hasExhaustingLocalResidualMartingales_of_weak ν (pathLaw Q m)
    (tendsto_coherentFiniteEmbeddedPathLaw η F Q hScale m) _ (hs.mono fun _ hp => hp.1) _ K
  · intro n
    rw [hν n]
    have h := ae_mixedFinitePath_exactImage_driftIntervalIntegrable F n (J n)
      (embeddedScaledFinitePathKernel_apply F n) (ρ n).toMeasure
    exact h.mono fun p hp => ⟨hp.1, fun i =>
      continuous_finiteEmbeddedResidual_of_driftIntervalIntegrable η n i p hp.2⟩
  · intro K R hR T i j hi hj
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with n hin hjn
    rw [hν n]
    obtain ⟨⟨⟨hUi,hU⟩,⟨hVi,hV⟩⟩,hB⟩ := mixedFinite_stoppedEmbeddedResiduals_setIntegral_eq
      F n (J n) (embeddedScaledFinitePathKernel_apply F n) (ρ n) K R hR T i j hi hj
      (Nat.lt_succ_of_le hin) (Nat.lt_succ_of_le hjn)
    exact ⟨⟨hUi,hU,hB.mono fun _ hp t => (hp t).1⟩,
      ⟨hVi,hV,hB.mono fun _ hp t => (hp t).2⟩⟩

end ISDE
