module

public import LaguerrePolyaEvolutions.ProofAssembly
public import LaguerrePolyaEvolutions.PositiveProductIto
public import LaguerrePolyaEvolutions.SignedProductIto
public import LaguerrePolyaEvolutions.SignedSizeCharacteristicsProof
public import LaguerrePolyaEvolutions.SignedStoppedEnergyOfCharacteristics
public import LaguerrePolyaEvolutions.MarkovSemigroup

/-! The paper's theorem statements from the exact upstream path and dual laws.
Both original-filtration reciprocal identities and the signed stopped energy
estimates used for conditional duality are derived internally. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open GLNSpde.Draft
open scoped ProbabilityTheory

namespace LaguerrePolyaEvolutions

theorem theorem1_2_positive_of_enhancedPathLimits
    (hGL : GLEnhancedPathLimitInput) (hRV : RiderValkoEnhancedPathLimitInput) : theorem1_2_positive :=
  theorem1_2_positive_of_productResidualLocalMartingale
    (positive_weakExistence_of_enhancedPathLimits hGL hRV) positiveProductResidualLocalMartingale

theorem corollary1_4_of_identityFiniteMatrixLink_and_glEnhancedPathLimit
    (hMatrix : AhnIdentityFiniteMatrixLink) {X : PathFamily UpsilonPlus}
    (hX : glEnhancedPathLimit (fun _ x => GLNSpde.closedGLFiniteLaw 0 x) X) : corollary1_4 :=
  corollary1_4_of_productResidual_and_jointEnhancedLimit (positiveProductResidualLocalMartingale 0 .gl) hMatrix hX

theorem theorem1_2_of_enhancedPathLimits_and_signedStoppedEnergy
    (hGL : GLEnhancedPathLimitInput) (hRV : RiderValkoEnhancedPathLimitInput)
    (hHP : HuaPickrellEnhancedPathLimitInput) (hEnergy : ∀ a b, SignedProductStoppedEnergyInput a b)
    (hMixed : signedDualMixedExternalInput) : theorem1_2 :=
  theorem1_2_of_enhancedPathLimits_and_stoppedEnergy hGL hRV hHP
    positiveProductResidualLocalMartingale signedProductResidualLocalMartingale_proved hEnergy hMixed

/-- Lemma 2.4 supplies the stopped second-moment data on each original initial
cutoff used in the signed conditional duality argument. -/
theorem signedProductStoppedEnergyInput_proved (a b : ℝ) : SignedProductStoppedEnergyInput a b := by
  intro Ω m P F X hX T K n
  exact (signedSizeCharacteristics_of_weakSolution hX).toStoppedEnergyData K n T

/-- Signed conditional duality (42) from the mixed-chamber law. The original
filtration, initial-event moment bound and finite-dual endpoints are retained. -/
theorem signedChamberDuality_of_mixedSignedDual (hMixed : signedDualMixedExternalInput) (a b : ℝ) :
    SignedChamberDuality a b (signedDualLawFamilyOfInput (signedDualExternalInput_iff_mixed.mpr hMixed) a) := by
  have hMoment : SignedProductStoppedSecondMomentControls a b :=
    fun P F X hX T K n => (signedProductStoppedEnergyInput_proved a b P F X hX T K n).toMomentControl
  let L := signedDualLawFamilyOfInput (signedDualExternalInput_iff_mixed.mpr hMixed) a
  have hDual : SignedChamberDuality a b L :=
    signedChamberDuality_of_productResidualLocalMartingale L
      (signedProductResidualLocalMartingale_proved a b) hMoment.horizonEnvelopes
  exact @hDual

/-- The exact receiving theorem when the upstream results already supply
weak existence at every deterministic state. -/
theorem theorem1_2_of_weakExistence_and_mixedSignedDual
    (hEpos : ∀ (θ : ℝ) (κ : PositiveBranch) (g : EPlus),
      ∃ μ : PathLaw EPlus, AdmitsLaw Subtype.val (positiveDrift θ κ) Q g μ)
    (hEsigned : ∀ (a b : ℝ) (g : E),
      ∃ μ : PathLaw E, AdmitsLaw Subtype.val (signedDrift a b) QHP g μ)
    (hMixed : signedDualMixedExternalInput) : theorem1_2 :=
  theorem1_2_of_chamberDuality hEpos hEsigned positiveChamberDuality
    (fun a b => ⟨_, signedChamberDuality_of_mixedSignedDual hMixed a b⟩)

/-- Exact Theorem 1.2, with the three upstream weak-existence packages and
the genuinely mixed-sign finite dual law stated as premises. -/
theorem theorem1_2_of_enhancedPathLimits_and_mixedSignedDual
    (hGL : GLEnhancedPathLimitInput) (hRV : RiderValkoEnhancedPathLimitInput)
    (hHP : HuaPickrellEnhancedPathLimitInput) (hMixed : signedDualMixedExternalInput) : theorem1_2 :=
  theorem1_2_of_weakExistence_and_mixedSignedDual
    (positive_weakExistence_of_enhancedPathLimits hGL hRV)
    (signed_weakExistence_of_enhancedPathLimits hHP) hMixed

/-- The positive kernel of Proposition 3.5 works on every weak solution's
original filtration, including solutions with random initial states. -/
theorem positive_markovSemigroup_of_enhancedPathLimits
    (hGL : GLEnhancedPathLimitInput) (hRV : RiderValkoEnhancedPathLimitInput)
    (θ : ℝ) (κ : PositiveBranch) :
    ∃ K : Time → Kernel EPlus EPlus, (∀ T, IsMarkovKernel (K T)) ∧ K 0 = Kernel.id ∧
      (∀ r t, K (r + t) = K t ∘ₖ K r) ∧
      ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
        (X : Ω → Path EPlus), WeakSolution Subtype.val (positiveDrift θ κ) Q P F X →
          OriginalFiltrationMarkov (fun r t => K (t - r)) (P : Measure Ω) F X := by
  have hE := positive_weakExistence_of_enhancedPathLimits hGL hRV θ κ
  have hmeas (n : ℕ) (q : Fin n → PositiveRational) : Measurable (positiveRationalProduct n q) :=
    (continuous_positiveProductProbe _ fun i => Rat.cast_nonneg.mpr (q i).2.le).measurable
  have hnorm (n : ℕ) (q : Fin n → PositiveRational) (g : EPlus) :
      ‖positiveRationalProduct n q g‖ ≤ 1 := by
    have hq (i : Fin n) : 0 ≤ ((q i).1 : ℝ) := Rat.cast_nonneg.mpr (q i).2.le
    rw [positiveRationalProduct, Real.norm_of_nonneg (positiveProductProbe_nonneg g _ hq)]
    exact positiveProductProbe_le_one g _ hq
  obtain ⟨D, hDm, hD⟩ := exists_probeDuality_of_distinct_tests hmeas hnorm
    (fun T _ q => (continuous_positiveRationalDualAction θ κ q.1 q.2 T).measurable)
    (PositiveChamberDuality.toRational (positiveChamberDuality θ κ)) hE (fun _ q => exists_positiveProductProbe_approximation q)
  exact exists_positive_markovSemigroup_of_probeDuality θ κ D hDm hD hE

/-- The signed kernel of Proposition 3.5 works on every weak solution's
original filtration, including solutions with random initial states. -/
theorem signed_markovSemigroup_of_enhancedPathLimit_and_mixedSignedDual
    (hHP : HuaPickrellEnhancedPathLimitInput) (hMixed : signedDualMixedExternalInput) (a b : ℝ) :
    ∃ K : Time → Kernel E E, (∀ T, IsMarkovKernel (K T)) ∧ K 0 = Kernel.id ∧
      (∀ r t, K (r + t) = K t ∘ₖ K r) ∧
      ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
        (X : Ω → Path E), WeakSolution Subtype.val (signedDrift a b) QHP P F X →
          OriginalFiltrationMarkov (fun r t => K (t - r)) (P : Measure Ω) F X := by
  have hE := signed_weakExistence_of_enhancedPathLimits hHP a b
  let L := signedDualLawFamilyOfInput (signedDualExternalInput_iff_mixed.mpr hMixed) a
  have hChamber : SignedChamberDuality a b L := signedChamberDuality_of_mixedSignedDual hMixed a b
  obtain ⟨D, hDm, hD⟩ := exists_probeDuality_of_distinct_tests
    (fun n q => (continuous_signedProductProbe (n := n) (fun i => ((q i).1 : ℝ))).measurable)
    (fun _ _ g => norm_signedProductProbe_le_one g _)
    (fun T _ q => (continuous_signedRationalDualAction a b L q.1 q.2 T).measurable)
    (SignedChamberDuality.toRational hChamber) hE (fun _ q => exists_signedProductProbe_approximation q)
  exact exists_signed_markovSemigroup_of_probeDuality a b D hDm hD hE

/-- Weak realisations of the same equation with a common Markov kernel and
common initial law agree on the full compact-open path space. -/
theorem weakSolution_pathLaw_eq_of_common_markov
    {S Ω Ω' : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [PseudoMetrizableSpace S]
    [m : MeasurableSpace Ω] [m' : MeasurableSpace Ω']
    {value : S → Entire} {L : Drift} {Q : Entire → ℂ → ℂ → ℂ}
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path S}
    {P' : ProbabilityMeasure Ω'} {F' : Filtration Time m'} {X' : Ω' → Path S}
    (hX : WeakSolution value L Q P F X) (hX' : WeakSolution value L Q P' F' X')
    {K : Time → Kernel S S} (hK : ∀ t, IsMarkovKernel (K t))
    (hM : OriginalFiltrationMarkov (fun r t => K (t - r)) (P : Measure Ω) F X)
    (hM' : OriginalFiltrationMarkov (fun r t => K (t - r)) (P' : Measure Ω') F' X')
    (h₀ : (P : Measure Ω).map (fun ω => X ω 0) = (P' : Measure Ω').map (fun ω => X' ω 0)) :
    (P : Measure Ω).map X = (P' : Measure Ω').map X' := by
  apply pathLaw_eq_of_originalFiltrationMarkov _ _ (fun r t _ => hK (t - r)) hM hM' h₀
  · intro t
    rw [BorelSpace.measurable_eq (α := S)]
    exact hX.2.2.1 t
  · intro t
    rw [BorelSpace.measurable_eq (α := S)]
    exact hX'.2.2.1 t

/-- Same-initial-law uniqueness for the two positive equations. The two
realisations can live on different probability spaces and filtrations. -/
theorem positive_pathLaw_eq_of_enhancedPathLimits
    (hGL : GLEnhancedPathLimitInput) (hRV : RiderValkoEnhancedPathLimitInput)
    {Ω Ω' : Type} [m : MeasurableSpace Ω] [m' : MeasurableSpace Ω']
    {θ : ℝ} {κ : PositiveBranch}
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path EPlus}
    {P' : ProbabilityMeasure Ω'} {F' : Filtration Time m'} {X' : Ω' → Path EPlus}
    (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    (hX' : WeakSolution Subtype.val (positiveDrift θ κ) Q P' F' X')
    (h₀ : (P : Measure Ω).map (fun ω => X ω 0) = (P' : Measure Ω').map (fun ω => X' ω 0)) :
    (P : Measure Ω).map X = (P' : Measure Ω').map X' := by
  obtain ⟨_, hK, _, _, hM⟩ := positive_markovSemigroup_of_enhancedPathLimits hGL hRV θ κ
  exact weakSolution_pathLaw_eq_of_common_markov hX hX' hK (hM P F X hX) (hM P' F' X' hX') h₀

/-- Same-initial-law uniqueness for the signed equation on the full
compact-open path space of the signed Laguerre–Pólya carrier. -/
theorem signed_pathLaw_eq_of_enhancedPathLimit_and_mixedSignedDual
    (hHP : HuaPickrellEnhancedPathLimitInput) (hMixed : signedDualMixedExternalInput)
    {Ω Ω' : Type} [m : MeasurableSpace Ω] [m' : MeasurableSpace Ω'] {a b : ℝ}
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E}
    {P' : ProbabilityMeasure Ω'} {F' : Filtration Time m'} {X' : Ω' → Path E}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    (hX' : WeakSolution Subtype.val (signedDrift a b) QHP P' F' X')
    (h₀ : (P : Measure Ω).map (fun ω => X ω 0) = (P' : Measure Ω').map (fun ω => X' ω 0)) :
    (P : Measure Ω).map X = (P' : Measure Ω').map X' := by
  obtain ⟨_, hK, _, _, hM⟩ := signed_markovSemigroup_of_enhancedPathLimit_and_mixedSignedDual hHP hMixed a b
  exact weakSolution_pathLaw_eq_of_common_markov hX hX' hK (hM P F X hX) (hM P' F' X' hX') h₀

end LaguerrePolyaEvolutions
