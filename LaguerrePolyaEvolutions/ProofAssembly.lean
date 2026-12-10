module

public import LaguerrePolyaEvolutions.PositiveChamberProof
public import LaguerrePolyaEvolutions.SignedDualEndpoints
public import LaguerrePolyaEvolutions.AhnJointLimit
public import LaguerrePolyaEvolutions.WeakExistenceInputs
public import LaguerrePolyaEvolutions.SignedHorizonEnvelope
public import LaguerrePolyaEvolutions.SignedStoppedSizeBound

/-! The theorem targets with the remaining stochastic proof inputs stated
explicitly. The intermediate results use Assiotis–Li (46), (48)–(51). -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

/-- The positive part of Proposition 3.5, for a fixed branch and parameter.
Weak existence at all states supplies the repeated-argument extensions and
the measure valued transition function. -/
theorem admitsLaw_eq_of_positiveChamberDuality {θ : ℝ} {κ : PositiveBranch}
    (hD : PositiveChamberDuality θ κ)
    (hE : ∀ g : EPlus, ∃ μ : PathLaw EPlus, AdmitsLaw Subtype.val (positiveDrift θ κ) Q g μ)
    {g : EPlus} {μ ν : PathLaw EPlus}
    (hμ : AdmitsLaw Subtype.val (positiveDrift θ κ) Q g μ)
    (hν : AdmitsLaw Subtype.val (positiveDrift θ κ) Q g ν) : μ = ν := by
  have hmeas (n : ℕ) (q : Fin n → PositiveRational) : Measurable (positiveRationalProduct n q) :=
    (continuous_positiveProductProbe _ fun i => Rat.cast_nonneg.mpr (q i).2.le).measurable
  have hnorm (n : ℕ) (q : Fin n → PositiveRational) (g : EPlus) :
      ‖positiveRationalProduct n q g‖ ≤ 1 := by
    have hq (i : Fin n) : 0 ≤ ((q i).1 : ℝ) := Rat.cast_nonneg.mpr (q i).2.le
    rw [positiveRationalProduct, Real.norm_of_nonneg (positiveProductProbe_nonneg g _ hq)]
    exact positiveProductProbe_le_one g _ hq
  obtain ⟨D, hDm, hD⟩ := exists_probeDuality_of_distinct_tests hmeas hnorm
    (fun T _ q => (continuous_positiveRationalDualAction θ κ q.1 q.2 T).measurable)
    hD.toRational hE (fun _ q => exists_positiveProductProbe_approximation q)
  obtain ⟨K, _, hK⟩ := exists_positive_markovFamily_of_probeDuality θ κ D hDm hD hE
  exact admitsLaw_unique_of_originalFiltrationMarkovTerminals
    (K := fun r t => K (t - r)) (fun P F X hX _ => hK P F X hX) hμ hν

/-- The positive branch needs only its product identity (46) and deterministic
weak existence. No signed finite diffusion or signed estimates enter it. -/
theorem theorem1_2_positive_of_productResidualLocalMartingale
    (hE : ∀ (θ : ℝ) (κ : PositiveBranch) (g : EPlus),
      ∃ μ : PathLaw EPlus, AdmitsLaw Subtype.val (positiveDrift θ κ) Q g μ)
    (hM : ∀ θ κ, PositiveProductResidualLocalMartingale θ κ) : theorem1_2_positive := by
  intro θ κ g
  obtain ⟨μ, hμ⟩ := hE θ κ g
  exact ⟨μ, hμ, fun ν hν => admitsLaw_eq_of_positiveChamberDuality
    (positiveChamberDuality_of_productResidualLocalMartingale (hM θ κ)) (hE θ κ) hν hμ⟩

/-- The `exp (-z)` uniqueness step needs the positive product identity only at
`(θ, κ) = (0, 0)` and weak existence for that same equation at every state. -/
theorem expNegWeakPathLawUnique_of_productResidualLocalMartingale
    (hE : ∀ g : EPlus, ∃ μ : PathLaw EPlus, AdmitsLaw Subtype.val (positiveDrift 0 .gl) Q g μ)
    (hM : PositiveProductResidualLocalMartingale 0 .gl) : ExpNegWeakPathLawUnique := by
  intro g _ μ ν hμ hν
  exact admitsLaw_eq_of_positiveChamberDuality
    (positiveChamberDuality_of_productResidualLocalMartingale hM) hE hμ hν

/-- Corollary 1.4 from the local positive identity at `(θ, κ) = (0, 0)` and
the exact finite and limiting GL links. The global enhanced GL limit supplies
weak existence and identifies the reference solution from the identity. -/
theorem corollary1_4_of_productResidual_and_jointEnhancedLimit
    (hM : PositiveProductResidualLocalMartingale 0 .gl) (hMatrix : AhnIdentityFiniteMatrixLink)
    {X : PathFamily UpsilonPlus}
    (hX : glEnhancedPathLimit (fun _ x => GLNSpde.closedGLFiniteLaw 0 x) X) : corollary1_4 := by
  have hE (g : EPlus) : ∃ μ : PathLaw EPlus, AdmitsLaw Subtype.val (positiveDrift 0 .gl) Q g μ :=
    ⟨_, gl_admitsLaw_of_enhancedPathLimit 0 hX g⟩
  exact corollary1_4_of_jointEnhancedLimit (expNegWeakPathLawUnique_of_productResidualLocalMartingale hE hM)
    hMatrix hX

/-- Theorem 1.2 with the positive local identity (46), the mixed-sign finite
dual, and the signed chamber identity (42) for the resulting family explicit. -/
theorem theorem1_2_of_positiveProductResidual_and_mixedSignedDual
    (hEpos : ∀ (θ : ℝ) (κ : PositiveBranch) (g : EPlus),
      ∃ μ : PathLaw EPlus, AdmitsLaw Subtype.val (positiveDrift θ κ) Q g μ)
    (hEsigned : ∀ (a b : ℝ) (g : E),
      ∃ μ : PathLaw E, AdmitsLaw Subtype.val (signedDrift a b) QHP g μ)
    (hM : ∀ θ κ, PositiveProductResidualLocalMartingale θ κ)
    (hL : signedDualMixedExternalInput)
    (hD : ∀ a b, SignedChamberDuality a b (signedDualLawFamilyOfInput
      (signedDualExternalInput_iff_mixed.mpr hL) a)) : theorem1_2 :=
  theorem1_2_of_chamberDuality hEpos hEsigned
    (fun θ κ => positiveChamberDuality_of_productResidualLocalMartingale (hM θ κ))
    (fun a b => ⟨_, hD a b⟩)

/-- Theorem 1.2 from the pinned finite families and the three enhanced limit
inputs. The positive local identity and the signed chamber duality are explicit. -/
theorem theorem1_2_of_enhancedPathLimits_and_duality
    (hGL : GLEnhancedPathLimitInput) (hRV : RiderValkoEnhancedPathLimitInput)
    (hHP : HuaPickrellEnhancedPathLimitInput)
    (hM : ∀ θ κ, PositiveProductResidualLocalMartingale θ κ)
    (hL : signedDualMixedExternalInput)
    (hD : ∀ a b, SignedChamberDuality a b (signedDualLawFamilyOfInput
      (signedDualExternalInput_iff_mixed.mpr hL) a)) : theorem1_2 :=
  theorem1_2_of_positiveProductResidual_and_mixedSignedDual
    (positive_weakExistence_of_enhancedPathLimits hGL hRV)
    (signed_weakExistence_of_enhancedPathLimits hHP) hM hL hD

/-- Both chamber dualities follow from their product local martingales (46),
the signed horizon envelope from (28), and the mixed-sign law in Lemma 3.2.
The three enhanced limit inputs supply deterministic-start weak existence. -/
theorem theorem1_2_of_enhancedPathLimits_and_productResiduals
    (hGL : GLEnhancedPathLimitInput) (hRV : RiderValkoEnhancedPathLimitInput)
    (hHP : HuaPickrellEnhancedPathLimitInput)
    (hPositive : ∀ θ κ, PositiveProductResidualLocalMartingale θ κ)
    (hSigned : ∀ a b, SignedProductResidualLocalMartingale a b)
    (hMoment : ∀ a b, SignedProductHorizonEnvelopes a b)
    (hMixed : signedDualMixedExternalInput) : theorem1_2 :=
  theorem1_2_of_enhancedPathLimits_and_duality hGL hRV hHP hPositive hMixed
    (fun a b => signedChamberDuality_of_productResidualLocalMartingale
      (signedDualLawFamilyOfInput (signedDualExternalInput_iff_mixed.mpr hMixed) a)
      (hSigned a b) (hMoment a b))

/-- Theorem 1.2 with the remaining signed moment step recorded at the
stopped expectation inequality, before the checked Grönwall and Fatou steps. -/
theorem theorem1_2_of_enhancedPathLimits_and_stoppedMomentControls
    (hGL : GLEnhancedPathLimitInput) (hRV : RiderValkoEnhancedPathLimitInput)
    (hHP : HuaPickrellEnhancedPathLimitInput)
    (hPositive : ∀ θ κ, PositiveProductResidualLocalMartingale θ κ)
    (hSigned : ∀ a b, SignedProductResidualLocalMartingale a b)
    (hMoment : ∀ a b, SignedProductStoppedSecondMomentControls a b)
    (hMixed : signedDualMixedExternalInput) : theorem1_2 :=
  theorem1_2_of_enhancedPathLimits_and_productResiduals hGL hRV hHP hPositive hSigned
    (fun a b => SignedProductStoppedSecondMomentControls.horizonEnvelopes (hMoment a b)) hMixed

/-- The stopped data for the signed branch, at the exact initial cutoffs of
Proposition 3.3. The continuous Doob and Grönwall bounds follow. -/
def SignedProductStoppedEnergyInput (a b : ℝ) : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path E), WeakSolution Subtype.val (signedDrift a b) QHP P F X →
    ∀ (T : Time) (K n : ℕ), SignedStoppedEnergyData P F a b X (signedInitialSizeCutoff X K) n T

/-- Theorem 1.2 at the stopped-energy boundary of Lemma 2.4. The combined
proof checks the Doob bound, Volterra estimate, Grönwall and Fatou internally. -/
theorem theorem1_2_of_enhancedPathLimits_and_stoppedEnergy
    (hGL : GLEnhancedPathLimitInput) (hRV : RiderValkoEnhancedPathLimitInput)
    (hHP : HuaPickrellEnhancedPathLimitInput)
    (hPositive : ∀ θ κ, PositiveProductResidualLocalMartingale θ κ)
    (hSigned : ∀ a b, SignedProductResidualLocalMartingale a b)
    (hEnergy : ∀ a b, SignedProductStoppedEnergyInput a b)
    (hMixed : signedDualMixedExternalInput) : theorem1_2 := by
  apply theorem1_2_of_enhancedPathLimits_and_stoppedMomentControls hGL hRV hHP hPositive hSigned _ hMixed
  intro a b Ω m P F X hX T K n
  exact (hEnergy a b P F X hX T K n).toMomentControl

end LaguerrePolyaEvolutions
