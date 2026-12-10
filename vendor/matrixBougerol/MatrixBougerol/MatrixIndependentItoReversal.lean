module

public import MatrixBougerol.IndependentItoReversal
public import MatrixBougerol.WholePathMeasurability
public import MatrixBougerol.VariationProcess

/-!
Fixed-horizon reversal of the genuine matrix-forcing coordinate integrals.
Each scalar B driver has its own literal initially enlarged filtration, which
reveals the whole independent W path. No common-filtration identification or
multiplicative-process reversal is asserted here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixItoProduct MatrixBougerol.VariationProcess
open MatrixBougerol.IndependentInitialEnlargement
open MatrixBougerol.IndependentItoReversal MatrixBougerol.ExtendedBrownianReversal
open MatrixBougerol.InitiallyKnownItoReversal

namespace MatrixBougerol.MatrixIndependentItoReversal

variable {Ω n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ}
  {W : ι → ℝ≥0 → Ω → ℝ}

/-- Source forcing coordinates are measurable for the whole multiplicative
driver path whenever M is adapted to that driver's natural filtration. -/
theorem forcingCoordinate_wholePath
    (mW : ∀ a t, Measurable (W a t))
    (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMa : StronglyAdapted (FiniteBrownianFiltration.naturalFiltration mW) M)
    (a : n × n × Bool) (r : Bool) (i j : n) (t : ℝ≥0) :
    StronglyMeasurable[
      MeasurableSpace.comap (fun ω (p : ι × ℝ≥0) => W p.1 p.2 ω) inferInstance]
      (matrixEntryCoordinate (interiorDiffusion M a) r i j t) :=
  WholePathMeasurability.stronglyMeasurable_wholePath mW _
    (interiorDiffusion_coordinate_adapted _ M hMa a r i j) t

section Integrals

variable (hB : ∀ a, IsBrownianReal (B a) P)
  (hW : IsGaussianProcess (fun p : ι × ℝ≥0 => W p.1 p.2) P)
  (mB : ∀ a t, Measurable (B a t)) (mW : ∀ a t, Measurable (W a t))
  (hBW : ∀ a, IndepFun (fun ω t => B a t ω)
    (fun ω (p : ι × ℝ≥0) => W p.1 p.2 ω) P)
  (M : ℝ≥0 → Ω → Matrix n n ℂ)
  (hMa : StronglyAdapted (FiniteBrownianFiltration.naturalFiltration mW) M)
  (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))

/-- Literal forward source-forcing scalar integral, in the a-specific
Brownian filtration initially enlarged by the complete W path. -/
noncomputable def forwardCoordinateIntegral (a : n × n × Bool)
    (r : Bool) (i j : n) (T : ℝ≥0) : Ω → ℝ :=
  continuousLocalIto (hB a) (enlargedFiltration (mB a) (fun p : ι × ℝ≥0 => mW p.1 p.2))
    (stronglyAdapted_B (mB a) (fun p : ι × ℝ≥0 => mW p.1 p.2))
    (fun _s _t hst => increment_indep_enlarged_past (hB a).toIsPreBrownianReal hW
      (mB a) (fun p : ι × ℝ≥0 => mW p.1 p.2) (hBW a) hst)
    (matrixEntryCoordinate (interiorDiffusion M a) r i j)
    (initiallyKnown_adapted _ _ (fun t =>
      (forcingCoordinate_wholePath mW M hMa a r i j t).mono le_sup_right))
    (interiorDiffusion_coordinate_continuous M hMc a r i j) T

/-- Literal reversed source-forcing scalar integral. The convention is
R(t)=B(T-t)-B(T), and the coefficient is evaluated at T-t. -/
noncomputable def reverseCoordinateIntegral (a : n × n × Bool)
    (r : Bool) (i j : n) (T : ℝ≥0) : Ω → ℝ :=
  let mR := fun t => measurable_extendedReversal_eval (mB a) T t
  continuousLocalIto (extendedReversal_isBrownianReal (hB a) T)
    (enlargedFiltration mR (fun p : ι × ℝ≥0 => mW p.1 p.2))
    (stronglyAdapted_B mR (fun p : ι × ℝ≥0 => mW p.1 p.2))
    (fun s t hst => increment_indep_enlarged_past
      (extendedReversal_isPreBrownianReal (hB a).toIsPreBrownianReal T) hW
      mR (fun p : ι × ℝ≥0 => mW p.1 p.2)
      (indepFun_extendedReversal_wholePath (hBW a) T) hst)
    (fun t ω => matrixEntryCoordinate (interiorDiffusion M a) r i j (T - t) ω)
    (initiallyKnown_adapted _ _ (fun t =>
      (forcingCoordinate_wholePath mW M hMa a r i j (T - t)).mono le_sup_right))
    ((interiorDiffusion_coordinate_continuous M hMc a r i j).mono
      fun _ h => h.comp (by fun_prop)) T

/-- Actual canonical reversal, with no amplitude or moment premise on M. -/
theorem forcing_coordinate_reversal (a : n × n × Bool)
    (r : Bool) (i j : n) (T : ℝ≥0) :
    forwardCoordinateIntegral hB hW mB mW hBW M hMa hMc a r i j T =ᵐ[P]
      fun ω => -reverseCoordinateIntegral hB hW mB mW hBW M hMa hMc a r i j T ω := by
  exact independent_ito_reversal (hB a) hW (mB a) (fun p : ι × ℝ≥0 => mW p.1 p.2)
    (hBW a) T (matrixEntryCoordinate (interiorDiffusion M a) r i j)
    (forcingCoordinate_wholePath mW M hMa a r i j)
    (interiorDiffusion_coordinate_continuous M hMc a r i j)

/-- Finite matrix-entry assembly of the actual source forcing reversal.
The integrands are M(D_a+D_a†)M†/sqrt(2), not deterministic approximations. -/
theorem matrix_forcing_reversal (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ r i j,
      (∑ a, forwardCoordinateIntegral hB hW mB mW hBW M hMa hMc a r i j T ω) =
        -(∑ a, reverseCoordinateIntegral hB hW mB mW hBW M hMa hMc a r i j T ω) := by
  have he := ae_all_iff.mpr fun a => ae_all_iff.mpr fun r =>
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      forcing_coordinate_reversal hB hW mB mW hBW M hMa hMc a r i j T
  filter_upwards [he] with ω hω
  intro r i j
  calc
    _ = ∑ a, -reverseCoordinateIntegral hB hW mB mW hBW M hMa hMc a r i j T ω :=
      Finset.sum_congr rfl fun a _ => hω a r i j
    _ = _ := Finset.sum_neg_distrib _

end Integrals

end MatrixBougerol.MatrixIndependentItoReversal
