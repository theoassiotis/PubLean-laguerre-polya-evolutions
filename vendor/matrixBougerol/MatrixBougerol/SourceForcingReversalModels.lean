module

public import MatrixBougerol.SourceForcingReversalBasic
public import MatrixBougerol.WholePathMeasurability
public import MatrixBougerol.MultiplicativeReverseAdaptation
public import MatrixBougerol.CanonicalItoDriverNeg

/-! Literal per-coordinate initial enlargements and their derived Brownian
conditions for source forcing reversal. The entire independent W path is
revealed initially; no anticipating terminal inverse is used in the original
forward filtration. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.IndependentInitialEnlargement MatrixBougerol.IndependentItoReversal
open MatrixBougerol.ExtendedBrownianReversal MatrixBougerol.CanonicalItoDriverNeg
open MatrixBougerol.WholePathMeasurability MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.MultiplicativeReverseAdaptation

namespace MatrixBougerol.SourceForcingReversalModels

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B W : (n × n × Bool) → ℝ≥0 → Ω → ℝ}

noncomputable def forwardFiltration (mB : ∀ a t, Measurable (B a t))
    (mW : ∀ a t, Measurable (W a t)) (a : n × n × Bool) : Filtration ℝ≥0 mΩ :=
  enlargedFiltration (mB a) (fun p : (n × n × Bool) × ℝ≥0 => mW p.1 p.2)

noncomputable def reverseFiltration (mB : ∀ a t, Measurable (B a t))
    (mW : ∀ a t, Measurable (W a t)) (T : ℝ≥0) (a : n × n × Bool) : Filtration ℝ≥0 mΩ :=
  enlargedFiltration (fun t => measurable_extendedReversal_eval (mB a) T t)
    (fun p : (n × n × Bool) × ℝ≥0 => mW p.1 p.2)

omit [Fintype n] [DecidableEq n] in
theorem forward_adapted (mB : ∀ a t, Measurable (B a t))
    (mW : ∀ a t, Measurable (W a t)) (a : n × n × Bool) :
    StronglyAdapted (forwardFiltration mB mW a) (B a) := stronglyAdapted_B _ _

omit [Fintype n] [DecidableEq n] in
theorem reverse_adapted (mB : ∀ a t, Measurable (B a t))
    (mW : ∀ a t, Measurable (W a t)) (T : ℝ≥0) (a : n × n × Bool) :
    StronglyAdapted (reverseFiltration mB mW T a) (extendedReversal (B a) T) := stronglyAdapted_B _ _

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure P] in
theorem forward_indep (hB : ∀ a, IsBrownianReal (B a) P)
    (hW : IsGaussianProcess (driver W) P)
    (mB : ∀ a t, Measurable (B a t)) (mW : ∀ a t, Measurable (W a t))
    (hBW : ∀ a, IndepFun (fun ω t => B a t ω) (fun ω p => driver W p ω) P)
    (a : n × n × Bool) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance)
      (forwardFiltration mB mW a s) P :=
  increment_indep_enlarged_past (hB a).toIsPreBrownianReal hW (mB a) (fun p => mW p.1 p.2) (hBW a) hst

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure P] in
theorem reverse_indep (hB : ∀ a, IsBrownianReal (B a) P)
    (hW : IsGaussianProcess (driver W) P)
    (mB : ∀ a t, Measurable (B a t)) (mW : ∀ a t, Measurable (W a t))
    (hBW : ∀ a, IndepFun (fun ω t => B a t ω) (fun ω p => driver W p ω) P)
    (T : ℝ≥0) (a : n × n × Bool) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => extendedReversal (B a) T t ω-extendedReversal (B a) T s ω) inferInstance)
      (reverseFiltration mB mW T a s) P :=
  increment_indep_enlarged_past (extendedReversal_isPreBrownianReal (hB a).toIsPreBrownianReal T)
    hW (fun t => measurable_extendedReversal_eval (mB a) T t) (fun p => mW p.1 p.2)
    (indepFun_extendedReversal_wholePath (hBW a) T) hst

omit [DecidableEq n] in
theorem ratio_initial_measurable (mW : ∀ a t, Measurable (W a t))
    (M K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMW : StronglyAdapted (naturalFiltration mW) M) (hKW : StronglyAdapted (naturalFiltration mW) K)
    (T u : ℝ≥0) : StronglyMeasurable[
      MeasurableSpace.comap (fun ω p => driver W p ω) inferInstance] (reverseMultiplicative M K T u) :=
  (stronglyMeasurable_wholePath mW K hKW T).mul
    (stronglyMeasurable_wholePath mW M hMW (T-min u T))

omit [Fintype n] [DecidableEq n] in
theorem signed_reverse_adapted (mB : ∀ a t, Measurable (B a t))
    (mW : ∀ a t, Measurable (W a t)) (T : ℝ≥0) (a : n × n × Bool) :
    StronglyAdapted (reverseFiltration mB mW T a) (negDriver (extendedReversal (B a) T)) :=
  negDriver_adapted _ _ (reverse_adapted mB mW T a)

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure P] in
theorem signed_reverse_indep (hB : ∀ a, IsBrownianReal (B a) P)
    (hW : IsGaussianProcess (driver W) P)
    (mB : ∀ a t, Measurable (B a t)) (mW : ∀ a t, Measurable (W a t))
    (hBW : ∀ a, IndepFun (fun ω t => B a t ω) (fun ω p => driver W p ω) P)
    (T : ℝ≥0) (a : n × n × Bool) :
    ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => negDriver (extendedReversal (B a) T) t ω-negDriver (extendedReversal (B a) T) s ω) inferInstance)
      (reverseFiltration mB mW T a s) P :=
  negDriver_increment_indep _ _ (reverse_indep hB hW mB mW hBW T a)

end MatrixBougerol.SourceForcingReversalModels
