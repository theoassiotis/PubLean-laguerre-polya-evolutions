module

public import MatrixBougerol.MultiplicativeRowEnergyRate
public import MatrixBougerol.WNaturalVariationConstructionMatrices

/-! Source-native multiplicative decay without an invertibility premise.
The inverse property is produced by the closed M/K construction and actual
unrestricted same-driver uniqueness before the row-energy rate is applied. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.JointSourceMatrices MatrixBougerol.MatrixItoProduct
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.WNaturalVariationConstructionMatrices

namespace MatrixBougerol.MultiplicativeRowEnergy

variable {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
  {P : Measure Ω} [IsProbabilityMeasure P]
  (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
  (mB : ∀ j t, Measurable (B j t)) (hpath : iIndepFun (fun j ω t => B j t ω) P)
  (ν : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ)
  (hMa : StronglyAdapted (naturalFiltration mB) M)
  (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
  (hM0 : ∀ᵐ ω ∂P, M 0 ω = 1)
  (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
    matrixEntryCoordinate M r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
      matrixEntryCoordinate (fun t ω => (-ν) • M t ω) r i j u.toNNReal ω) =ᵐ[P]
    matrixIntegralValue B hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
      (native_increment_indep B hB mB hpath)
      forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T)

include hM0 hMI

/-- Every actual natural-filtration multiplicative solution starting at I
inherits invertibility from the constructed M/K solution; it is not an input. -/
theorem natural_multiplicative_isUnit : ∀ᵐ ω ∂P, ∀ t, IsUnit (M t ω) := by
  obtain ⟨N,K,hNa,_hKa,hNc,_hKc,hinit,hinv,hNI,_hKI,_hKadjI⟩ :=
    exists_W_natural_source_matrices B hB mB hpath (-ν)
  have heq := MatrixMultiplicativeUniqueness.matrix_multiplicative_pathwise_unique B hB
    (naturalFiltration mB) (stronglyAdapted_coordinate mB) (native_increment_indep B hB mB hpath)
    (fun a b hab s t _ => distinct_increment_indepFun hpath a b hab s t)
    (fun a b _ _s _t hst => pair_increment_indep_past
      (fun a => (hB a).toIsPreBrownianReal) mB hpath a b hst)
    (-ν) M N hMa hNa hMc hNc hM0 (hinit.mono fun _ h => h.1) hMI hNI
  filter_upwards [heq,hinv] with ω he hi
  intro t
  rw [he t]
  exact (hi t).1

/-- Source-native exact operator-norm growth rate, with no spectral,
invertibility, bracket, or moment hypothesis beyond the actual source model. -/
theorem natural_multiplicative_operatorNorm_log_rate [Nonempty n] :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => Real.log ‖M t ω‖ / (t : ℝ)) atTop
      (𝓝 (((Fintype.card n : ℝ)-1)/2-ν)) :=
  multiplicative_operatorNorm_log_rate B hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
    (native_increment_indep B hB mB hpath)
    (fun a b hab s t _ => distinct_increment_indepFun hpath a b hab s t)
    (fun a b _ _s _t hst => pair_increment_indep_past
      (fun a => (hB a).toIsPreBrownianReal) mB hpath a b hst)
    ν M hMa hMc hMI (natural_multiplicative_isUnit B hB mB hpath ν M hMa hMc hM0 hMI)

/-- Lemma 2.2's exact threshold produces an actual eventual exponential
envelope for every natural source solution, not just a chosen representative. -/
theorem natural_multiplicative_eventual_exponential_decay [Nonempty n]
    (hν : ((Fintype.card n : ℝ)-1)/2 < ν) :
    ∀ᵐ ω ∂P, ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ‖M t ω‖ ≤ Real.exp (-c * (t : ℝ)) :=
  multiplicative_eventual_exponential_decay B hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
    (native_increment_indep B hB mB hpath)
    (fun a b hab s t _ => distinct_increment_indepFun hpath a b hab s t)
    (fun a b _ _s _t hst => pair_increment_indep_past
      (fun a => (hB a).toIsPreBrownianReal) mB hpath a b hst)
    ν M hMa hMc hMI (natural_multiplicative_isUnit B hB mB hpath ν M hMa hMc hM0 hMI) hν

/-- Source-native all-time envelope with the deterministic exponent required
for infinite-horizon forcing estimates, without an inverse or moment premise. -/
theorem natural_multiplicative_global_exponential_envelope [Nonempty n]
    (hν : ((Fintype.card n : ℝ)-1)/2 < ν) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0,
      ‖M t ω‖ ≤ C * Real.exp (-((2*ν-(Fintype.card n : ℝ)+1)/4) * (t : ℝ)) :=
  multiplicative_global_exponential_envelope B hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
    (native_increment_indep B hB mB hpath)
    (fun a b hab s t _ => distinct_increment_indepFun hpath a b hab s t)
    (fun a b _ _s _t hst => pair_increment_indep_past
      (fun a => (hB a).toIsPreBrownianReal) mB hpath a b hst)
    ν M hMa hMc hMI (natural_multiplicative_isUnit B hB mB hpath ν M hMa hMc hM0 hMI) hν

end MatrixBougerol.MultiplicativeRowEnergy
