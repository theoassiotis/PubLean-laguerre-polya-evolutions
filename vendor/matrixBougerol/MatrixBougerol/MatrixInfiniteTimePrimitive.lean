module

public import MatrixBougerol.MatrixInitialCoefficientItoSDE
public import MatrixBougerol.Equation6CoordinateLipschitz
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Almost-sure improper limits of the actual entrywise matrix time
primitive. A measurable terminal value is constructed from the actual adapted
primitive at integer times, avoiding an assumed measurable path integral. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.MatrixInitialCoefficientItoSDE
open MatrixBougerol.MatrixItoProduct

namespace MatrixBougerol.MatrixInfiniteTimePrimitive

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- An actual real matrix coordinate as a continuous real linear map. -/
noncomputable def coordinateMap (c : n × n × Bool) : Matrix n n ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj c).comp Equation6CoordinateLipschitz.coordinatesLinear

/-- Measurable terminal coordinate, defined using literal adapted time
primitives at integer times. Its relation to the improper integral is proved. -/
noncomputable def terminalCoordinate (F : ℝ≥0 → Ω → Matrix n n ℂ) (c : n × n × Bool) (ω : Ω) : ℝ :=
  limsup (fun k : ℕ => adaptedTimePrimitive (fun t ω => coordinatesOfMatrix (F t ω) c) (k:ℝ≥0) ω) atTop

noncomputable def terminalMatrix (F : ℝ≥0 → Ω → Matrix n n ℂ) (ω : Ω) : Matrix n n ℂ :=
  matrixOfCoordinates (fun c => terminalCoordinate F c ω)

/-- Each genuine coordinate improper integral is the limit of its finite
nonnegative-time integrals. Matrix Bochner integrability supplies coordinate
integrability through the concrete continuous linear coordinate map. -/
lemma coordinate_integral_tendsto (F : ℝ≥0 → Ω → Matrix n n ℂ) (ω : Ω)
    (hFI : IntegrableOn (fun r : ℝ => F r.toNNReal ω) (Ici 0) volume) (c : n × n × Bool) :
    Tendsto (fun T : ℝ≥0 => ∫ r in Ioc (0:ℝ) (T:ℝ), coordinatesOfMatrix (F r.toNNReal ω) c)
      atTop (𝓝 (∫ r in Ioi (0:ℝ), coordinatesOfMatrix (F r.toNNReal ω) c)) := by
  have hci : IntegrableOn (fun r : ℝ => coordinatesOfMatrix (F r.toNNReal ω) c) (Ici 0) volume :=
    (coordinateMap c).integrable_comp hFI
  have hc := hci.mono_set Ioi_subset_Ici_self
  have h := intervalIntegral_tendsto_integral_Ioi (0:ℝ) hc
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  convert h using 1
  funext T
  exact (intervalIntegral.integral_of_le T.coe_nonneg).symm

omit [DecidableEq n] in
lemma terminalMatrix_measurable (ℱ : Filtration ℝ≥0 mΩ)
    (F : ℝ≥0 → Ω → Matrix n n ℂ) (hFa : StronglyAdapted ℱ F) :
    Measurable (terminalMatrix F) := by
  have hcoord (c : n × n × Bool) : StronglyAdapted ℱ (fun t ω => coordinatesOfMatrix (F t ω) c) :=
    fun t => (coordinateMap c).continuous.comp_stronglyMeasurable (hFa t)
  have hm (c : n × n × Bool) : Measurable (terminalCoordinate F c) := by
    apply Measurable.limsup
    intro k
    exact (((adaptedTimePrimitive_stronglyAdapted ℱ _ (hcoord c)) (k:ℝ≥0)).mono
      (ℱ.le (k:ℝ≥0))).measurable
  exact Equation6CoordinateLipschitz.matrixLinear.continuous.measurable.comp (Measurable.of_eval hm)

/-- Actual continuous adapted matrix time primitives have an ambient
measurable almost-sure limit when their actual matrix paths are integrable
on the nonnegative half-line. No moment bound or convergence premise is used. -/
theorem matrixTimeIntegral_converges (ℱ : Filtration ℝ≥0 mΩ)
    (F : ℝ≥0 → Ω → Matrix n n ℂ) (hFa : StronglyAdapted ℱ F)
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω))
    (hFI : ∀ᵐ ω ∂P, IntegrableOn (fun r : ℝ => F r.toNNReal ω) (Ici 0) volume) :
    ∃ L : Ω → Matrix n n ℂ, Measurable L ∧ ∀ᵐ ω ∂P,
      Tendsto (fun T : ℝ≥0 => matrixTimeIntegral F T ω) atTop (𝓝 (L ω)) := by
  refine ⟨terminalMatrix F,terminalMatrix_measurable ℱ F hFa,?_⟩
  filter_upwards [hFc,hFI] with ω hc hi
  have ht (c : n × n × Bool) := coordinate_integral_tendsto F ω hi c
  have he (c : n × n × Bool) : terminalCoordinate F c ω =
      ∫ r in Ioi (0:ℝ), coordinatesOfMatrix (F r.toNNReal ω) c := by
    have hp := adaptedTimePrimitive_eq_integral (fun t ω => coordinatesOfMatrix (F t ω) c) ω
      ((coordinateMap c).continuous.comp hc)
    have hseq := (ht c).comp (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k:ℝ≥0)) atTop atTop)
    have hs : Tendsto (fun k : ℕ => adaptedTimePrimitive
        (fun t ω => coordinatesOfMatrix (F t ω) c) (k:ℝ≥0) ω) atTop
        (𝓝 (∫ r in Ioi (0:ℝ), coordinatesOfMatrix (F r.toNNReal ω) c)) :=
      hseq.congr' (Eventually.of_forall fun k : ℕ => (hp (k:ℝ≥0)).symm)
    exact hs.limsup_eq
  have hvec : Tendsto
      (fun T : ℝ≥0 => fun c : n × n × Bool => ∫ r in Ioc (0:ℝ) (T:ℝ), coordinatesOfMatrix (F r.toNNReal ω) c)
      atTop (𝓝 (fun c => terminalCoordinate F c ω)) := by
    apply tendsto_pi_nhds.mpr
    intro c
    rw [he c]
    exact ht c
  have hmat := (Equation6CoordinateLipschitz.matrixLinear.continuous.tendsto _).comp hvec
  convert hmat using 1
  · funext T i j
    apply Complex.ext <;> rfl
  · rfl

end MatrixBougerol.MatrixInfiniteTimePrimitive
