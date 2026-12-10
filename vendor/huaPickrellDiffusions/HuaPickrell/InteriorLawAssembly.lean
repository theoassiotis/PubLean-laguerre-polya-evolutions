module

public import HuaPickrell.KilledDoobLaw
public import HuaPickrell.AdditiveEndpoint
public import HuaPickrell.IntertwiningDensity
import Mathlib.Tactic








@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace HuaPickrell.InteriorLawAssembly

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}



theorem hpDensity_eq_zero_of_not_strict (s : ℂ) (p : TransitionDensity) (t : Time)
    (x y : Chamber n) (hy : ¬ Strict y) : hpDensity s p t x y = 0 := by
  unfold hpDensity
  rw [vandermonde_eq_zero_of_not_strict y hy, zero_div, mul_zero, zero_mul]

/-- The ambient row version of the canonical source density is measurable,
including away from the strict chamber. -/
theorem continuous_rowDensity (s : ℂ) (t : Time) (ht : 0 < t) (x : Fin n → ℝ) :
    Continuous (KilledDoobLaw.rowDensity s (ScalarGauge.primalDensity s n) t x) := by
  unfold KilledDoobLaw.rowDensity
  apply (KilledDoobLaw.continuous_terminalFactor s x t).mul
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun y : Fin n → ℝ => ScalarGauge.primalDensity s n t (x i) (y j))
  have hc : Continuous (fun y : Fin n → ℝ => (x i, y j)) :=
    continuous_const.prodMk (continuous_apply j)
  simpa only [Function.comp_def] using
    ((ScalarGauge.isScalarDiffusion_primal.{0} s n).2.1 t ht).comp hc

/-- The chamber determinant measure pushes forward to exactly the strict
ambient determinant measure. Tied monotone rows contribute zero density. -/
theorem map_chamber_density (s : ℂ) (t : Time) (ht : 0 < t) (x : Chamber n) :
    ((chamberVolume n).withDensity
      (fun y => ENNReal.ofReal (hpDensity s (ScalarGauge.primalDensity s n) t x y))).map
        (Subtype.val : Chamber n → Fin n → ℝ) =
      ((volume : Measure (Fin n → ℝ)).restrict {y | StrictMono y}).withDensity
        (fun y => ENNReal.ofReal (KilledDoobLaw.rowDensity s (ScalarGauge.primalDensity s n) t x.val y)) := by
  classical
  let g := fun y : Fin n → ℝ => ENNReal.ofReal
    (KilledDoobLaw.rowDensity s (ScalarGauge.primalDensity s n) t x.val y)
  have hg : Measurable g := (continuous_rowDensity s t ht x.val).measurable.ennreal_ofReal
  change ((chamberVolume n).withDensity (fun y : Chamber n => g y.val)).map Subtype.val = _
  rw [KilledDoobLaw.map_withDensity_comp (chamberVolume n) Subtype.val measurable_subtype_coe g hg,
    chamberVolume_map_val]
  rw [← withDensity_indicator (chamber_measurable n) g,
    ← withDensity_indicator (isOpen_strictRows n).measurableSet g]
  congr 1
  funext y
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hs : StrictMono y
  · rw [ite_eq_left hs, ite_eq_left hs.monotone]
  · by_cases hm : Monotone y
    · have hzero : KilledDoobLaw.rowDensity s (ScalarGauge.primalDensity s n) t x.val y = 0 :=
        (KilledDoobLaw.rowDensity_eq_hpDensity s _ t x ⟨y, hm⟩).trans
          (hpDensity_eq_zero_of_not_strict s _ t x ⟨y, hm⟩ hs)
      simp only [ite_eq_right hs, ite_eq_left hm, g, hzero, ENNReal.ofReal_zero]
    · rw [ite_eq_right hs, ite_eq_right hm]

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]




theorem kernel_density_of_terminal_law
    (D : BrownianBasis n Ω μ) (E : BrownianBasis n Ξ ν) (s : ℂ)
    (P : MarkovSemigroup (Chamber n)) {x : Chamber n} (hx : Strict x)
    {X : Time → Ω → Chamber n} (hX : IsHPSolution s D x X)
    (hLaw : HasTransitionLaw D P X) {Z : Time → Ξ → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution E (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x.val Z)
    {T : Time} (hT : 0 < T)
    (hterminal : μ.map (fun ω => (X T ω).val) =
      (KilledDoobLaw.horizonMeasure (μ := ν) s x.val Z T).map (Z T)) :
    (∀ y, 0 ≤ hpDensity s (ScalarGauge.primalDensity s n) T x y) ∧
      P.kernel T x = (chamberVolume n).withDensity
        (fun y => ENNReal.ofReal (hpDensity s (ScalarGauge.primalDensity s n) T x y)) := by
  constructor
  · intro y
    by_cases hy : Strict y
    · exact KilledDoobLaw.hpDensity_nonneg E s hx hZ hT y hy
    · rw [hpDensity_eq_zero_of_not_strict s _ T x y hy]
  · apply (measurableEmbedding_chamber_val n).map_injective
    rw [map_chamber_density s T hT x]
    rw [← measure_map_eq_kernel_of_initial hLaw hX.1.initial T]
    have hXm : Measurable (X T) := ((hX.1.adapted T).mono (D.filtration.le T)).measurable
    rw [Measure.map_map measurable_subtype_coe hXm]
    exact hterminal.trans (KilledDoobLaw.terminal_density_law E s hx hZ hT).2

/-- The precise remaining strict endpoint-law obligation, restricted to one
actual canonical Brownian basis at each dimension. All path and kernel
existence results used to turn it into Lemma 4.2 are already proved. -/
def StrictEndpointLawIdentification : Prop :=
  ∀ (s : ℂ) (n : ℕ) (_hn : 0 < n) (x : Chamber n), Strict x →
    ∀ (X : Time → (Fin n → Time → ℝ) → Chamber n),
      IsStrongHPPath s (EndpointSemigroup.referenceBasis n) x X →
      ∀ (Z : Time → (Fin n → Time → ℝ) → Fin n → ℝ),
        ProductScalar.IsProductSolution (EndpointSemigroup.referenceBasis n)
          (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x.val Z →
        ∀ T : Time, 0 < T →
          (EndpointSemigroup.referenceMeasure n).map (fun ω => (X T ω).val) =
            (KilledDoobLaw.horizonMeasure (μ := EndpointSemigroup.referenceMeasure n) s x.val Z T).map (Z T)



theorem canonical_hasHPInteriorDensity (h : StrictEndpointLawIdentification)
    (s : ℂ) (n : ℕ) (hn : 0 < n) :
    HasHPInteriorDensity s (ScalarGauge.primalDensity s n) (hpMarkovSemigroup s n hn) := by
  intro T hT x hx
  let D := EndpointSemigroup.referenceBasis n
  obtain ⟨X, hX, hLaw⟩ := realizes_hpMarkovSemigroup.{0} s n hn
    (Fin n → Time → ℝ) (EndpointSemigroup.referenceMeasure n) D x
  obtain ⟨Z, hZ⟩ := ProductScalar.exists_productSolution D
    (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x.val
  exact kernel_density_of_terminal_law D D s (hpMarkovSemigroup s n hn) hx hX.1 hLaw hZ hT
    (h s n hn x hx X hX Z hZ T hT)

universe u

/-- Exact Lemma 4.2 reduced only to the displayed actual strict endpoint-law
equality. No density existence, normalization, or chamber transport remains
inside this input. -/
theorem lemma42_of_strict_endpoint_law (h : StrictEndpointLawIdentification) : Lemma42.{u} :=
  lemma42_of_canonicalInteriorDensities fun s n hn =>
    ⟨_, _, ScalarGauge.isScalarDiffusion_primal.{u} s n, canonical_hasHPInteriorDensity h s n hn⟩

end HuaPickrell.InteriorLawAssembly
