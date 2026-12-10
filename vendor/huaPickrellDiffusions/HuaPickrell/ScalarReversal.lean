module

public import HuaPickrell.ScalarSiegmund
public import HuaPickrell.ScalarMomentLaws
public import HuaPickrell.FiniteFeller
public import LaguerreEvolution.Internal.ScalarBrownianConstruction
public import MatrixBougerol.ExtendedBrownianReversal
import Mathlib.Tactic

/-! Actual reversed-driver realization for scalar Hua–Pickrell diffusion laws.
The Brownian reversal theorem is reused from the pinned MatrixBougerol source.
The primal and reversed drivers have their own natural filtrations on the same
canonical probability space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace HuaPickrell
namespace ScalarReversal

open LaguerreGeneral.Internal
open ScalarSiegmund
open MatrixBougerol.ExtendedBrownianReversal

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- One scalar Brownian motion, with its actual natural filtration, on the
original sample space. Increment independence is derived from Brownian laws. -/
noncomputable def naturalScalarBasis {B : Time → Ω → ℝ}
    (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t)) : BrownianBasis 1 Ω μ := by
  let hSm := fun t => (hm t).stronglyMeasurable
  have hind (s t : Time) (hst : s ≤ t) :
      IndepFun (fun ω => B t ω - B s ω) (fun ω (v : Iic s) => B v ω) μ := by
    have h := (hB.toIsPreBrownianReal.indepFun_shift s).comp
      (measurable_pi_apply (t - s)) measurable_id
    simpa only [Function.comp_def, id_eq, add_tsub_cancel_of_le hst] using h
  refine
    { filtration := Filtration.natural B hSm
      B := fun _ => B
      brownian := fun _ => hB
      adapted := fun _ => Filtration.stronglyAdapted_natural hSm
      independentPaths := iIndepFun.of_subsingleton
      incrementIndependent := ?_
      coordinateIncrementIndependent := ?_ }
  · intro s t hst
    rw [Filtration.natural_eq_comap]
    exact (hind s t hst).comp (φ := fun z : ℝ => fun _ : Fin 1 => z)
      (ψ := id) (by fun_prop) measurable_id
  · intro _ s t hst
    rw [Filtration.natural_eq_comap]
    exact hind s t hst

/-- Reversal has a Brownian basis in its own natural filtration, on exactly
this sample space; no independence from the primal past is asserted. -/
noncomputable def reversedBasis {B : Time → Ω → ℝ}
    (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t)) (T : Time) : BrownianBasis 1 Ω μ :=
  naturalScalarBasis (extendedReversal_isBrownianReal hB T)
    (fun t => measurable_extendedReversal_eval hm T t)

theorem reversedBasis_driver {B : Time → Ω → ℝ}
    (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t)) (T t : Time) (ω : Ω) :
    (reversedBasis hB hm T).B 0 t ω = extendedReversal B T t ω := rfl

private theorem erase_fin_one (i : Fin 1) : Finset.univ.erase i = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr
    fun _j hj => (Finset.ne_of_mem_erase hj) (Subsingleton.elim _ _)

private theorem affine_lamperti_remainder (c d y : ℝ) :
    lampertiRemainder (⟨-c / 2, d / 2⟩ : ℂ) 1 0 (fun _ => y) =
      (c - 1) * Real.tanh y + d / Real.cosh y := by
  simp only [lampertiRemainder, erase_fin_one, Finset.sum_empty, add_zero, Nat.cast_one]
  change (1 - 2 * (1 : ℝ) - 2 * (-c / 2)) * Real.tanh y +
    2 * (d / 2) / Real.cosh y = _
  ring

/-- The actual primal Lamperti equation has the scalar drift used in the
ordinary deterministic reversal theorem. -/
theorem primal_arsinh_equation (D : BrownianBasis 1 Ω μ) (s : ℂ) (n : ℕ) (x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (drift s n) D x X) :
    ∀ᵐ ω ∂μ, ∀ t, Real.arsinh (X t ω) = Real.arsinh x +
      Real.sqrt 2 * (D.B 0 t ω - D.B 0 0 ω) +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), hpLampertiDrift s n (Real.arsinh (X r.toNNReal ω)) := by
  have hA := ScalarMoments.affine_arsinh_ambient D (2 - 2 * (n : ℝ) - 2 * s.re)
    (2 * s.im) x X hX
  have hb (y : ℝ) : lampertiRemainder
      (⟨-(2 - 2 * (n : ℝ) - 2 * s.re) / 2, (2 * s.im) / 2⟩ : ℂ) 1 0 (fun _ => y) =
      hpLampertiDrift s n y := by
    rw [affine_lamperti_remainder, hpLampertiDrift]
    ring
  filter_upwards [hA.equation] with ω he
  intro t
  simpa only [hb] using he t 0

/-- The actual dual Lamperti equation has the negative primal additive drift. -/
theorem dual_arsinh_equation (D : BrownianBasis 1 Ω μ) (s : ℂ) (n : ℕ) (x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (dualDrift s n) D x X) :
    ∀ᵐ ω ∂μ, ∀ t, Real.arsinh (X t ω) = Real.arsinh x +
      Real.sqrt 2 * (D.B 0 t ω - D.B 0 0 ω) +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), (-hpLampertiDrift s n) (Real.arsinh (X r.toNNReal ω)) := by
  have hX' : IsScalarSolution (fun z => (2 * (n : ℝ) + 2 * s.re) * z - (2 * s.im)) D x X := hX
  have hX'' : IsScalarSolution (fun z => (2 * (n : ℝ) + 2 * s.re) * z + -(2 * s.im)) D x X := by
    simpa only [sub_eq_add_neg] using hX'
  have hA := ScalarMoments.affine_arsinh_ambient D (2 * (n : ℝ) + 2 * s.re)
    (-(2 * s.im)) x X hX''
  have hb (y : ℝ) : lampertiRemainder
      (⟨-(2 * (n : ℝ) + 2 * s.re) / 2, (-(2 * s.im)) / 2⟩ : ℂ) 1 0 (fun _ => y) =
      (-hpLampertiDrift s n) y := by
    rw [affine_lamperti_remainder]
    change _ = -(hpLampertiDrift s n y)
    rw [hpLampertiDrift]
    ring
  filter_upwards [hA.equation] with ω he
  intro t
  simpa only [hb] using he t 0

omit [MeasurableSpace Ω] in
theorem reverseDriver_eq_extendedReversal {B : Time → Ω → ℝ} (T : Time)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (T : ℝ)) (ω : Ω) :
    reverseDriver (fun r => Real.sqrt 2 * B r.toNNReal ω) (T : ℝ) t =
      Real.sqrt 2 * (extendedReversal B T t.toNNReal ω - extendedReversal B T 0 ω) := by
  have hs : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hsub : ((T : ℝ) - t).toNNReal = T - t.toNNReal := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht.2), NNReal.coe_sub hs,
      Real.coe_toNNReal _ ht.1]
  rw [reverseDriver, Real.toNNReal_coe, hsub, extendedReversal_of_le T hs,
    extendedReversal_of_le T (show (0 : Time) ≤ T from bot_le)]
  simp only [tsub_zero, sub_self]
  ring

private theorem real_additive_solution (b : ℝ → ℝ) (B Y : Time → ℝ) (y : ℝ)
    (hc : Continuous Y)
    (he : ∀ t, Y t = y + Real.sqrt 2 * (B t - B 0) +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal)) (T : Time) :
    IsAdditiveSolution b (fun r => Real.sqrt 2 * B r.toNNReal)
      (fun r => Y r.toNNReal) (T : ℝ) := by
  have h0 : Y 0 = y := by simpa using he 0
  refine ⟨hc.comp continuous_real_toNNReal, ?_⟩
  intro t ht
  have hh := he t.toNNReal
  rw [Real.coe_toNNReal _ ht.1] at hh
  simp only [Real.toNNReal_zero]
  change Y t.toNNReal = Y (0 : Time) +
    (Real.sqrt 2 * B t.toNNReal - Real.sqrt 2 * B (0 : Time)) +
      ∫ r in (0 : ℝ)..t, b (Y r.toNNReal)
  rw [h0, intervalIntegral.integral_of_le ht.1]
  linarith only [hh]

/-- Base bridge on a single Type-0 sample space. Only the two actual scalar
paths and their fixed-horizon marginal laws are needed here. -/
theorem reversedEndpointRealization_of_scalar_paths {Ξ : Type} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {B : Time → Ξ → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (s : ℂ) (n : ℕ) (T : Time) (x y : ℝ)
    (X Z : Time → Ξ → ℝ)
    (hX : IsScalarSolution (drift s n) (naturalScalarBasis hB hm) x X)
    (hZ : IsScalarSolution (dualDrift s n) (reversedBasis hB hm T) y Z)
    (ν ξ : Measure ℝ) (hXlaw : HasLaw (X T) ν P) (hZlaw : HasLaw (Z T) ξ P) :
    ReversedEndpointRealization (hpLampertiDrift s n) (T : ℝ) (Real.arsinh x) (Real.arsinh y)
      (ν.map Real.arsinh) (ξ.map Real.arsinh) := by
  let w : ℝ → Ξ → ℝ := fun r ω => Real.sqrt 2 * B r.toNNReal ω
  let U : ℝ → Ξ → ℝ := fun r ω => Real.arsinh (X r.toNNReal ω)
  let V : ℝ → Ξ → ℝ := fun r ω => Real.arsinh (Z r.toNNReal ω)
  have hUl : HasLaw (U (T : ℝ)) (ν.map Real.arsinh) P := by
    simpa only [U, Real.toNNReal_coe, Function.comp_def] using
      ((show HasLaw Real.arsinh (ν.map Real.arsinh) ν from
        ⟨Real.continuous_arsinh.measurable.aemeasurable, rfl⟩).comp hXlaw)
  have hVl : HasLaw (V (T : ℝ)) (ξ.map Real.arsinh) P := by
    simpa only [V, Real.toNNReal_coe, Function.comp_def] using
      ((show HasLaw Real.arsinh (ξ.map Real.arsinh) ξ from
        ⟨Real.continuous_arsinh.measurable.aemeasurable, rfl⟩).comp hZlaw)
  refine ⟨Ξ, inferInstance, P, inferInstance, w, U, V, hUl, hVl, ?_⟩
  filter_upwards [primal_arsinh_equation _ s n x X hX,
    dual_arsinh_equation _ s n y Z hZ, hX.continuous, hZ.continuous,
    hX.initial, hZ.initial] with ω heX heZ hcX hcZ hX0 hZ0
  have hU := real_additive_solution (hpLampertiDrift s n) (fun t => B t ω)
    (fun t => Real.arsinh (X t ω)) (Real.arsinh x) (Real.continuous_arsinh.comp hcX) heX T
  have hV := real_additive_solution (-hpLampertiDrift s n)
    (fun t => extendedReversal B T t ω) (fun t => Real.arsinh (Z t ω)) (Real.arsinh y)
    (Real.continuous_arsinh.comp hcZ) heZ T
  refine ⟨hU, ⟨hV.1, ?_⟩, ?_, ?_⟩
  · intro t ht
    have hh := hV.2 t ht
    simp only [Real.toNNReal_zero] at hh
    have htEq := reverseDriver_eq_extendedReversal (B := B) T ht ω
    have h0Eq := reverseDriver_eq_extendedReversal (B := B) T
      (show (0 : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) from ⟨le_rfl, T.coe_nonneg⟩) ω
    dsimp only [V]
    simp only [Real.toNNReal_zero]
    change Real.arsinh (Z t.toNNReal ω) = Real.arsinh (Z (0 : Time) ω) +
      (reverseDriver (fun r => w r ω) (T : ℝ) t - reverseDriver (fun r => w r ω) (T : ℝ) 0) + _
    dsimp only [w] at htEq h0Eq ⊢
    rw [htEq, h0Eq]
    simp only [Real.toNNReal_zero]
    simp only [sub_self, mul_zero, sub_zero]
    linear_combination hh
  · simpa only [U, Real.toNNReal_zero] using congrArg Real.arsinh hX0
  · simpa only [V, Real.toNNReal_zero] using congrArg Real.arsinh hZ0

/-- Actual canonical scalar paths supply the full reversed endpoint realization
input. The scalar-diffusion clauses are used at Type 0, exactly as stated. -/
theorem hpReversedRealizationInput_of_isScalarDiffusion
    (s : ℂ) (n : ℕ) (U Q : MarkovSemigroup ℝ) (p q : TransitionDensity)
    (hU : IsScalarDiffusion.{0} (drift s n) U p)
    (hQ : IsScalarDiffusion.{0} (dualDrift s n) Q q) :
    HPReversedRealizationInput s n p q := by
  intro T hT x y
  let Ξ : Type := Time → ℝ
  let P : Measure Ξ := ScalarBrownianConstruction.measure
  let B : Time → Ξ → ℝ := ScalarBrownianConstruction.process
  let : IsProbabilityMeasure P := ScalarBrownianConstruction.isProbabilityMeasure_measure
  have hB : IsBrownianReal B P := ScalarBrownianConstruction.isBrownianReal_process
  have hm : ∀ t, Measurable (B t) := ScalarBrownianConstruction.measurable_process
  let D := naturalScalarBasis hB hm
  let E := reversedBasis hB hm T
  obtain ⟨X, hX, _, hXlaw⟩ := hU.1 Ξ P D x
  obtain ⟨Z, hZ, _, hZlaw⟩ := hQ.1 Ξ P E y
  have hXl := ScalarMoments.hasLaw_of_scalar_transitionLaw D (drift s n) U x X hX hXlaw T
  have hZl := ScalarMoments.hasLaw_of_scalar_transitionLaw E (dualDrift s n) Q y Z hZ hZlaw T
  rw [(hU.2.2 T hT x).2] at hXl
  rw [(hQ.2.2 T hT y).2] at hZl
  exact reversedEndpointRealization_of_scalar_paths hB hm s n T x y X Z hX hZ _ _ hXl hZl

private theorem scalar_density_integrable {b : ℝ → ℝ} {S : MarkovSemigroup ℝ}
    {p : TransitionDensity} (hS : IsScalarDiffusion.{0} b S p)
    {t : Time} (ht : 0 < t) (x : ℝ) : Integrable (p t x) volume := by
  obtain ⟨h₀, hd⟩ := hS.2.2 t ht x
  have hmeas := ((hS.2.1 t ht).comp (continuous_const.prodMk continuous_id :
    Continuous (fun y : ℝ => (x, y)))).measurable
  let := S.isMarkov t
  let : IsProbabilityMeasure (volume.withDensity (fun y => ENNReal.ofReal (p t x y))) :=
    hd ▸ (inferInstance : IsProbabilityMeasure (S.kernel t x))
  exact (integrable_and_integral_one_of_probability_density volume (p t x) hmeas h₀).1

/-- Exact scalar Siegmund CDF duality follows from the named primal and dual
scalar diffusion laws, with no reversed-realization hypothesis remaining. -/
theorem scalarCDFDuality_of_isScalarDiffusion
    (s : ℂ) (n : ℕ) (U Q : MarkovSemigroup ℝ) (p q : TransitionDensity)
    (hU : IsScalarDiffusion.{0} (drift s n) U p)
    (hQ : IsScalarDiffusion.{0} (dualDrift s n) Q q) :
    ∀ t : Time, 0 < t → ∀ x y,
      (∫ z in Iic y, p t x z) = ∫ z in Ici x, q t y z :=
  scalarCDFDuality_of_reversed_realizations s n p q
    (hpReversedRealizationInput_of_isScalarDiffusion s n U Q p q hU hQ)
    (fun _ ht x => scalar_density_integrable hU ht x)
    (fun _ ht y => scalar_density_integrable hQ ht y)
    (fun _ ht x => (hU.2.2 _ ht x).1)
    (fun _ ht y => (hQ.2.2 _ ht y).1)

end ScalarReversal
end HuaPickrell
