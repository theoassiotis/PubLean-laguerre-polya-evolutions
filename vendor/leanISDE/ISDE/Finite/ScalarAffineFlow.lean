import ISDE.Finite.GeneratorVandermonde
import LaguerreEvolution.Internal.FaithfulFilteredBrownianBasis
import LaguerreEvolution.Internal.LaguerreAbsoluteDifferenceIto
import MatrixBougerol.ContinuousFiniteDriverItoProduct
import MatrixBougerol.ContinuousMatrixItoProduct
import MatrixBougerol.DeterministicExponentialIto
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! The scalar diffusion of arXiv:2408.00717v2, equations (76)–(77), via its
explicit affine flow. The path operations use nonnegative time. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

/-- The integrating factor for scalar drift coefficient `b` and unit
multiplicative diffusion. -/
noncomputable def scalarAffineExp (b : ℝ) (B : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp (B t + (b - 1 / 2) * (t : ℝ))

/-- The time primitive of the reciprocal integrating factor. -/
noncomputable def scalarAffinePrimitive (b : ℝ) (B : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), (scalarAffineExp b B s.toNNReal)⁻¹

/-- The affine solution formula with immigration coefficient `1/2`. -/
noncomputable def scalarAffineFlow (b : ℝ) (B : ℝ≥0 → ℝ) (x : ℝ) (t : ℝ≥0) : ℝ :=
  scalarAffineExp b B t * (x + (1 / 2) * scalarAffinePrimitive b B t)

theorem scalarAffineExp_pos (b : ℝ) (B : ℝ≥0 → ℝ) (t : ℝ≥0) :
    0 < scalarAffineExp b B t :=
  Real.exp_pos _

theorem continuous_scalarAffineExp (b : ℝ) {B : ℝ≥0 → ℝ} (hB : Continuous B) :
    Continuous (scalarAffineExp b B) :=
  Real.continuous_exp.comp (hB.add (continuous_const.mul continuous_subtype_val))

private theorem continuous_inv_scalarAffineExp (b : ℝ) {B : ℝ≥0 → ℝ} (hB : Continuous B) :
    Continuous (fun t => (scalarAffineExp b B t)⁻¹) :=
  (continuous_scalarAffineExp b hB).inv₀ fun t => (scalarAffineExp_pos b B t).ne'

theorem continuous_scalarAffinePrimitive (b : ℝ) {B : ℝ≥0 → ℝ} (hB : Continuous B) :
    Continuous (scalarAffinePrimitive b B) :=
  (intervalIntegral.continuous_primitive
    ((continuous_inv_scalarAffineExp b hB).comp continuous_real_toNNReal).intervalIntegrable
    0).comp continuous_subtype_val

theorem continuous_scalarAffineFlow (b x : ℝ) {B : ℝ≥0 → ℝ} (hB : Continuous B) :
    Continuous (scalarAffineFlow b B x) :=
  (continuous_scalarAffineExp b hB).mul (continuous_const.add
    (continuous_const.mul (continuous_scalarAffinePrimitive b hB)))

theorem scalarAffineFlow_zero (b x : ℝ) {B : ℝ≥0 → ℝ} (hzero : B 0 = 0) :
    scalarAffineFlow b B x 0 = x := by
  simp [scalarAffineFlow, scalarAffineExp, scalarAffinePrimitive, hzero]

theorem scalarAffineFlow_pos (b : ℝ) {B : ℝ≥0 → ℝ} (hB : Continuous B)
    {x : ℝ} (hx : 0 ≤ x) {t : ℝ≥0} (ht : 0 < t) :
    0 < scalarAffineFlow b B x t := by
  have hInv (r : ℝ) : 0 < (scalarAffineExp b B r.toNNReal)⁻¹ :=
    inv_pos.mpr (scalarAffineExp_pos b B r.toNNReal)
  have hPrimitive : 0 < scalarAffinePrimitive b B t :=
    intervalIntegral.integral_pos (show (0 : ℝ) < (t : ℝ) from ht)
      ((continuous_inv_scalarAffineExp b hB).comp continuous_real_toNNReal).continuousOn
      (fun r _ => (hInv r).le) ⟨0, ⟨le_rfl, t.coe_nonneg⟩, hInv 0⟩
  exact mul_pos (scalarAffineExp_pos b B t)
    (add_pos_of_nonneg_of_pos hx (mul_pos (by norm_num) hPrimitive))

/-- The slope in the initial point is precisely the integrating factor. -/
theorem scalarAffineFlow_sub (b : ℝ) (B : ℝ≥0 → ℝ) (x y : ℝ) (t : ℝ≥0) :
    scalarAffineFlow b B x t - scalarAffineFlow b B y t = scalarAffineExp b B t * (x - y) := by
  unfold scalarAffineFlow
  ring

theorem hasDerivAt_scalarAffineFlow (b : ℝ) (B : ℝ≥0 → ℝ) (t : ℝ≥0) (x : ℝ) :
    HasDerivAt (fun y => scalarAffineFlow b B y t) (scalarAffineExp b B t) x := by
  simpa only [scalarAffineFlow, id_eq, mul_one] using
    (((hasDerivAt_id x).add_const ((1 / 2) * scalarAffinePrimitive b B t)).const_mul
      (scalarAffineExp b B t))

private theorem scalarAffineExp_add (b : ℝ) (B : ℝ≥0 → ℝ) (s t : ℝ≥0) :
    scalarAffineExp b B (s + t) =
      scalarAffineExp b B s * scalarAffineExp b (fun r => B (s + r) - B s) t := by
  rw [scalarAffineExp, scalarAffineExp, scalarAffineExp, ← Real.exp_add]
  congr 1
  rw [NNReal.coe_add]
  ring

/-- The affine solution restarted at time `s) uses the shifted increments of
the same driver. -/
theorem scalarAffineFlow_add (b x : ℝ) {B : ℝ≥0 → ℝ} (hB : Continuous B)
    (s t : ℝ≥0) :
    scalarAffineFlow b B x (s + t) =
      scalarAffineFlow b (fun r => B (s + r) - B s) (scalarAffineFlow b B x s) t := by
  let Bs : ℝ≥0 → ℝ := fun r => B (s + r) - B s
  let g : ℝ → ℝ := fun r => (scalarAffineExp b B r.toNNReal)⁻¹
  have hg : Continuous g := (continuous_inv_scalarAffineExp b hB).comp continuous_real_toNNReal
  have hShift :
      (∫ r in (s : ℝ)..((s + t : ℝ≥0) : ℝ), g r) =
        (scalarAffineExp b B s)⁻¹ * scalarAffinePrimitive b Bs t := by
    rw [scalarAffinePrimitive, ← intervalIntegral.integral_const_mul]
    have hTranslate :
        (∫ r in (0 : ℝ)..(t : ℝ), g ((s : ℝ) + r)) =
          ∫ r in (s : ℝ)..((s + t : ℝ≥0) : ℝ), g r := by
      simpa only [add_zero, NNReal.coe_add] using
        (intervalIntegral.integral_comp_add_left (a := 0) (b := (t : ℝ)) g (s : ℝ))
    rw [← hTranslate]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    have hadd : ((s : ℝ) + r).toNNReal = s + r.toNNReal := by
      apply NNReal.eq
      simp [max_eq_left hr.1, max_eq_left (add_nonneg s.coe_nonneg hr.1)]
    simp only [g, hadd, scalarAffineExp_add, Bs, mul_inv_rev]
    ring
  have hPrimitive : scalarAffinePrimitive b B (s + t) =
      scalarAffinePrimitive b B s + (scalarAffineExp b B s)⁻¹ * scalarAffinePrimitive b Bs t := by
    change (∫ r in (0 : ℝ)..((s + t : ℝ≥0) : ℝ), g r) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 s) (hg.intervalIntegrable s ((s + t : ℝ≥0) : ℝ)), hShift]
    rfl
  change scalarAffineFlow b B x (s + t) = scalarAffineFlow b Bs (scalarAffineFlow b B x s) t
  rw [scalarAffineFlow, hPrimitive, scalarAffineExp_add]
  change scalarAffineExp b B s * scalarAffineExp b Bs t *
    (x + (1 / 2) * (scalarAffinePrimitive b B s +
      (scalarAffineExp b B s)⁻¹ * scalarAffinePrimitive b Bs t)) = _
  unfold scalarAffineFlow
  field_simp [(scalarAffineExp_pos b B s).ne']
  ring

section Process

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

private noncomputable def adaptedTimePrimitive (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r : ℝ, limsup (fun n => predictableStepFunction H t n (r, ω)) atTop

private theorem stronglyAdapted_adaptedTimePrimitive {H : ℝ≥0 → Ω → ℝ}
    (hH : StronglyAdapted ℱ H) : StronglyAdapted ℱ (adaptedTimePrimitive H) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  have hstep (n : ℕ) : Measurable (predictableStepFunction H t n) := by
    unfold predictableStepFunction
    apply Finset.measurable_fun_sum
    intro k hk
    have htime := uniformItoTime_le t n k (Finset.mem_range.mp hk).le
    have hm : Measurable (H (uniformItoTime t n k)) := ((hH _).mono (ℱ.mono htime)).measurable
    have hmeas : MeasurableSet
        (Prod.fst ⁻¹' Ioc (uniformItoTime t n k : ℝ) (uniformItoTime t n (k + 1) : ℝ) :
          Set (ℝ × Ω)) := measurable_fst measurableSet_Ioc
    exact (hm.comp measurable_snd).indicator hmeas
  exact (Measurable.limsup hstep).stronglyMeasurable.integral_prod_left' (μ := volume)

private theorem adaptedTimePrimitive_eq_integral (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (hH : Continuous (fun r => H r ω)) :
    adaptedTimePrimitive H t ω = ∫ r in (0 : ℝ)..(t : ℝ), H r.toNNReal ω := by
  rw [adaptedTimePrimitive, intervalIntegral.integral_of_le t.coe_nonneg,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with r
  exact (predictableStepFunction_tendsto H t (r, ω) hH).limsup_eq

private noncomputable def affineFactor (b : ℝ) (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => scalarAffineExp b (fun r => B r ω) t

private theorem stronglyAdapted_affineFactor (b : ℝ) (hB : StronglyAdapted ℱ B) :
    StronglyAdapted ℱ (affineFactor b B) := by
  intro t
  exact Real.continuous_exp.comp_stronglyMeasurable ((hB t).add stronglyMeasurable_const)

private theorem ae_continuous_affineFactor (b : ℝ)
    (hB : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => affineFactor b B t ω) :=
  hB.mono fun _ hc => continuous_scalarAffineExp b hc

private noncomputable def affineOffset (b x : ℝ) (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => x + (1 / 2) * adaptedTimePrimitive (fun r ω' => (affineFactor b B r ω')⁻¹) t ω

private theorem stronglyAdapted_affineOffset (b x : ℝ) (hB : StronglyAdapted ℱ B) :
    StronglyAdapted ℱ (affineOffset b x B) := by
  have hm : StronglyAdapted ℱ (fun r ω => (affineFactor b B r ω)⁻¹) := by
    intro r
    exact ((stronglyAdapted_affineFactor b hB r).measurable.inv).stronglyMeasurable
  intro t
  exact stronglyMeasurable_const.add
    (stronglyMeasurable_const.mul (stronglyAdapted_adaptedTimePrimitive hm t))

private theorem affineOffset_eq (b x : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (hB : Continuous (fun r => B r ω)) :
    affineOffset b x B t ω = x + (1 / 2) * scalarAffinePrimitive b (fun r => B r ω) t := by
  unfold affineOffset scalarAffinePrimitive
  rw [adaptedTimePrimitive_eq_integral _ _ _ (continuous_inv_scalarAffineExp b hB)]
  rfl

/-- An adapted version of the path formula, built from left-endpoint step
approximations. It agrees with the integral formula at every continuous driver
path and every time. -/
noncomputable def scalarAffineProcess (b x : ℝ) (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => affineFactor b B t ω * affineOffset b x B t ω

theorem scalarAffineProcess_eq_flow (b x : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (hB : Continuous (fun r => B r ω)) :
    scalarAffineProcess b x B t ω = scalarAffineFlow b (fun r => B r ω) x t := by
  rw [scalarAffineProcess, affineOffset_eq _ _ _ _ _ hB]
  rfl

theorem stronglyAdapted_scalarAffineProcess (b x : ℝ) (hB : StronglyAdapted ℱ B) :
    StronglyAdapted ℱ (scalarAffineProcess b x B) :=
  fun t => (stronglyAdapted_affineFactor b hB t).mul (stronglyAdapted_affineOffset b x hB t)

theorem ae_continuous_scalarAffineProcess (b x : ℝ)
    (hB : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => scalarAffineProcess b x B t ω) := by
  filter_upwards [hB] with ω hω
  convert continuous_scalarAffineFlow b x hω using 1
  exact funext fun t => scalarAffineProcess_eq_flow b x B t ω hω

theorem ae_scalarAffineProcess_initial (b x : ℝ)
    (hB : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) (hzero : B 0 =ᵐ[P] fun _ => 0) :
    scalarAffineProcess b x B 0 =ᵐ[P] fun _ => x := by
  filter_upwards [hB, hzero] with ω hc h0
  rw [scalarAffineProcess_eq_flow _ _ _ _ _ hc, scalarAffineFlow_zero b x h0]

theorem ae_scalarAffineProcess_pos (b : ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hB : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∀ᵐ ω ∂P, ∀ t > 0, 0 < scalarAffineProcess b x B t ω := by
  filter_upwards [hB] with ω hc t ht
  rw [scalarAffineProcess_eq_flow _ _ _ _ _ hc]
  exact scalarAffineFlow_pos b hc hx ht

end Process

section Brownian

open MatrixBougerol.DeterministicExponentialIto MatrixBougerol.LocalFiniteDriverItoSums

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The constant-one integral is the increment of the selected driver. -/
theorem continuousLocalIto_one_eq_B_sub {d : ℕ} (D : SourceBrownianBasis d Ω P)
    (i : Fin d) (T : ℝ≥0) :
    continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
      (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
      (Eventually.of_forall fun _ => continuous_const) T
      =ᵐ[P] fun ω => D.B i T ω - D.B i 0 ω := by
  classical
  let q : PredictableInterval D.filtration P :=
    ⟨0, T, bot_le, fun _ => 1, stronglyMeasurable_const, memLp_const 1⟩
  let H := intervalInputInClosure D.filtration P (Finsupp.single q 1)
  have hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun _ _ => 1) T := by
    dsimp only [H]
    rw [intervalInputInClosure_val]
    apply (intervalInputCombination_coeFn D.filtration P _).trans
    filter_upwards with z
    simp only [intervalInputFunctionCombination, Finsupp.linearCombination_single, one_smul]
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) (T : ℝ)
    · have hw : z ∈ itoTimeWindow T := hz
      simp [predictableIntervalFunction, horizonIntegrand, q, hz, hw]
    · have hw : z ∉ itoTimeWindow T := hz
      simp [predictableIntervalFunction, horizonIntegrand, q, hz, hw]
  have hLocal := continuousLocalIto_eq_own_terminal (D.brownian i) D.filtration
    (D.adapted i) (D.independent i) (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
    (Eventually.of_forall fun _ => continuous_const) T H hH
  rw [show itoTerminalIsometry (D.brownian i).toIsPreBrownianReal D.filtration
      (D.adapted i) (D.independent i) H =
      predictableIntervalIntegralLp (D.brownian i).toIsPreBrownianReal D.filtration
        (D.independent i) q from
    itoTerminalIsometry_on_elementary (D.brownian i).toIsPreBrownianReal D.filtration
      (D.adapted i) (D.independent i) q] at hLocal
  have hStep := (predictable_brownian_step_memLp_two (D.brownian i).toIsPreBrownianReal
    D.filtration q.start q.stop q.coefficient q.measurable q.squareIntegrable
    (D.independent i q.start q.stop q.ordered)).coeFn_toLp
  exact hLocal.trans (by simpa [predictableIntervalIntegralLp, q] using hStep)

private theorem affineFactor_equation (D : SourceBrownianBasis 1 Ω P) (b : ℝ) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      affineFactor b (D.B 0) T ω - affineFactor b (D.B 0) 0 ω -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b * affineFactor b (D.B 0) r.toNNReal ω) =
      continuousLocalIto (D.brownian 0) D.filtration (D.adapted 0) (D.independent 0)
        (affineFactor b (D.B 0)) (stronglyAdapted_affineFactor b (D.adapted 0))
        (ae_continuous_affineFactor b (D.brownian 0).cont) T ω := by
  let c := b - 1 / 2
  let U : ℝ≥0 → Ω → ℝ := fun t ω => D.B 0 t ω + c * (t : ℝ)
  let E := affineFactor b (D.B 0)
  have hUa : StronglyAdapted D.filtration U := fun t =>
    (D.adapted 0 t).add stronglyMeasurable_const
  have hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) :=
    (D.brownian 0).cont.mono fun _ hc =>
      hc.add (continuous_const.mul continuous_subtype_val)
  have hInt : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun _ : ℝ => c) volume s t :=
    Eventually.of_forall fun _ s t => continuous_const.intervalIntegrable s t
  have hUI (T : ℝ≥0) :
      (fun ω => U T ω - U 0 ω - ∫ _ in Ioc (0 : ℝ) (T : ℝ), c) =ᵐ[P]
      continuousLocalIto (D.brownian 0) D.filtration (D.adapted 0) (D.independent 0)
        (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
        (Eventually.of_forall fun _ => continuous_const) T := by
    filter_upwards [continuousLocalIto_one_eq_B_sub D 0 T] with ω hω
    change _ = _ at hω
    rw [hω]
    simp [U, mul_comm]
    ring
  obtain ⟨J, _, _, ⟨K, hK, hJ⟩, hFormula⟩ :=
    scalar_ito_C2_continuous (D.brownian 0) D.filtration (D.adapted 0) (D.independent 0)
      U (fun _ _ => c) (fun _ _ => 1) hUa hUc hInt (fun _ => stronglyMeasurable_const)
      (Eventually.of_forall fun _ => continuous_const) hUI Real.exp Real.contDiff_exp
  have hExpDeriv : deriv Real.exp = Real.exp := funext fun x => (Real.hasDerivAt_exp x).deriv
  have hExpDeriv₂ : iteratedDeriv 2 Real.exp = Real.exp := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hExpDeriv, hExpDeriv]
  simp only [hExpDeriv, hExpDeriv₂, mul_one, one_pow] at hK hJ hFormula
  have hEa := stronglyAdapted_affineFactor b (D.adapted 0)
  have hEc := ae_continuous_affineFactor b (D.brownian 0).cont
  let I := continuousLocalIto (D.brownian 0) D.filtration (D.adapted 0) (D.independent 0) E hEa hEc
  obtain ⟨_, _, L, hL, hI⟩ :=
    continuousLocalIto_spec (D.brownian 0) D.filtration (D.adapted 0) (D.independent 0) E hEa hEc
  have hJI := continuous_local_ito_unique (D.brownian 0).toIsPreBrownianReal D.filtration
    (D.adapted 0) (D.independent 0) E hEc J I K L
    (fun n => (hK n).2.2.1) (fun n => (hL n).2.2.1)
    (fun n => (hK n).2.2.2.2) (fun n => (hL n).2.2.2.2) hJ hI
  filter_upwards [hFormula, hJI] with ω hF hEq T
  have heq := hF T
  change E T ω - E 0 ω = J T ω + (∫ r in Ioc (0 : ℝ) (T : ℝ), E r.toNNReal ω * c) +
    (1 / 2) * ∫ r in Ioc (0 : ℝ) (T : ℝ), E r.toNNReal ω at heq
  have hDrift :
      (∫ r in Ioc (0 : ℝ) (T : ℝ), E r.toNNReal ω * c) =
        c * ∫ r in Ioc (0 : ℝ) (T : ℝ), E r.toNNReal ω := by
    simp only [mul_comm _ c, integral_const_mul]
  rw [hDrift, hEq T] at heq
  change E T ω - E 0 ω - (∫ r in Ioc (0 : ℝ) (T : ℝ), b * E r.toNNReal ω) = I T ω
  rw [integral_const_mul]
  dsimp only [c] at heq
  linarith only [heq]

/-- The explicit affine process solves the scalar Itô equation with immigration
`1/2` and linear drift coefficient `b`, on its original Brownian basis. -/
theorem scalarAffineProcess_sde (D : SourceBrownianBasis 1 Ω P) (b x : ℝ) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      scalarAffineProcess b x (D.B 0) T ω = x +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b * scalarAffineProcess b x (D.B 0) r.toNNReal ω + 1 / 2) +
        continuousLocalIto (D.brownian 0) D.filtration (D.adapted 0) (D.independent 0)
          (scalarAffineProcess b x (D.B 0))
          (stronglyAdapted_scalarAffineProcess b x (D.adapted 0))
          (ae_continuous_scalarAffineProcess b x (D.brownian 0).cont) T ω := by
  let E := affineFactor b (D.B 0)
  let A := affineOffset b x (D.B 0)
  let O : ℝ≥0 → Ω → ℝ := fun _ _ => 0
  let dE : ℝ≥0 → Ω → ℝ := fun t ω => b * E t ω
  let dA : ℝ≥0 → Ω → ℝ := fun t ω => (1 / 2) * (E t ω)⁻¹
  have hEa := stronglyAdapted_affineFactor b (D.adapted 0)
  have hEc := ae_continuous_affineFactor b (D.brownian 0).cont
  have hAa := stronglyAdapted_affineOffset b x (D.adapted 0)
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) := by
    filter_upwards [(D.brownian 0).cont] with ω hc
    convert continuous_const.add
      (continuous_const.mul (continuous_scalarAffinePrimitive b hc)) using 1
    exact funext fun t => affineOffset_eq b x (D.B 0) t ω hc
  have hOa : StronglyAdapted D.filtration O := fun _ => stronglyMeasurable_const
  have hOc : ∀ᵐ ω ∂P, Continuous (fun t => O t ω) :=
    Eventually.of_forall fun _ => continuous_const
  have hEd : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => dE r.toNNReal ω) volume s t :=
    hEc.mono fun _ h s t => ((continuous_const.mul h).comp continuous_real_toNNReal).intervalIntegrable s t
  have hAd : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => dA r.toNNReal ω) volume s t :=
    (D.brownian 0).cont.mono fun _ h s t =>
      ((continuous_const.mul (continuous_inv_scalarAffineExp b h)).comp
        continuous_real_toNNReal).intervalIntegrable s t
  have hOz := continuousLocalIto_of_zero (D.brownian 0) D.filtration (D.adapted 0)
    (D.independent 0) O hOa hOc (fun _ _ => rfl)
  have hEI (S : ℝ≥0) :
      (fun ω => E S ω - E 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), dE r.toNNReal ω) =ᵐ[P]
      fun ω => ∑ j : Fin 1, continuousLocalIto (D.brownian j) D.filtration
        (D.adapted j) (D.independent j) E hEa hEc S ω :=
    (affineFactor_equation D b).mono fun _ h => by simpa only [Fin.sum_univ_one] using h S
  have hAI (S : ℝ≥0) :
      (fun ω => A S ω - A 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), dA r.toNNReal ω) =ᵐ[P]
      fun ω => ∑ j : Fin 1, continuousLocalIto (D.brownian j) D.filtration
        (D.adapted j) (D.independent j) O hOa hOc S ω := by
    filter_upwards [(D.brownian 0).cont, hOz] with ω hc hz
    change affineOffset b x (D.B 0) S ω - affineOffset b x (D.B 0) 0 ω - _ = _
    rw [Fin.sum_univ_one, hz S, affineOffset_eq _ _ _ _ _ hc, affineOffset_eq _ _ _ _ _ hc]
    simp only [scalarAffinePrimitive, NNReal.coe_zero, intervalIntegral.integral_same,
      mul_zero, add_zero, intervalIntegral.integral_of_le S.coe_nonneg, dA, integral_const_mul]
    change x + (1 / 2) * (∫ r in Ioc (0 : ℝ) (S : ℝ), (E r.toNNReal ω)⁻¹) - x -
      (1 / 2) * (∫ r in Ioc (0 : ℝ) (S : ℝ), (E r.toNNReal ω)⁻¹) = 0
    ring
  have hProduct := MatrixBougerol.ContinuousFiniteDriverItoProduct.continuous_finite_driver_product_ito
    D.B D.brownian D.filtration D.adapted D.independent D.cross D.joint
    E A dE dA hEa hAa hEc hAc hEd hAd (fun _ : Fin 1 => E) (fun _ : Fin 1 => O)
    (fun _ => hEa) (fun _ => hOa) (fun _ => hEc) (fun _ => hOc) hEI hAI
  have hEOz := continuousLocalIto_of_zero (D.brownian 0) D.filtration (D.adapted 0)
    (D.independent 0) (fun t ω => E t ω * O t ω) (fun t => (hEa t).mul (hOa t))
      ((hEc.and hOc).mono fun _ h => h.1.mul h.2) (fun _ _ => mul_zero _)
  have hWeighted :
      weightedLocalIto (D.brownian 0) D.filtration (D.adapted 0) (D.independent 0)
        A E hAa hEa hAc hEc =
      continuousLocalIto (D.brownian 0) D.filtration (D.adapted 0) (D.independent 0)
        (scalarAffineProcess b x (D.B 0))
        (stronglyAdapted_scalarAffineProcess b x (D.adapted 0))
        (ae_continuous_scalarAffineProcess b x (D.brownian 0).cont) := by
    unfold weightedLocalIto
    apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
    ext t ω
    exact mul_comm _ _
  have hInit := ae_scalarAffineProcess_initial b x (D.brownian 0).cont
    (D.brownian 0).eval_zero_ae_eq_zero
  filter_upwards [hProduct, hEOz, hInit] with ω he hz h0 T
  have hDrift :
      (∫ r in Ioc (0 : ℝ) (T : ℝ), E r.toNNReal ω * dA r.toNNReal ω +
        A r.toNNReal ω * dE r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), b * scalarAffineProcess b x (D.B 0) r.toNNReal ω + 1 / 2 := by
    apply integral_congr_ae
    filter_upwards with r
    have hNe : E r.toNNReal ω ≠ 0 := (scalarAffineExp_pos b _ r.toNNReal).ne'
    change E r.toNNReal ω * ((1 / 2) * (E r.toNNReal ω)⁻¹) +
      A r.toNNReal ω * (b * E r.toNNReal ω) = b * (E r.toNNReal ω * A r.toNNReal ω) + 1 / 2
    field_simp [hNe]
    ring
  have h := he T
  simp only [Fin.sum_univ_one, O, mul_zero, add_zero] at h
  change scalarAffineProcess b x (D.B 0) T ω - scalarAffineProcess b x (D.B 0) 0 ω = _ at h
  rw [h0, hWeighted] at h
  have hZero : weightedLocalIto (D.brownian 0) D.filtration (D.adapted 0) (D.independent 0)
      E O hEa hOa hEc hOc T ω = 0 := hz T
  rw [hZero, add_zero, hDrift] at h
  linarith only [h]

end Brownian

section Kernel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- At a fixed time, the flow is jointly measurable in the starting point and
the original sample. -/
theorem measurable_scalarAffineProcess_startSample (b : ℝ) (t : ℝ≥0)
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ℝ≥0 → Ω → ℝ}
    (hB : StronglyAdapted ℱ B) :
    Measurable (fun z : ℝ × Ω => scalarAffineProcess b z.1 B t z.2) := by
  have hE := ((stronglyAdapted_affineFactor b hB t).mono (ℱ.le t)).measurable
  have hA := ((stronglyAdapted_affineOffset b 0 hB t).mono (ℱ.le t)).measurable
  have hm : Measurable (fun z : ℝ × Ω =>
      affineFactor b B t z.2 * (z.1 + affineOffset b 0 B t z.2)) :=
    (hE.comp measurable_snd).mul (measurable_fst.add (hA.comp measurable_snd))
  simpa only [scalarAffineProcess, affineOffset, zero_add] using hm

omit [IsProbabilityMeasure P] in
private theorem measurable_scalarAffineProcess_time (D : SourceBrownianBasis 1 Ω P)
    (b x : ℝ) (t : ℝ≥0) : Measurable (scalarAffineProcess b x (D.B 0) t) :=
  ((stronglyAdapted_scalarAffineProcess b x (D.adapted 0) t).mono (D.filtration.le t)).measurable

/-- The fixed-time Markov kernel on the whole real line, with immigration
`1/2` and drift slope `b`. -/
noncomputable def scalarAffineTransitionKernel (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (t : ℝ≥0) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ P).map
    (fun z : ℝ × Ω => scalarAffineProcess b z.1 (D.B 0) t z.2)

instance scalarAffineTransitionKernel_isMarkovKernel (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (t : ℝ≥0) : IsMarkovKernel (scalarAffineTransitionKernel D b t) :=
  Kernel.IsMarkovKernel.map _ (measurable_scalarAffineProcess_startSample b t (D.adapted 0))

theorem scalarAffineTransitionKernel_apply (D : SourceBrownianBasis 1 Ω P)
    (b x : ℝ) (t : ℝ≥0) :
    scalarAffineTransitionKernel D b t x = P.map (scalarAffineProcess b x (D.B 0) t) := by
  have hm := measurable_scalarAffineProcess_startSample b t (D.adapted 0)
  ext s hs
  rw [scalarAffineTransitionKernel, Kernel.map_apply' _ hm _ hs,
    Kernel.id_prod_apply' _ _ (hm hs), Kernel.const_apply,
    Measure.map_apply (measurable_scalarAffineProcess_time D b x t) hs]
  rfl

@[simp] theorem scalarAffineTransitionKernel_zero (D : SourceBrownianBasis 1 Ω P) (b : ℝ) :
    scalarAffineTransitionKernel D b 0 = Kernel.id := by
  ext x s hs
  rw [scalarAffineTransitionKernel_apply, Measure.map_congr
    (ae_scalarAffineProcess_initial b x (D.brownian 0).cont (D.brownian 0).eval_zero_ae_eq_zero)]
  simp [Kernel.id_apply]

/-- Brownian finite-dimensional laws determine the law on the raw coordinate
product with its cylinder σ-algebra. -/
theorem map_brownianRawPath_eq {B C : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
    (hBm : AEMeasurable (fun ω t => B t ω) P) (hCm : AEMeasurable (fun ω t => C t ω) P) :
    P.map (fun ω t => B t ω) = P.map (fun ω t => C t ω) := by
  refine (map_eq_iff_forall_finset_map_restrict_eq hBm hCm).2 ?_
  intro I
  exact (hB.hasLaw I).map_eq.trans (hC.hasLaw I).map_eq.symm

/-- The fixed-time evaluation of the affine flow as a measurable function of
its starting point and raw driver coordinates. -/
noncomputable def scalarAffinePathMap (b : ℝ) (t : ℝ≥0)
    (z : ℝ × (ℝ≥0 → ℝ)) : ℝ :=
  scalarAffineProcess b z.1 (fun r path => path r) t z.2

theorem measurable_scalarAffinePathMap (b : ℝ) (t : ℝ≥0) :
    Measurable (scalarAffinePathMap b t) := by
  have h : ∀ r : ℝ≥0, StronglyMeasurable (fun path : ℝ≥0 → ℝ => path r) :=
    fun r => (measurable_pi_apply r).stronglyMeasurable
  exact measurable_scalarAffineProcess_startSample b t (Filtration.stronglyAdapted_natural h)

theorem scalarAffinePathMap_eq_flow (b x : ℝ) (t : ℝ≥0) {B : ℝ≥0 → ℝ} (hB : Continuous B) :
    scalarAffinePathMap b t (x, B) = scalarAffineFlow b B x t :=
  scalarAffineProcess_eq_flow b x (fun r (path : ℝ≥0 → ℝ) => path r) t B hB

omit [IsProbabilityMeasure P] in
private theorem scalarAffineProcess_indep_future (D : SourceBrownianBasis 1 Ω P)
    (b x : ℝ) (s : ℝ≥0) :
    IndepFun (scalarAffineProcess b x (D.B 0) s)
      (fun ω r => D.B 0 (s + r) ω - D.B 0 s ω) P := by
  let V := fun (ω : Ω) (r : ℝ≥0) => D.B 0 (s + r) ω - D.B 0 s ω
  let U := scalarAffineProcess b x (D.B 0) s
  have hB : ∀ r : ℝ≥0, StronglyMeasurable (D.B 0 r) :=
    fun r => (D.adapted 0 r).mono (D.filtration.le r)
  have hIndep := (D.brownian 0).toIsPreBrownianReal.indepFun_shift s
  change Indep (MeasurableSpace.comap V inferInstance)
    (MeasurableSpace.comap (fun ω (r : Iic s) => D.B 0 r ω) inferInstance) P at hIndep
  rw [← Filtration.natural_eq_comap (D.B 0) hB s] at hIndep
  have hU := stronglyAdapted_scalarAffineProcess b x (Filtration.stronglyAdapted_natural hB) s
  change Indep (MeasurableSpace.comap U inferInstance) (MeasurableSpace.comap V inferInstance) P
  exact indep_of_indep_of_le_left hIndep.symm (measurable_iff_comap_le.mp hU.measurable)

/-- The fixed-time affine kernels form a time-homogeneous semigroup. The
future driver is the increment path of the same Brownian motion. -/
theorem scalarAffineTransitionKernel_add (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (s t : ℝ≥0) :
    scalarAffineTransitionKernel D b (s + t) =
      scalarAffineTransitionKernel D b t ∘ₖ scalarAffineTransitionKernel D b s := by
  ext x S hS
  let U := scalarAffineProcess b x (D.B 0) s
  let V := fun (ω : Ω) (r : ℝ≥0) => D.B 0 (s + r) ω - D.B 0 s ω
  let R := fun (ω : Ω) (r : ℝ≥0) => D.B 0 r ω
  let W := scalarAffinePathMap b t
  have hB (r : ℝ≥0) : Measurable (D.B 0 r) :=
    ((D.adapted 0 r).mono (D.filtration.le r)).measurable
  have hU : Measurable U := measurable_scalarAffineProcess_time D b x s
  have hV : Measurable V := measurable_pi_iff.mpr fun r => (hB (s + r)).sub (hB s)
  have hR : Measurable R := measurable_pi_iff.mpr hB
  have hW : Measurable W := measurable_scalarAffinePathMap b t
  have hJoint : P.map (fun ω => (U ω, V ω)) = (P.map U).prod (P.map V) :=
    (scalarAffineProcess_indep_future D b x s).map_prod_eq_prod_map_map
      hU.aemeasurable hV.aemeasurable
  have hShift : P.map V = P.map R :=
    map_brownianRawPath_eq ((D.brownian 0).toIsPreBrownianReal.shift s)
      (D.brownian 0).toIsPreBrownianReal hV.aemeasurable hR.aemeasurable
  have hCocycle :
      scalarAffineProcess b x (D.B 0) (s + t) =ᵐ[P] W ∘ (fun ω => (U ω, V ω)) := by
    filter_upwards [(D.brownian 0).cont] with ω hc
    have hVc : Continuous (V ω) := (hc.comp (continuous_const.add continuous_id)).sub continuous_const
    change scalarAffineProcess b x (D.B 0) (s + t) ω =
      scalarAffinePathMap b t (scalarAffineProcess b x (D.B 0) s ω, V ω)
    rw [scalarAffineProcess_eq_flow _ _ _ _ _ hc, scalarAffinePathMap_eq_flow _ _ _ hVc,
      scalarAffineProcess_eq_flow _ _ _ _ _ hc]
    exact scalarAffineFlow_add b x hc s t
  rw [scalarAffineTransitionKernel_apply, Measure.map_congr hCocycle,
    ← Measure.map_map hW (hU.prodMk hV), hJoint, hShift, Measure.map_apply hW hS,
    Measure.prod_apply (hW hS), Kernel.comp_apply' _ _ _ hS,
    scalarAffineTransitionKernel_apply D b x s]
  apply lintegral_congr
  intro y
  have hpair : Measurable (Prod.mk y : (ℝ≥0 → ℝ) → ℝ × (ℝ≥0 → ℝ)) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_apply hR (hpair (hW hS)), scalarAffineTransitionKernel_apply,
    Measure.map_apply (measurable_scalarAffineProcess_time D b y t) hS]
  rfl

/-- The corresponding expectation identity for every integrable real test. -/
theorem integral_scalarAffineTransitionKernel_add (D : SourceBrownianBasis 1 Ω P)
    (b x : ℝ) (s t : ℝ≥0) {f : ℝ → ℝ}
    (hf : Integrable f (scalarAffineTransitionKernel D b (s + t) x)) :
    ∫ z, f z ∂scalarAffineTransitionKernel D b (s + t) x =
      ∫ y, (∫ z, f z ∂scalarAffineTransitionKernel D b t y) ∂scalarAffineTransitionKernel D b s x := by
  rw [scalarAffineTransitionKernel_add] at hf ⊢
  exact Kernel.integral_comp hf

theorem ae_pos_scalarAffineTransitionKernel (D : SourceBrownianBasis 1 Ω P) (b : ℝ)
    {x : ℝ} (hx : 0 ≤ x) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ y ∂scalarAffineTransitionKernel D b t x, 0 < y := by
  rw [scalarAffineTransitionKernel_apply,
    ae_map_iff (measurable_scalarAffineProcess_time D b x t).aemeasurable measurableSet_Ioi]
  exact (ae_scalarAffineProcess_pos b hx (D.brownian 0).cont).mono fun _ h => h t ht

theorem ae_nonneg_scalarAffineTransitionKernel (D : SourceBrownianBasis 1 Ω P) (b : ℝ)
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    ∀ᵐ y ∂scalarAffineTransitionKernel D b t x, 0 ≤ y := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp [Kernel.id_apply, hx]
  · exact (ae_pos_scalarAffineTransitionKernel D b hx ht).mono fun _ h => h.le

private theorem range_scalarNNReal : range ((↑) : ℝ≥0 → ℝ) = Ici 0 :=
  Subtype.range_coe

/-- The scalar semigroup restricted to the paper's nonnegative half-line. -/
noncomputable def scalarAffineNonnegativeKernel (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (t : ℝ≥0) : Kernel ℝ≥0 ℝ≥0 :=
  Kernel.comapRight
    ((scalarAffineTransitionKernel D b t).comap NNReal.toReal NNReal.continuous_coe.measurable)
    NNReal.isClosedEmbedding_coe.measurableEmbedding

instance scalarAffineNonnegativeKernel_isMarkovKernel (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (t : ℝ≥0) : IsMarkovKernel (scalarAffineNonnegativeKernel D b t) := by
  unfold scalarAffineNonnegativeKernel
  apply Kernel.IsMarkovKernel.comapRight
  intro x
  rw [Kernel.comap_apply, range_scalarNNReal]
  exact (mem_ae_iff_prob_eq_one measurableSet_Ici).mp
    (ae_nonneg_scalarAffineTransitionKernel D b x.coe_nonneg t)

omit [IsProbabilityMeasure P] in
theorem scalarAffineNonnegativeKernel_apply_image (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (t x : ℝ≥0) {S : Set ℝ≥0} (hS : MeasurableSet S) :
    scalarAffineNonnegativeKernel D b t x S =
      scalarAffineTransitionKernel D b t (x : ℝ) (NNReal.toReal '' S) := by
  rw [scalarAffineNonnegativeKernel, Kernel.comapRight_apply' _ _ _ hS, Kernel.comap_apply]

theorem map_scalarAffineNonnegativeKernel (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (t x : ℝ≥0) :
    (scalarAffineNonnegativeKernel D b t x).map NNReal.toReal =
      scalarAffineTransitionKernel D b t (x : ℝ) := by
  rw [scalarAffineNonnegativeKernel, Kernel.comapRight_apply, Kernel.comap_apply,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, range_scalarNNReal]
  exact Measure.restrict_eq_self_of_ae_mem (ae_nonneg_scalarAffineTransitionKernel D b x.coe_nonneg t)

@[simp] theorem scalarAffineNonnegativeKernel_zero (D : SourceBrownianBasis 1 Ω P) (b : ℝ) :
    scalarAffineNonnegativeKernel D b 0 = Kernel.id := by
  ext1 x
  apply NNReal.isClosedEmbedding_coe.measurableEmbedding.map_injective
  rw [map_scalarAffineNonnegativeKernel, scalarAffineTransitionKernel_zero,
    Kernel.id_apply, Kernel.id_apply, Measure.map_dirac' NNReal.continuous_coe.measurable]

theorem scalarAffineNonnegativeKernel_add (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (s t : ℝ≥0) :
    scalarAffineNonnegativeKernel D b (s + t) =
      scalarAffineNonnegativeKernel D b t ∘ₖ scalarAffineNonnegativeKernel D b s := by
  ext x S hS
  have hImage := NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hS
  rw [scalarAffineNonnegativeKernel_apply_image _ _ _ _ hS, scalarAffineTransitionKernel_add,
    Kernel.comp_apply' _ _ _ hImage, Kernel.comp_apply' _ _ _ hS,
    ← map_scalarAffineNonnegativeKernel D b s x,
    lintegral_map (Kernel.measurable_coe _ hImage) NNReal.continuous_coe.measurable]
  exact lintegral_congr fun y => (scalarAffineNonnegativeKernel_apply_image D b t y hS).symm

end Kernel

end ISDE.Finite
