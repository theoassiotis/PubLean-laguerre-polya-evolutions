module

public import HuaPickrell.BlockConfluence
public import HuaPickrell.FinitePathEstimates
public import HuaPickrell.CoincidentStarts
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Tactic

/-! # Normalized confluent determinant densities and the Scheffé bridge

The fixed-time conclusion follows from the determinant extension and Scheffé,
as in Lemma 4.3 of arXiv:1703.01813v3. The local integrable envelope is an
explicit analytic input: strict-start mass one and pointwise confluence alone
do not exclude loss of mass. Actual path stability is used only to identify
the normalized extension with the closed-start transition law.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators BoundedContinuousFunction ZeroAtInfty

namespace HuaPickrell.DeterminantExtension

set_option backward.isDefEq.respectTransparency false

open CoincidentStarts

variable {n : ℕ}

/-- Limits of the actual normalized determinant along every strict approach.
No mass, positivity, or kernel representation is included in this input. -/
def HasStrictConfluentLimits (s : ℂ) (p : TransitionDensity) (t : Time)
    (d : Chamber n → Chamber n → ℝ) : Prop :=
  ∀ x y : Chamber n,
    Tendsto (fun z : StrictChamber n => hpDensity s p t z.val y)
      (comap (Subtype.val : StrictChamber n → Chamber n) (𝓝 x)) (𝓝 (d x y))





def HasLocalStrictEnvelope (s : ℂ) (p : TransitionDensity) (t : Time) (n : ℕ) : Prop :=
  ∀ x : Chamber n, ∃ U ∈ 𝓝 x, ∃ g : Chamber n → ℝ,
    Integrable g (chamberVolume n) ∧ ∀ z ∈ U, Strict z →
      ∀ y : Chamber n, ‖hpDensity s p t z y‖ ≤ g y

/-- Every strict confluence limit is a continuous function of the closed
starting row, by the dense extension theorem. -/
theorem continuous_of_strictConfluentLimits {s : ℂ} {p : TransitionDensity} {t : Time}
    {d : Chamber n → Chamber n → ℝ} (hd : HasStrictConfluentLimits s p t d)
    (y : Chamber n) : Continuous (fun x => d x y) := by
  let hs := dense_setOf_strict n
  have he : hs.extend (fun z : StrictChamber n => hpDensity s p t z.val y) =
      (fun x => d x y) := funext fun x => hs.extend_eq_of_tendsto (hd x y)
  rw [← he]
  exact hs.continuous_extend (fun x => ⟨d x y, hd x y⟩)

/-- The extension agrees with the strict determinant wherever the original
Vandermonde denominator is nonzero. -/
theorem eq_hpDensity_at_strict {s : ℂ} {p : TransitionDensity} {t : Time}
    {d : Chamber n → Chamber n → ℝ} (hd : HasStrictConfluentLimits s p t d)
    (hp : Continuous (fun z : ℝ × ℝ => p t z.1 z.2))
    (x y : Chamber n) (hx : Strict x) : d x y = hpDensity s p t x y := by
  let hs := dense_setOf_strict n
  have h₁ := hs.extend_eq_of_tendsto (hd x y)
  have h₂ := hs.extend_eq (continuous_hpDensity_strict_start_of_scalar s p t hp y)
    (⟨x, hx⟩ : StrictChamber n)
  exact h₁.symm.trans h₂

/-- The canonical strict approximation is one of the actual strict approaches
covered by the confluence input. -/
theorem strictApprox_density_tendsto {s : ℂ} {p : TransitionDensity} {t : Time}
    {d : Chamber n → Chamber n → ℝ} (hd : HasStrictConfluentLimits s p t d)
    (x y : Chamber n) :
    Tendsto (fun k => hpDensity s p t (strictApprox x k) y) atTop (𝓝 (d x y)) := by
  let a : ℕ → StrictChamber n := fun k => ⟨strictApprox x k, strictApprox_strict x k⟩
  have ha : Tendsto a atTop (comap (Subtype.val : StrictChamber n → Chamber n) (𝓝 x)) :=
    tendsto_comap_iff.mpr (strictApprox_tendsto x)
  simpa only [Function.comp_def, a] using (hd x y).comp ha

/-- Measurability in the target is inherited from the strict scalar determinant
representations; it is not an extra boundary-density assumption. -/
theorem measurable_target_of_strictConfluentLimits {s : ℂ} {p : TransitionDensity} {t : Time}
    {d : Chamber n → Chamber n → ℝ} (hd : HasStrictConfluentLimits s p t d)
    (hp : Continuous (fun z : ℝ × ℝ => p t z.1 z.2)) (x : Chamber n) :
    Measurable (d x) :=
  measurable_of_tendsto_metrizable
    (fun k => (continuous_hpDensity_target_of_scalar s p t hp (strictApprox x k)).measurable)
    (tendsto_pi_nhds.mpr fun y => strictApprox_density_tendsto hd x y)

/-- Strict determinant nonnegativity passes to the actual confluent extension. -/
theorem nonnegative_of_strictConfluentLimits {s : ℂ} {p : TransitionDensity} {t : Time}
    {d : Chamber n → Chamber n → ℝ} (hd : HasStrictConfluentLimits s p t d)
    (P : MarkovSemigroup (Chamber n)) (hP : HasHPInteriorDensity s p P) (ht : 0 < t)
    (x y : Chamber n) : 0 ≤ d x y := by
  exact ge_of_tendsto (strictApprox_density_tendsto hd x y)
    (Eventually.of_forall fun k => (hP t ht (strictApprox x k) (strictApprox_strict x k)).1 y)

/-- Local strict domination produces the missing mass-one normalization at
every closed row. This step uses the actual normalized strict transition law. -/
theorem integrable_and_integral_one {s : ℂ} {p : TransitionDensity} {t : Time}
    {d : Chamber n → Chamber n → ℝ} (hd : HasStrictConfluentLimits s p t d)
    (hp : Continuous (fun z : ℝ × ℝ => p t z.1 z.2))
    (P : MarkovSemigroup (Chamber n)) (hP : HasHPInteriorDensity s p P) (ht : 0 < t)
    (henv : HasLocalStrictEnvelope s p t n) (x : Chamber n) :
    Integrable (d x) (chamberVolume n) ∧ (∫ y, d x y ∂chamberVolume n) = 1 := by
  obtain ⟨U, hU, g, hgi, hbound⟩ := henv x
  have hUevent : ∀ᶠ k in atTop, strictApprox x k ∈ U := (strictApprox_tendsto x).eventually hU
  have hdom : ∀ᶠ k in atTop, ∀ᵐ y ∂chamberVolume n,
      ‖hpDensity s p t (strictApprox x k) y‖ ≤ g y := by
    filter_upwards [hUevent] with k hk
    exact Eventually.of_forall (hbound _ hk (strictApprox_strict x k))
  have hdmeas := measurable_target_of_strictConfluentLimits hd hp x
  have hlim (y) := strictApprox_density_tendsto hd x y
  have hlimbound (y : Chamber n) : ‖d x y‖ ≤ g y := by
    apply le_of_tendsto ((hlim y).norm)
    filter_upwards [hUevent] with k hk
    exact hbound _ hk (strictApprox_strict x k) y
  have hdi : Integrable (d x) (chamberVolume n) :=
    hgi.mono' hdmeas.aestronglyMeasurable (Eventually.of_forall hlimbound)
  have hmass (k : ℕ) : (∫ y, hpDensity s p t (strictApprox x k) y ∂chamberVolume n) = 1 := by
    have hden := (hP t ht (strictApprox x k) (strictApprox_strict x k)).2
    have : IsProbabilityMeasure ((chamberVolume n).withDensity
        (fun y => ENNReal.ofReal (hpDensity s p t (strictApprox x k) y))) := by
      rw [← hden]
      have := P.isMarkov t
      infer_instance
    exact (integrable_and_integral_one_of_probability_density (chamberVolume n) _
      (continuous_hpDensity_target_of_scalar s p t hp _).measurable
      ((hP t ht _ (strictApprox_strict x k)).1)).2
  have hInt : Tendsto (fun k => ∫ y, hpDensity s p t (strictApprox x k) y ∂chamberVolume n)
      atTop (𝓝 (∫ y, d x y ∂chamberVolume n)) :=
    tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun k => (continuous_hpDensity_target_of_scalar s p t hp _).aestronglyMeasurable)
      hdom hgi (Eventually.of_forall hlim)
  refine ⟨hdi, ?_⟩
  exact tendsto_nhds_unique hInt (by simpa only [hmass] using (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))

/-- The exact arbitrary-block source density limit. This carries every Taylor
factorial and every cross-block gap from the checked mixed confluence theorem. -/
theorem hpDensity_mixed_blocks_tendsto {B : ℕ} (m : Fin B → ℕ)
    [∀ b, NeZero (m b)] {A : Type*} (L : Filter A)
    (u : A → ∀ b, Fin (m b) → ℝ) (z : Fin B → ℝ) (hz : Function.Injective z)
    (hu : ∀ b i, Tendsto (fun a => u a b i) L (𝓝 (z b)))
    (hs : ∀ᶠ a in L, ∀ b, StrictMono (u a b))
    (s : ℂ) (p : TransitionDensity) (t : Time) (y : Chamber (∑ b, m b))
    (hp : ∀ b j, ContDiff ℝ (m b - 1 : ℕ) (fun v => p t v (y.val j)))
    (X : A → Chamber (∑ b, m b))
    (hX : ∀ a, (X a).val = BlockConfluence.Many.flatten m (u a)) :
    Tendsto (fun a => hpDensity s p t (X a) y) L
      (𝓝 (Real.exp (-eigenvalue s (∑ b, m b) * (t : ℝ)) * vandermonde y.val *
        ((∏ b : Fin B, ∏ i : Fin (m b), (i.val.factorial : ℝ)⁻¹) *
          (BlockConfluence.Many.derivativeMatrix m (fun j v => p t v (y.val j)) z).det /
            BlockConfluence.Many.limitingCrossGaps m z))) := by
  have hh := BlockConfluence.Many.tendsto_vandermonde_quotient_mixed
    m L u z hz hu hs (fun j v => p t v (y.val j)) hp
  have ht := hh.const_mul
    (Real.exp (-eigenvalue s (∑ b, m b) * (t : ℝ)) * vandermonde y.val)
  apply ht.congr'
  filter_upwards [] with a
  unfold hpDensity karlinMcGregor
  rw [hX a]
  rw [show (Matrix.of (fun i j => p t (BlockConfluence.Many.flatten m (u a) i) (y.val j))) =
    (fun i j => p t (BlockConfluence.Many.flatten m (u a) i) (y.val j)) from rfl]
  ring

universe v

/-- Synchronous path stability is used only to identify a closed-start law
with a limit of actual strict-start laws. It does not establish the final
fixed-time continuity conclusion in this module. -/
theorem weak_strictApprox_of_realizesHPSDE {s : ℂ}
    {P : MarkovSemigroup (Chamber n)} (hP : RealizesHPSDE.{v} s n P)
    (t : Time) (x : Chamber n) (g : Chamber n →ᵇ ℝ) :
    Tendsto (fun k => kernelAction (P.kernel t) g (strictApprox x k)) atTop
      (𝓝 (kernelAction (P.kernel t) g x)) := by
  classical
  obtain ⟨Ω, mΩ, μ, hμ, ⟨D⟩⟩ := exists_brownianBasis.{v} n
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure μ := hμ
  obtain ⟨X, hX, hLawX⟩ := hP Ω μ D x
  choose Y hY hLawY using fun k => hP Ω μ D (strictApprox x k)
  obtain ⟨C, _, hcmp⟩ := isHPSolution_synchronous s n
  let E := fun k : ℕ => (∑ i, ((arsinhChamber (strictApprox x k)).val i -
    (arsinhChamber x).val i) ^ 2) * Real.exp (C * (t : ℝ))
  have hE : Tendsto E atTop (𝓝 0) := by
    have hcont : Continuous (fun z : Chamber n =>
        (∑ i, ((arsinhChamber z).val i - (arsinhChamber x).val i) ^ 2) *
          Real.exp (C * (t : ℝ))) := by
      apply Continuous.mul _ continuous_const
      exact continuous_finsetSum _ fun i _ =>
        ((((continuous_apply i).comp continuous_subtype_val).comp
          (continuous_arsinhChamber n)).sub continuous_const).pow 2
    simpa only [E, Function.comp_def, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero, zero_mul] using hcont.continuousAt.tendsto.comp (strictApprox_tendsto x)
  have hYlim : ∀ᵐ ω ∂μ, Tendsto (fun k => Y k t ω) atTop (𝓝 (X t ω)) := by
    filter_upwards [ae_all_iff.mpr fun k => hcmp D (hY k).1 hX.1] with ω hω
    have hTrans : Tendsto (fun k => arsinhChamber (Y k t ω)) atTop
        (𝓝 (arsinhChamber (X t ω))) := by
      apply tendsto_subtype_rng.mpr
      apply tendsto_pi_nhds.mpr
      intro i
      let F := fun k => (arsinhChamber (Y k t ω)).val i - (arsinhChamber (X t ω)).val i
      have hF : Tendsto F atTop (𝓝 0) := by
        have hle (k : ℕ) : ‖F k‖ ≤ Real.sqrt (E k) := by
          have hs := Finset.single_le_sum (s := Finset.univ) (fun j _ =>
            sq_nonneg ((arsinhChamber (Y k t ω)).val j - (arsinhChamber (X t ω)).val j))
              (Finset.mem_univ i)
          have hb : F k ^ 2 ≤ E k := hs.trans (hω k t)
          have hn := (sq_nonneg (F k)).trans hb
          apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
          rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hn]
          exact hb
        apply squeeze_zero_norm hle
        simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hE
      simpa only [F, sub_add_cancel, zero_add] using
        hF.add_const ((arsinhChamber (X t ω)).val i)
    have hh := (continuous_sinhChamber n).continuousAt.tendsto.comp hTrans
    simpa only [Function.comp_def, sinhChamber_arsinhChamber] using hh
  have hIntY (k : ℕ) : (∫ ω, g (Y k t ω) ∂μ) =
      kernelAction (P.kernel t) g (strictApprox x k) := by
    rw [kernelAction, ← measure_map_eq_kernel_of_initial (hLawY k) (hY k).1.1.initial t]
    exact (integral_map (((hY k).1.1.adapted t).mono (D.filtration.le t)).measurable.aemeasurable
      g.continuous.aestronglyMeasurable).symm
  have hIntX : (∫ ω, g (X t ω) ∂μ) = kernelAction (P.kernel t) g x := by
    rw [kernelAction, ← measure_map_eq_kernel_of_initial hLawX hX.1.1.initial t]
    exact (integral_map ((hX.1.1.adapted t).mono (D.filtration.le t)).measurable.aemeasurable
      g.continuous.aestronglyMeasurable).symm
  have hh : Tendsto (fun k => ∫ ω, g (Y k t ω) ∂μ) atTop (𝓝 (∫ ω, g (X t ω) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    · intro k
      exact (g.continuous.measurable.comp
        (((hY k).1.1.adapted t).mono (D.filtration.le t)).measurable).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      exact Eventually.of_forall fun _ => g.norm_coe_le_norm _
    · exact hYlim.mono fun _ h => g.continuous.continuousAt.tendsto.comp h
  rw [hIntX] at hh
  exact hh.congr fun k => hIntY k

private theorem strict_density_integrable_and_one {s : ℂ} {p : TransitionDensity}
    (P : MarkovSemigroup (Chamber n)) (hP : HasHPInteriorDensity s p P)
    (t : Time) (ht : 0 < t) (hp : Continuous (fun z : ℝ × ℝ => p t z.1 z.2))
    (x : Chamber n) (hx : Strict x) :
    Integrable (hpDensity s p t x) (chamberVolume n) ∧
      (∫ y, hpDensity s p t x y ∂chamberVolume n) = 1 := by
  have := P.isMarkov t
  have : IsProbabilityMeasure ((chamberVolume n).withDensity
      (fun y => ENNReal.ofReal (hpDensity s p t x y))) := by
    rw [← (hP t ht x hx).2]
    infer_instance
  exact integrable_and_integral_one_of_probability_density (chamberVolume n) _
    (continuous_hpDensity_target_of_scalar s p t hp x).measurable (hP t ht x hx).1

private theorem strict_kernelAction_eq_integral {s : ℂ} {p : TransitionDensity}
    (P : MarkovSemigroup (Chamber n)) (hP : HasHPInteriorDensity s p P)
    (t : Time) (ht : 0 < t) (hp : Continuous (fun z : ℝ × ℝ => p t z.1 z.2))
    (x : Chamber n) (hx : Strict x) (g : Chamber n →ᵇ ℝ) :
    kernelAction (P.kernel t) g x = ∫ y, g y * hpDensity s p t x y ∂chamberVolume n := by
  unfold kernelAction
  rw [(hP t ht x hx).2, integral_withDensity_eq_integral_toReal_smul
    (continuous_hpDensity_target_of_scalar s p t hp x).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal ((hP t ht x hx).1 y), smul_eq_mul, mul_comm]

/-- Normalize and identify the determinant extension with the actual closed
start law. The weak strict-approximation premise is only an identification
input; continuity of the resulting density action comes later from Scheffé. -/
theorem kernel_eq_confluent_density_of_weakStrictApprox {s : ℂ} {p : TransitionDensity}
    (P : MarkovSemigroup (Chamber n)) (hP : HasHPInteriorDensity s p P)
    (t : Time) (ht : 0 < t) (hp : Continuous (fun z : ℝ × ℝ => p t z.1 z.2))
    (d : Chamber n → Chamber n → ℝ) (hd : HasStrictConfluentLimits s p t d)
    (henv : HasLocalStrictEnvelope s p t n)
    (hweak : ∀ (x : Chamber n) (g : Chamber n →ᵇ ℝ),
      Tendsto (fun k => kernelAction (P.kernel t) g (strictApprox x k)) atTop
        (𝓝 (kernelAction (P.kernel t) g x))) (x : Chamber n) :
    P.kernel t x = (chamberVolume n).withDensity (fun y => ENNReal.ofReal (d x y)) := by
  have hdm := measurable_target_of_strictConfluentLimits hd hp x
  have hdpos := nonnegative_of_strictConfluentLimits hd P hP ht x
  obtain ⟨hdi, hmass⟩ := integrable_and_integral_one hd hp P hP ht henv x
  have hprob : IsProbabilityMeasure ((chamberVolume n).withDensity
      (fun y => ENNReal.ofReal (d x y))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hdi (Eventually.of_forall hdpos), hmass]
    simp
  have := P.isMarkov t
  let _ : IsProbabilityMeasure ((chamberVolume n).withDensity
      (fun y => ENNReal.ofReal (d x y))) := hprob
  let _ : LocallyCompactSpace (Chamber n) :=
    (isClosed_monotone (α := ℝ) (β := Fin n)).locallyCompactSpace
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g := f.toBoundedContinuousFunction
  have hFint (k : ℕ) := strict_density_integrable_and_one P hP t ht hp
    (strictApprox x k) (strictApprox_strict x k)
  have hlim : Tendsto (fun k => ∫ y, g y * hpDensity s p t (strictApprox x k) y ∂chamberVolume n)
      atTop (𝓝 (∫ y, g y * d x y ∂chamberVolume n)) := by
    apply tendsto_integral_bounded_mul_of_density_convergence (chamberVolume n) atTop
      (fun k y => hpDensity s p t (strictApprox x k) y) (d x) g ‖g‖
      (fun k => (hFint k).1) hdi
      (fun k => Eventually.of_forall ((hP t ht _ (strictApprox_strict x k)).1))
      (Eventually.of_forall hdpos) (Eventually.of_forall fun y => strictApprox_density_tendsto hd x y)
      _ g.continuous.aestronglyMeasurable (Eventually.of_forall g.norm_coe_le_norm)
    simpa only [funext (fun k => (hFint k).2), hmass] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hlimK : Tendsto (fun k => kernelAction (P.kernel t) g (strictApprox x k))
      atTop (𝓝 (∫ y, g y * d x y ∂chamberVolume n)) :=
    hlim.congr fun k => (strict_kernelAction_eq_integral P hP t ht hp _ (strictApprox_strict x k) g).symm
  have heq := tendsto_nhds_unique (hweak x g) hlimK
  change kernelAction (P.kernel t) g x = _
  rw [heq, integral_withDensity_eq_integral_toReal_smul hdm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (⇑f)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal (hdpos y), smul_eq_mul, mul_comm]
  rfl

/-- The closed-start density identification for an actual realized HP SDE. -/
theorem kernel_eq_confluent_density_of_realizes {s : ℂ} {p : TransitionDensity}
    (P : MarkovSemigroup (Chamber n)) (hP : HasHPInteriorDensity s p P)
    (hreal : RealizesHPSDE.{v} s n P)
    (t : Time) (ht : 0 < t) (hp : Continuous (fun z : ℝ × ℝ => p t z.1 z.2))
    (d : Chamber n → Chamber n → ℝ) (hd : HasStrictConfluentLimits s p t d)
    (henv : HasLocalStrictEnvelope s p t n) (x : Chamber n) :
    P.kernel t x = (chamberVolume n).withDensity (fun y => ENNReal.ofReal (d x y)) :=
  kernel_eq_confluent_density_of_weakStrictApprox P hP t ht hp d hd henv
    (fun x g => weak_strictApprox_of_realizesHPSDE hreal t x g) x

/-- Fixed positive-time continuity on the whole closed chamber follows by the
determinant extension, mass normalization, and Scheffé. Path stability enters
only the preceding identification theorem. -/
theorem continuous_kernelAction_via_determinant {s : ℂ} {p : TransitionDensity}
    (P : MarkovSemigroup (Chamber n)) (hP : HasHPInteriorDensity s p P)
    (hreal : RealizesHPSDE.{v} s n P)
    (t : Time) (ht : 0 < t) (hp : Continuous (fun z : ℝ × ℝ => p t z.1 z.2))
    (d : Chamber n → Chamber n → ℝ) (hd : HasStrictConfluentLimits s p t d)
    (henv : HasLocalStrictEnvelope s p t n) (g : Chamber n →ᵇ ℝ) :
    Continuous (kernelAction (P.kernel t) g) := by
  have := P.isMarkov t
  exact continuous_kernelAction_of_continuous_density (chamberVolume n) (P.kernel t) d
    (measurable_target_of_strictConfluentLimits hd hp)
    (nonnegative_of_strictConfluentLimits hd P hP ht)
    (kernel_eq_confluent_density_of_realizes P hP hreal t ht hp d hd henv)
    (continuous_of_strictConfluentLimits hd) g ‖g‖
    g.continuous.aestronglyMeasurable (Eventually.of_forall g.norm_coe_le_norm)

/-- A determinant with bounded columns has the factorial product bound. -/
theorem norm_det_le_factorial_prod (M : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (_hg : ∀ j, 0 ≤ g j) (hM : ∀ i j, ‖M i j‖ ≤ g j) :
    ‖M.det‖ ≤ (n.factorial : ℝ) * ∏ j, g j := by
  classical
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ e : Equiv.Perm (Fin n), ‖e.sign • ∏ i, M (e i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _e : Equiv.Perm (Fin n), ∏ i, g i := by
      apply Finset.sum_le_sum
      intro e _
      have hsign (v : ℝ) : ‖e.sign • v‖ = ‖v‖ := by
        rcases Int.units_eq_one_or e.sign with h | h <;> simp [h]
      rw [hsign, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hM (e i) i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_factorial]

/-- A compact-start scalar derivative bound controls every Newton coefficient,
including arbitrarily small unequal gaps. -/
theorem norm_newtonCoefficients_le [NeZero n] (x : Chamber n) (hx : Strict x)
    (f : Fin n → ℝ → ℝ) (hf : ∀ j, ContDiff ℝ (n - 1 : ℕ) (f j))
    (a b : ℝ) (hbox : ∀ i, x.val i ∈ Icc a b)
    (g : Fin n → ℝ) (_hg : ∀ j, 0 ≤ g j)
    (hD : ∀ k < n, ∀ j, ∀ u ∈ Icc a b, ‖iteratedDeriv k (f j) u‖ ≤ g j)
    (i j : Fin n) :
    ‖newtonCoefficients x.val (fun r k => f k (x.val r)) i j‖ ≤ g j := by
  obtain ⟨u, hu, he⟩ := FullConfluence.newtonCoefficients_meanValue x.val hx f hf i j
  have hubox : u ∈ Icc a b := ⟨(hbox 0).1.trans hu.1, hu.2.trans (hbox i).2⟩
  rw [he, norm_mul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ (i.val.factorial : ℝ))]
  have hfac : (i.val.factorial : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by
      have hf : (1 : ℕ) ≤ i.val.factorial := Nat.factorial_pos _
      exact_mod_cast hf)
  exact (mul_le_mul hfac (hD i.val i.isLt j u hubox) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The explicit target-side envelope produced by the scalar derivative bound. -/
def derivativeDensityEnvelope (s : ℂ) (n : ℕ) (t : Time) (G : ℝ → ℝ)
    (y : Chamber n) : ℝ :=
  Real.exp (-eigenvalue s n * (t : ℝ)) * ‖vandermonde y.val‖ *
    (n.factorial : ℝ) * ∏ j, G (y.val j)

/-- Scalar derivative envelopes give the required source-uniform determinant
bound directly through Newton interpolation, rather than by path continuity. -/
theorem hpDensity_le_derivativeEnvelope [NeZero n] (s : ℂ) (p : TransitionDensity)
    (t : Time) (a b : ℝ) (G : ℝ → ℝ) (hG : ∀ y, 0 ≤ G y)
    (hp : ∀ y, ContDiff ℝ (n - 1 : ℕ) (fun u => p t u y))
    (hD : ∀ k < n, ∀ u ∈ Icc a b, ∀ y, ‖iteratedDeriv k (fun v => p t v y) u‖ ≤ G y)
    (x : Chamber n) (hx : Strict x) (hbox : ∀ i, x.val i ∈ Icc a b) (y : Chamber n) :
    ‖hpDensity s p t x y‖ ≤ derivativeDensityEnvelope s n t G y := by
  let C := newtonCoefficients x.val (fun i j => p t (x.val i) (y.val j))
  have hC (i j : Fin n) : ‖C i j‖ ≤ G (y.val j) :=
    norm_newtonCoefficients_le x hx (fun j u => p t u (y.val j)) (fun j => hp (y.val j))
      a b hbox (fun j => G (y.val j)) (fun j => hG (y.val j))
      (fun k hk j u hu => hD k hk u hu (y.val j)) i j
  have hdet := norm_det_le_factorial_prod C (fun j => G (y.val j)) (fun j => hG _) hC
  have hform : hpDensity s p t x y =
      Real.exp (-eigenvalue s n * (t : ℝ)) * vandermonde y.val * C.det := by
    calc
      _ = Real.exp (-eigenvalue s n * (t : ℝ)) * vandermonde y.val *
          (karlinMcGregor p t x y / vandermonde x.val) := by unfold hpDensity; ring
      _ = _ := by rw [karlinMcGregor, normalized_det_eq_newtonCoefficients _ _
        (vandermonde_pos_of_strict x hx).ne']
  rw [hform, norm_mul, norm_mul, Real.norm_eq_abs (Real.exp _),
    abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hdet (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).trans_eq
    (by unfold derivativeDensityEnvelope; ring)

/-- An explicit sufficient local scalar-envelope input. All moment/tail work
is isolated in the displayed integrability of the target determinant envelope. -/
theorem localStrictEnvelope_of_derivativeEnvelopes [NeZero n] (s : ℂ)
    (p : TransitionDensity) (t : Time)
    (hp : ∀ y, ContDiff ℝ (n - 1 : ℕ) (fun u => p t u y))
    (henv : ∀ x : Chamber n, ∃ a b : ℝ, (∀ i, x.val i ∈ Ioo a b) ∧
      ∃ G : ℝ → ℝ, (∀ y, 0 ≤ G y) ∧
        Integrable (derivativeDensityEnvelope s n t G) (chamberVolume n) ∧
        ∀ k < n, ∀ u ∈ Icc a b, ∀ y, ‖iteratedDeriv k (fun v => p t v y) u‖ ≤ G y) :
    HasLocalStrictEnvelope s p t n := by
  intro x
  obtain ⟨a, b, hx, G, hG, hGi, hD⟩ := henv x
  let U : Set (Chamber n) := {z | ∀ i, z.val i ∈ Ioo a b}
  have hUopen : IsOpen U := by
    change IsOpen {z : Chamber n | ∀ i, z.val i ∈ Ioo a b}
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_Ioo.preimage ((continuous_apply i).comp continuous_subtype_val)
  refine ⟨U, hUopen.mem_nhds hx, derivativeDensityEnvelope s n t G, hGi, ?_⟩
  intro z hz hstrict y
  exact hpDensity_le_derivativeEnvelope s p t a b G hG hp hD z hstrict
    (fun i => ⟨(hz i).1.le, (hz i).2.le⟩) y

/-- A deliberately generous polynomial envelope for the ascending Vandermonde.
It is sufficient whenever all scalar polynomial moments of the envelope exist. -/
theorem abs_vandermonde_le_polynomialEnvelope (y : Fin n → ℝ) :
    ‖vandermonde y‖ ≤ ∏ i, (1 + |y i|) ^ (2 * (n - 1)) := by
  let B := ∏ i, a (y i) ^ (n - 1)
  have hB : 1 ≤ B := by
    have hh : (∏ _i : Fin n, (1 : ℝ)) ≤ ∏ i, a (y i) ^ (n - 1) := by
      apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
      intro i _
      apply one_le_pow₀
      unfold a
      exact le_add_of_nonneg_right (sq_nonneg _)
    simpa only [Finset.prod_const_one] using hh
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hBB : B ≤ B ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) hB0]
  have hΔB : ‖vandermonde y‖ ≤ B := by
    apply (sq_le_sq₀ (norm_nonneg _) hB0).mp
    simpa only [Real.norm_eq_abs, sq_abs] using (vandermonde_sq_le y).trans hBB
  apply hΔB.trans
  apply Finset.prod_le_prod₀
  · intro i _
    exact pow_nonneg (by unfold a; positivity) _
  · intro i _
    have hi : a (y i) ≤ (1 + |y i|) ^ 2 := by
      unfold a
      nlinarith [abs_nonneg (y i), sq_abs (y i)]
    rw [pow_mul]
    exact pow_le_pow_left₀ (by unfold a; positivity) hi _



theorem integrable_derivativeDensityEnvelope (s : ℂ) (n : ℕ) (t : Time)
    (G : ℝ → ℝ) (hG : ∀ y, 0 ≤ G y)
    (hiG : Integrable G (volume : Measure ℝ))
    (hiM : Integrable (fun y => (1 + |y|) ^ (2 * (n - 1)) * G y) (volume : Measure ℝ)) :
    Integrable (derivativeDensityEnvelope s n t G) (chamberVolume n) := by
  have hpG : Integrable (fun y : Fin n → ℝ => ∏ i, G (y i)) volume :=
    Integrable.fintype_prod (fun _ => hiG)
  have hpM : Integrable (fun y : Fin n → ℝ => ∏ i,
      (1 + |y i|) ^ (2 * (n - 1)) * G (y i)) volume :=
    Integrable.fintype_prod (fun _ => hiM)
  have hGch : Integrable (fun y : Chamber n => ∏ i, G (y.val i)) (chamberVolume n) := by
    have hr := hpG.restrict (s := {y : Fin n → ℝ | Monotone y})
    rw [← chamberVolume_map_val n] at hr
    exact hr.comp_measurable measurable_subtype_coe
  have hMch : Integrable (fun y : Chamber n => ∏ i,
      (1 + |y.val i|) ^ (2 * (n - 1)) * G (y.val i)) (chamberVolume n) := by
    have hr := hpM.restrict (s := {y : Fin n → ℝ | Monotone y})
    rw [← chamberVolume_map_val n] at hr
    exact hr.comp_measurable measurable_subtype_coe
  have hbase : Integrable (fun y : Chamber n => ‖vandermonde y.val‖ * ∏ i, G (y.val i))
      (chamberVolume n) := by
    apply hMch.mono' ((((continuous_vandermonde n).comp continuous_subtype_val).norm).aestronglyMeasurable.mul
      hGch.aestronglyMeasurable)
    filter_upwards [] with y
    have hprod : 0 ≤ ∏ i, G (y.val i) := Finset.prod_nonneg fun i _ => hG _
    change ‖‖vandermonde y.val‖ * ∏ i, G (y.val i)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hprod), Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (abs_vandermonde_le_polynomialEnvelope y.val) hprod
  have hh := hbase.const_mul (Real.exp (-eigenvalue s n * (t : ℝ)) * (n.factorial : ℝ))
  apply hh.congr
  filter_upwards [] with y
  unfold derivativeDensityEnvelope
  ring

/-- A compact-start scalar derivative envelope with all polynomial target
moments supplies the exact local domination input used for normalization. -/
theorem localStrictEnvelope_of_scalar_momentEnvelopes [NeZero n] (s : ℂ)
    (p : TransitionDensity) (t : Time)
    (hp : ∀ y, ContDiff ℝ (n - 1 : ℕ) (fun u => p t u y))
    (henv : ∀ a b : ℝ, ∃ G : ℝ → ℝ, (∀ y, 0 ≤ G y) ∧
      (∀ m : ℕ, Integrable (fun y => (1 + |y|) ^ m * G y) (volume : Measure ℝ)) ∧
      ∀ k < n, ∀ u ∈ Icc a b, ∀ y, ‖iteratedDeriv k (fun v => p t v y) u‖ ≤ G y) :
    HasLocalStrictEnvelope s p t n := by
  apply localStrictEnvelope_of_derivativeEnvelopes s p t hp
  intro x
  let R := ‖x.val‖ + 1
  obtain ⟨G, hG, hMom, hD⟩ := henv (-R) R
  refine ⟨-R, R, ?_, G, hG, ?_, hD⟩
  · intro i
    have hi : |x.val i| ≤ ‖x.val‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.val i
    have hi' := abs_le.mp hi
    exact ⟨by dsimp [R]; linarith [hi'.1], by dsimp [R]; linarith [hi'.2]⟩
  · apply integrable_derivativeDensityEnvelope s n t G hG
    · simpa only [pow_zero, one_mul] using hMom 0
    · exact hMom _

/-- The actual contiguous equality blocks of an ascending closed row. The
flattening retains the source's ordered `Fin n` convention. -/
structure CollisionBlocks (x : Chamber n) where
  count : ℕ
  size : Fin count → ℕ
  positive : ∀ b, 0 < size b
  value : Fin count → ℝ
  strict : StrictMono value
  flatten : BlockConfluence.Many.OrderedFlattening size n
  row : ∀ b i, x.val (flatten.equiv ⟨b, i⟩) = value b

/-- Every closed ascending row has a canonical presentation by its distinct
values and their nonempty ordered fibers. -/
theorem exists_collisionBlocks (x : Chamber n) : Nonempty (CollisionBlocks x) := by
  classical
  let S : Finset ℝ := Finset.univ.image x.val
  let B := S.card
  let e : Fin B ≃o S := Finset.orderIsoOfFin S rfl
  let z : Fin B → ℝ := fun b => (e b).val
  have hz : StrictMono z := e.strictMono
  let F := fun b : Fin B => {i : Fin n // x.val i = z b}
  let d := fun b : Fin B => Fintype.card (F b)
  have hF (b : Fin B) : Nonempty (F b) := by
    have hb : z b ∈ S := (e b).property
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hb
    exact ⟨⟨i, hi⟩⟩
  have hd (b : Fin B) : 0 < d b := Fintype.card_pos_iff.mpr (hF b)
  let q : ∀ b : Fin B, Fin (d b) ≃o F b :=
    fun b => Fintype.orderIsoFinOfCardEq (F b) rfl
  let I : BlockConfluence.Many.Index d → Fin n := fun u => (q u.1 u.2).val
  have hinj : Function.Injective I := by
    rintro ⟨b, i⟩ ⟨c, j⟩ he
    have he' : (q b i).val = (q c j).val := he
    have hb : z b = z c := (q b i).property.symm.trans (by rw [he']; exact (q c j).property)
    have hbc : b = c := hz.injective hb
    subst c
    have hij : i = j := (q b).injective (Subtype.ext he)
    subst j
    rfl
  have hsurj : Function.Surjective I := by
    intro i
    have hi : x.val i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    let b := e.symm ⟨x.val i, hi⟩
    have hzb : z b = x.val i := congrArg Subtype.val (e.apply_symm_apply ⟨x.val i, hi⟩)
    refine ⟨⟨b, (q b).symm ⟨i, hzb.symm⟩⟩, ?_⟩
    change ((q b) ((q b).symm ⟨i, hzb.symm⟩)).val = i
    rw [OrderIso.apply_symm_apply]
  let E : BlockConfluence.Many.OrderedFlattening d n :=
    { equiv := Equiv.ofBijective I ⟨hinj, hsurj⟩
      within := fun b i j => (q b).lt_iff_lt
      between := by
        intro b c hbc i j
        apply lt_of_not_ge
        intro hle
        have hh := x.property hle
        change x.val ((q c j).val) ≤ x.val ((q b i).val) at hh
        rw [(q c j).property, (q b i).property] at hh
        exact (not_le_of_gt (hz hbc)) hh }
  exact ⟨⟨B, d, hd, z, hz, E, fun b i => (q b i).property⟩⟩

/-- The derivative matrix in any actual ordered collision-block presentation. -/
def collisionDerivativeMatrix {x : Chamber n} (C : CollisionBlocks x)
    (f : Fin n → ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => iteratedDeriv (C.flatten.equiv.symm i).2.val (f j)
    (C.value (C.flatten.equiv.symm i).1)

/-- The concrete factorial-corrected closed-start determinant density. -/
def collisionDensity (s : ℂ) (p : TransitionDensity) (t : Time)
    (x y : Chamber n) : ℝ :=
  let C := Classical.choice (exists_collisionBlocks x)
  Real.exp (-eigenvalue s n * (t : ℝ)) * vandermonde y.val *
    ((∏ b : Fin C.count, ∏ i : Fin (C.size b), (i.val.factorial : ℝ)⁻¹) *
      (collisionDerivativeMatrix C (fun j v => p t v (y.val j))).det /
        BlockConfluence.Many.limitingCrossGaps C.size C.value)

/-- Arbitrary strict approaches to a closed row have the actual collision-block
limit. The block presentation is constructed from the row, not supplied as an
additional hypothesis. -/
theorem hpDensity_tendsto_at_collision {s : ℂ} {p : TransitionDensity} {t : Time}
    (hp : ∀ y, ContDiff ℝ (n - 1 : ℕ) (fun u => p t u y))
    (x y : Chamber n) {A : Type*} (L : Filter A) (X : A → Chamber n)
    (hX : Tendsto X L (𝓝 x)) (hs : ∀ᶠ a in L, Strict (X a)) :
    Tendsto (fun a => hpDensity s p t (X a) y) L (𝓝 (collisionDensity s p t x y)) := by
  classical
  let C := Classical.choice (exists_collisionBlocks x)
  let d := C.size
  let E := C.flatten
  let _ : ∀ b, NeZero (d b) := fun b => ⟨Nat.ne_of_gt (C.positive b)⟩
  let u := fun a b i => (X a).val (E.equiv ⟨b, i⟩)
  let f : BlockConfluence.Many.Index d → ℝ → ℝ := fun j v => p t v (y.val (E.equiv j))
  have hu (b : Fin C.count) (i : Fin (d b)) :
      Tendsto (fun a => u a b i) L (𝓝 (C.value b)) := by
    have hh := (((continuous_apply (E.equiv ⟨b, i⟩)).comp continuous_subtype_val).tendsto x).comp hX
    have hrow : x.val (E.equiv ⟨b, i⟩) = C.value b := C.row b i
    simpa only [Function.comp_def, u, hrow] using hh
  have hus : ∀ᶠ a in L, ∀ b, StrictMono (u a b) := by
    filter_upwards [hs] with a ha
    intro b i j hij
    exact ha ((E.within b i j).2 hij)
  have hsize (b : Fin C.count) : d b ≤ n := by
    have hm : StrictMono (fun i : Fin (d b) => E.equiv ⟨b, i⟩) :=
      fun i j hij => (E.within b i j).2 hij
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hm.injective
  have hf (b : Fin C.count) (j : BlockConfluence.Many.Index d) :
      ContDiff ℝ (d b - 1 : ℕ) (f j) :=
    (hp (y.val (E.equiv j))).of_le (by exact_mod_cast Nat.sub_le_sub_right (hsize b) 1)
  have hh := BlockConfluence.Many.tendsto_normalized_det_blocks_factorials
    d L u C.value C.strict.injective hu hus f hf
  have hD : (BlockConfluence.Many.derivativeRows d f C.value).det =
      (collisionDerivativeMatrix C (fun j v => p t v (y.val j))).det := by
    rw [← Matrix.det_reindex_self E.equiv]
    congr 1
    ext i j
    change iteratedDeriv (E.equiv.symm i).2.val
      (fun v => p t v (y.val (E.equiv (E.equiv.symm j))))
      (C.value (E.equiv.symm i).1) = _
    rw [E.equiv.apply_symm_apply]
    rfl
  rw [hD] at hh
  have hden (a : A) : (∏ b, vandermonde (u a b)) * BlockConfluence.Many.crossGaps d (u a) =
      vandermonde (X a).val := by
    rw [← BlockConfluence.Many.vandermonde_flatten d E (u a)]
    congr 1
    funext i
    change (X a).val (E.equiv (E.equiv.symm i)) = _
    rw [E.equiv.apply_symm_apply]
  have hnum (a : A) : (BlockConfluence.Many.evaluation d f (u a)).det =
      karlinMcGregor p t (X a) y := by
    rw [← Matrix.det_reindex_self E.equiv]
    congr 1
    ext i j
    change p t ((X a).val (E.equiv (E.equiv.symm i)))
      (y.val (E.equiv (E.equiv.symm j))) = _
    rw [E.equiv.apply_symm_apply, E.equiv.apply_symm_apply]
  simp_rw [hden, hnum] at hh
  have ht := hh.const_mul (Real.exp (-eigenvalue s n * (t : ℝ)) * vandermonde y.val)
  change Tendsto _ L (𝓝 (collisionDensity s p t x y)) at ht
  apply ht.congr'
  filter_upwards [] with a
  unfold hpDensity
  ring

/-- Scalar start smoothness alone supplies every strict confluence limit for
the concrete collision determinant density. -/
theorem collisionDensity_hasStrictConfluentLimits (s : ℂ) (p : TransitionDensity) (t : Time)
    (hp : ∀ y, ContDiff ℝ (n - 1 : ℕ) (fun u => p t u y)) :
    HasStrictConfluentLimits s p t (collisionDensity s p t : Chamber n → Chamber n → ℝ) := by
  intro x y
  exact hpDensity_tendsto_at_collision hp x y
    (comap (Subtype.val : StrictChamber n → Chamber n) (𝓝 x)) Subtype.val
    tendsto_comap (Eventually.of_forall fun z => z.property)

/-- Finitely many separate derivative envelopes combine to one envelope,
retaining every polynomial target moment. -/
theorem localStrictEnvelope_of_separate_scalar_momentEnvelopes [NeZero n] (s : ℂ)
    (p : TransitionDensity) (t : Time)
    (hp : ∀ y, ContDiff ℝ (n - 1 : ℕ) (fun u => p t u y))
    (henv : ∀ k < n, ∀ a b : ℝ, ∃ G : ℝ → ℝ, (∀ y, 0 ≤ G y) ∧
      (∀ m : ℕ, Integrable (fun y => (1 + |y|) ^ m * G y) (volume : Measure ℝ)) ∧
      ∀ u ∈ Icc a b, ∀ y, ‖iteratedDeriv k (fun v => p t v y) u‖ ≤ G y) :
    HasLocalStrictEnvelope s p t n := by
  classical
  apply localStrictEnvelope_of_scalar_momentEnvelopes s p t hp
  intro a b
  choose G hG hM hD using fun i : Fin n => henv i.val i.isLt a b
  refine ⟨fun y => ∑ i : Fin n, G i y, ?_, ?_, ?_⟩
  · intro y
    exact Finset.sum_nonneg fun i _ => hG i y
  · intro m
    have hh := integrable_finsetSum Finset.univ (fun (i : Fin n) _ => hM i m)
    simpa only [Finset.mul_sum] using hh
  · intro k hk u hu y
    exact (hD ⟨k, hk⟩ u hu y).trans
      (Finset.single_le_sum (fun i _ => hG i y) (Finset.mem_univ (⟨k, hk⟩ : Fin n)))

/-- Canonical closed-chamber fixed-time continuity from scalar start smoothness
and separate finite-order envelopes. The density is the concrete collision
formula, so neither a confluent extension nor its normalization is assumed. -/
theorem continuous_kernelAction_of_scalar_momentEnvelopes [NeZero n]
    {s : ℂ} {p : TransitionDensity} (P : MarkovSemigroup (Chamber n))
    (hP : HasHPInteriorDensity s p P) (hreal : RealizesHPSDE.{v} s n P)
    (t : Time) (ht : 0 < t)
    (hpjoint : Continuous (fun z : ℝ × ℝ => p t z.1 z.2))
    (hp : ∀ y, ContDiff ℝ (n - 1 : ℕ) (fun u => p t u y))
    (henv : ∀ k < n, ∀ a b : ℝ, ∃ G : ℝ → ℝ, (∀ y, 0 ≤ G y) ∧
      (∀ m : ℕ, Integrable (fun y => (1 + |y|) ^ m * G y) (volume : Measure ℝ)) ∧
      ∀ u ∈ Icc a b, ∀ y, ‖iteratedDeriv k (fun w => p t w y) u‖ ≤ G y)
    (g : Chamber n →ᵇ ℝ) : Continuous (kernelAction (P.kernel t) g) :=
  continuous_kernelAction_via_determinant P hP hreal t ht hpjoint (collisionDensity s p t)
    (collisionDensity_hasStrictConfluentLimits s p t hp)
    (localStrictEnvelope_of_separate_scalar_momentEnvelopes s p t hp henv) g

/-- The determinant route to Lemma 4.3, with exact scalar regularity inputs.
The time-zero and escape parts are supplied by the existing realized-SDE
estimates; positive-time continuity is proved by confluence and Scheffé. -/
theorem isFeller_of_scalar_momentEnvelopes (hn : 0 < n)
    {s : ℂ} {p : TransitionDensity} (P : MarkovSemigroup (Chamber n))
    (hP : HasHPInteriorDensity s p P) (hreal : RealizesHPSDE.{v} s n P)
    (hpjoint : ∀ t : Time, 0 < t → Continuous (fun z : ℝ × ℝ => p t z.1 z.2))
    (hp : ∀ t : Time, 0 < t → ∀ y, ContDiff ℝ (n - 1 : ℕ) (fun u => p t u y))
    (henv : ∀ t : Time, 0 < t → ∀ k < n, ∀ a b : ℝ,
      ∃ G : ℝ → ℝ, (∀ y, 0 ≤ G y) ∧
        (∀ m : ℕ, Integrable (fun y => (1 + |y|) ^ m * G y) (volume : Measure ℝ)) ∧
        ∀ u ∈ Icc a b, ∀ y, ‖iteratedDeriv k (fun w => p t w y) u‖ ≤ G y) :
    IsFeller P := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  apply isFeller_of_realizes_and_fixedTime_continuity hn hreal
  intro t ht f
  exact continuous_kernelAction_of_scalar_momentEnvelopes P hP hreal t ht
    (hpjoint t ht) (hp t ht) (henv t ht) f.toBCF

end HuaPickrell.DeterminantExtension
