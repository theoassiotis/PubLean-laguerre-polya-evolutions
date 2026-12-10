module

public import InterlacingDiffusions.Stochastic.CompactExitScaleLyapunovData
public import InterlacingDiffusions.Stochastic.CompactExitDynkinPrefix
public import InterlacingDiffusions.Analysis.ScalarDiffusionEndpoint
import Mathlib.Tactic

/-! Actual stopped Lyapunov means and Fatou's endpoint nonexplosion bound. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Uniform bounded means of genuine nonnegative random variables rule out
pointwise divergence to infinity on an event of positive probability. -/
theorem ae_not_tendsto_atTop_of_nonnegative_bounded_means
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Integrable (Z n) P)
    (hpos : ∀ n, 0 ≤ᵐ[P] Z n) (K : ℝ) (hK : ∀ n, (∫ ω, Z n ω ∂P) ≤ K) :
    ∀ᵐ ω ∂P, ¬Tendsto (fun n => Z n ω) atTop atTop := by
  have hm (n) := (hZ n).aemeasurable.ennreal_ofReal
  have hb : (∫⁻ ω, liminf (fun n => ENNReal.ofReal (Z n ω)) atTop ∂P) ≤ ENNReal.ofReal K := by
    apply (lintegral_liminf_le' hm).trans
    refine liminf_le_of_frequently_le ?_ ⟨0,Eventually.of_forall (fun _ => bot_le)⟩
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ n) (hpos n)]
    exact ENNReal.ofReal_le_ofReal (hK n)
  have hfin := ae_lt_top' (AEMeasurable.liminf hm) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  filter_upwards [hfin] with ω hh hdiv
  have ht : liminf (fun n => ENNReal.ofReal (Z n ω)) atTop = ⊤ := by
    simpa only [Function.comp_apply] using! (ENNReal.tendsto_ofReal_atTop.comp hdiv).liminf_eq
  rw [ht] at hh
  exact (lt_irrefl ⊤) hh

namespace ScalarInteriorFamily
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- Actual bounded physical-horizon test values, with the original cutoff
retained whenever it precedes the observation horizon. -/
def lyapunovStoppedTest (g : ℝ → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  g ((F.prefix_data n).path (min (min T (scalarInteriorHorizon n)) (F.clock n ω)) ω)

/-- The actual source-local Dynkin theorem gives a uniform finite-time
Lyapunov mean, using a generator bound alone on the physical state domain. -/
theorem lyapunovStoppedTest_mean (R : ScalarDiffusionRegularOn a b I)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g I) (C : ℝ≥0)
    (hC : ∀ z ∈ I, ‖scalarDiffusionGenerator a b g z‖ ≤ (C : ℝ))
    (T : ℝ≥0) (n : ℕ) :
    Integrable (F.lyapunovStoppedTest g T n) P ∧
      (∫ ω, F.lyapunovStoppedTest g T n ω ∂P) ≤ g x+(C : ℝ)*(T : ℝ) := by
  have hd := (F.prefix_data n).prefix_dynkin_local (F.noise_cap n) (F.noise_bound n)
    (scalarInteriorHorizon_pos n) (E.lower_initial n) (E.upper_initial n)
    (fun z hz => (R.positive z (E.inside n hz)).le) R.isOpen g hg (E.inside n)
    (min T (scalarInteriorHorizon n)) (min_le_right _ _)
  let J : Ω → ℝ := fun ω => ∫ r in Ioc (0 : ℝ)
    (min (min T (scalarInteriorHorizon n)) (F.clock n ω) : ℝ),
    scalarDiffusionGenerator a b g ((F.prefix_data n).path r.toNNReal ω)
  have hJ (ω : Ω) : J ω ≤ (C : ℝ)*(T : ℝ) := by
    have hh := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioc (0 : ℝ) (min (min T (scalarInteriorHorizon n)) (F.clock n ω) : ℝ))
      (f := fun r : ℝ => scalarDiffusionGenerator a b g ((F.prefix_data n).path r.toNNReal ω))
      (by simp [Real.volume_Ioc]) (fun r hr => hC _ (E.inside n
        ((F.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n) (E.lower_initial n) (E.upper_initial n) ω
          ((show r.toNNReal ≤ min (min T (scalarInteriorHorizon n)) (F.clock n ω) from
            Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _)))))
    have hh' : ‖J ω‖ ≤ (C : ℝ)*(min (min T (scalarInteriorHorizon n)) (F.clock n ω) : ℝ) := by
      have hnn : 0 ≤ min (min (T : ℝ) (scalarInteriorHorizon n : ℝ)) (F.clock n ω : ℝ) :=
        le_min (le_min T.coe_nonneg (scalarInteriorHorizon n).coe_nonneg) (F.clock n ω).coe_nonneg
      simpa only [J,measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hnn] using! hh
    rw [Real.norm_eq_abs] at hh'
    exact (le_abs_self _).trans (hh'.trans (mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr ((min_le_left _ _).trans (min_le_left _ _))) C.coe_nonneg))
  have hm := integral_mono hd.2.1 (integrable_const ((C : ℝ)*(T : ℝ))) hJ
  have he := hd.2.2
  have hi : Integrable (F.lyapunovStoppedTest g T n) P := hd.1
  change (∫ ω, F.lyapunovStoppedTest g T n ω ∂P)-g x = ∫ ω, J ω ∂P at he
  refine ⟨hi,?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using (show
    (∫ ω, F.lyapunovStoppedTest g T n ω ∂P) ≤ g x+(C : ℝ)*(T : ℝ) by
      have hh : (∫ ω, J ω ∂P) ≤ (C : ℝ)*(T : ℝ) := by simpa using! hm
      linarith only [he,hh])

/-- Source-local nonnegative Lyapunov functions with bounded generator
cannot diverge along actual stopped compact exits at bounded physical times. -/
theorem lyapunovStoppedTest_not_diverge (R : ScalarDiffusionRegularOn a b I)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g I) (hpos : ∀ z ∈ I, 0 ≤ g z)
    (C : ℝ≥0) (hC : ∀ z ∈ I, ‖scalarDiffusionGenerator a b g z‖ ≤ (C : ℝ)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ¬Tendsto (fun n => F.lyapunovStoppedTest g T n ω) atTop atTop := by
  exact ae_not_tendsto_atTop_of_nonnegative_bounded_means _
    (fun n => (F.lyapunovStoppedTest_mean R g hg C hC T n).1)
    (fun n => Eventually.of_forall fun ω => hpos _ (E.inside n
      ((F.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n) (E.lower_initial n) (E.upper_initial n) ω
        (min_le_right _ _))))
    (g x+(C : ℝ)*(T : ℝ)) (fun n => (F.lyapunovStoppedTest_mean R g hg C hC T n).2)

end ScalarInteriorFamily
end InterlacingDiffusions.Stochastic
