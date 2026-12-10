module

public import HuaPickrell.ShiftedBasis
public import HuaPickrell.ScalarGaugeEulerStep
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! Finite Euler likelihoods driven by the original Brownian filtration. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace HuaPickrell.ScalarGaugeEuler

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The actual variance-`2h` increment on a supplied scalar Brownian basis. -/
noncomputable def brownianNoise (D : BrownianBasis 1 Ω μ) (r h : Time) (ω : Ω) : ℝ :=
  Real.sqrt 2 * (D.B 0 (r + h) ω - D.B 0 r ω)

omit [IsProbabilityMeasure μ] in
lemma measurable_brownianNoise (D : BrownianBasis 1 Ω μ) (r h : Time) :
    Measurable (brownianNoise D r h) :=
  measurable_const.mul (((D.adapted 0 (r + h)).mono (D.filtration.le _)).measurable.sub
    ((D.adapted 0 r).mono (D.filtration.le _)).measurable)

omit [IsProbabilityMeasure μ] in
lemma brownianNoise_hasLaw (D : BrownianBasis 1 Ω μ) (r h : Time) :
    HasLaw (brownianNoise D r h) (gaussianReal 0 (2 * h)) μ := by
  have hn := gaussianReal_const_mul (((D.shift r).brownian 0).hasLaw_eval h) (Real.sqrt 2)
  have hv : (NNReal.mk (Real.sqrt 2 ^ 2) (sq_nonneg _) : ℝ≥0) = 2 := by
    apply NNReal.eq
    exact Real.sq_sqrt (by norm_num)
  unfold brownianNoise
  simpa only [hv, mul_zero, BrownianBasis.shift] using hn

omit [IsProbabilityMeasure μ] in
/-- An adapted prefix statistic is independent of the next scaled increment,
using the full supplied filtration. -/
lemma past_indep_brownianNoise (D : BrownianBasis 1 Ω μ) (r h : Time)
    {S : Type*} [MeasurableSpace S] (Z : Ω → S) (hZ : Measurable[D.filtration r] Z) :
    IndepFun Z (brownianNoise D r h) μ := by
  have hi : IndepFun (fun ω => D.B 0 (r + h) ω - D.B 0 r ω) Z μ :=
    indep_of_indep_of_le_right (D.coordinateIncrementIndependent 0 r (r + h)
      (le_add_of_nonneg_right (bot_le : (0 : Time) ≤ h))) hZ.comap_le
  exact (hi.comp (measurable_const.mul measurable_id) measurable_id).symm

/-- Joint law of an arbitrary adapted prefix state/weight and the next noise. -/
lemma past_noise_jointLaw (D : BrownianBasis 1 Ω μ) (r h : Time)
    {S : Type*} [MeasurableSpace S] (Z : Ω → S) (hZ : Measurable[D.filtration r] Z) :
    μ.map (fun ω => (Z ω, brownianNoise D r h ω)) =
      (μ.map Z).prod (gaussianReal 0 (2 * h)) := by
  have hZm : Measurable Z := hZ.mono (D.filtration.le _) le_rfl
  have hj := (past_indep_brownianNoise D r h Z hZ).map_prod_eq_prod_map_map
    hZm.aemeasurable (measurable_brownianNoise D r h).aemeasurable
  rw [(brownianNoise_hasLaw D r h).map_eq] at hj
  exact hj

/-- Exact one-step Fubini identity without introducing conditional probabilities. -/
lemma lintegral_past_noise (D : BrownianBasis 1 Ω μ) (r h : Time)
    {S : Type*} [MeasurableSpace S] (Z : Ω → S) (hZ : Measurable[D.filtration r] Z)
    (G : S × ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, G (Z ω, brownianNoise D r h ω) ∂μ) =
      ∫⁻ ω, ∫⁻ z, G (Z ω, z) ∂gaussianReal 0 (2 * h) ∂μ := by
  have hZm : Measurable Z := hZ.mono (D.filtration.le _) le_rfl
  rw [← lintegral_map hG (hZm.prodMk (measurable_brownianNoise D r h)),
    past_noise_jointLaw D r h Z hZ, lintegral_prod _ hG.aemeasurable]
  exact lintegral_map hG.lintegral_prod_right' hZm

lemma grid_succ (h : Time) (k : ℕ) : ((k + 1 : ℕ) : Time) * h = (k : Time) * h + h := by
  push_cast
  ring

noncomputable def freeWalk (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  x + Real.sqrt 2 * (D.B 0 ((k : Time) * h) ω - D.B 0 0 ω)

omit [IsProbabilityMeasure μ] in
@[simp] lemma freeWalk_zero (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ) (ω : Ω) :
    freeWalk D h x 0 ω = x := by simp [freeWalk]

omit [IsProbabilityMeasure μ] in
lemma freeWalk_succ (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ) (k : ℕ) (ω : Ω) :
    freeWalk D h x (k + 1) ω = freeWalk D h x k ω + brownianNoise D ((k : Time) * h) h ω := by
  simp only [freeWalk, brownianNoise, grid_succ]
  ring

noncomputable def scalarEuler (β : ℝ → ℝ) (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => x
  | k + 1 => fun ω => scalarEuler β D h x k ω + (h : ℝ) * β (scalarEuler β D h x k ω) +
      brownianNoise D ((k : Time) * h) h ω

noncomputable def likelihoodChain (β : ℝ → ℝ) (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ) :
    ℕ → Ω → ℝ≥0∞
  | 0 => fun _ => 1
  | k + 1 => fun ω => likelihoodChain β D h x k ω * ENNReal.ofReal
      (stepLikelihood (β (freeWalk D h x k ω)) h (freeWalk D h x k ω) (freeWalk D h x (k + 1) ω))

omit [IsProbabilityMeasure μ] in
@[simp] lemma scalarEuler_zero (β : ℝ → ℝ) (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ) (ω : Ω) :
    scalarEuler β D h x 0 ω = x := rfl

omit [IsProbabilityMeasure μ] in
lemma scalarEuler_succ (β : ℝ → ℝ) (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ) (k : ℕ) (ω : Ω) :
    scalarEuler β D h x (k + 1) ω = scalarEuler β D h x k ω +
      (h : ℝ) * β (scalarEuler β D h x k ω) + brownianNoise D ((k : Time) * h) h ω := rfl

omit [IsProbabilityMeasure μ] in
@[simp] lemma likelihoodChain_zero (β : ℝ → ℝ) (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ) (ω : Ω) :
    likelihoodChain β D h x 0 ω = 1 := rfl

omit [IsProbabilityMeasure μ] in
lemma likelihoodChain_succ (β : ℝ → ℝ) (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ) (k : ℕ) (ω : Ω) :
    likelihoodChain β D h x (k + 1) ω = likelihoodChain β D h x k ω * ENNReal.ofReal
      (stepLikelihood (β (freeWalk D h x k ω)) h (freeWalk D h x k ω) (freeWalk D h x (k + 1) ω)) := rfl

omit [IsProbabilityMeasure μ] in
lemma measurable_noise_at (D : BrownianBasis 1 Ω μ) (r h : Time) :
    Measurable[D.filtration (r + h)] (brownianNoise D r h) :=
  measurable_const.mul ((D.adapted 0 (r + h)).measurable.sub
    ((D.adapted 0 r).measurable.mono (D.filtration.mono (le_add_of_nonneg_right bot_le)) le_rfl))

omit [IsProbabilityMeasure μ] in
lemma measurable_freeWalk_at (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ) (k : ℕ) :
    Measurable[D.filtration ((k : Time) * h)] (freeWalk D h x k) :=
  measurable_const.add (measurable_const.mul ((D.adapted 0 _).measurable.sub
    ((D.adapted 0 0).measurable.mono (D.filtration.mono bot_le) le_rfl)))

omit [IsProbabilityMeasure μ] in
lemma measurable_scalarEuler_at {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ) (k : ℕ) :
    Measurable[D.filtration ((k : Time) * h)] (scalarEuler β D h x k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hk : (k : Time) * h ≤ ((k + 1 : ℕ) : Time) * h := by rw [grid_succ]; exact le_add_of_nonneg_right bot_le
    have hp := ih.mono (D.filtration.mono hk) le_rfl
    have hn := measurable_noise_at D ((k : Time) * h) h
    rw [← grid_succ] at hn
    exact (hp.add (measurable_const.mul (hβ.comp hp))).add hn

omit [IsProbabilityMeasure μ] in
lemma measurable_likelihoodChain_at {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ) (k : ℕ) :
    Measurable[D.filtration ((k : Time) * h)] (likelihoodChain β D h x k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hk : (k : Time) * h ≤ ((k + 1 : ℕ) : Time) * h := by rw [grid_succ]; exact le_add_of_nonneg_right bot_le
    have hp := (measurable_freeWalk_at D h x k).mono (D.filtration.mono hk) le_rfl
    have hn := measurable_freeWalk_at D h x (k + 1)
    exact (ih.mono (D.filtration.mono hk) le_rfl).mul
      (((continuous_stepLikelihood h).measurable.comp ((hβ.comp hp).prodMk (hp.prodMk hn))).ennreal_ofReal)

noncomputable def backwardAction (β : ℝ → ℝ) (h : Time) (f : ℝ → ℝ≥0∞) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, f (a + (h : ℝ) * β a + z) ∂gaussianReal 0 (2 * h)

lemma measurable_backwardAction {β : ℝ → ℝ} (hβ : Measurable β) (h : Time)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (backwardAction β h f) := by
  exact (hf.comp ((measurable_fst.add (measurable_const.mul (hβ.comp measurable_fst))).add
    measurable_snd)).lintegral_prod_right'

lemma weighted_free_step {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (hh : 0 < h) (x : ℝ) (k : ℕ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, likelihoodChain β D h x (k + 1) ω * f (freeWalk D h x (k + 1) ω) ∂μ) =
      ∫⁻ ω, likelihoodChain β D h x k ω * backwardAction β h f (freeWalk D h x k ω) ∂μ := by
  let Z : Ω → ℝ × ℝ≥0∞ := fun ω => (freeWalk D h x k ω, likelihoodChain β D h x k ω)
  have hZ : Measurable[D.filtration ((k : Time) * h)] Z :=
    (measurable_freeWalk_at D h x k).prodMk (measurable_likelihoodChain_at hβ D h x k)
  let G : (ℝ × ℝ≥0∞) × ℝ → ℝ≥0∞ := fun q => q.1.2 *
    (ENNReal.ofReal (stepLikelihood (β q.1.1) h q.1.1 (q.1.1 + q.2)) * f (q.1.1 + q.2))
  have hG : Measurable G := by
    have ha : Measurable (fun q : (ℝ × ℝ≥0∞) × ℝ => q.1.1) := measurable_fst.fst
    have hz : Measurable (fun q : (ℝ × ℝ≥0∞) × ℝ => q.2) := measurable_snd
    exact measurable_fst.snd.mul ((((continuous_stepLikelihood h).measurable.comp
      ((hβ.comp ha).prodMk (ha.prodMk (ha.add hz)))).ennreal_ofReal).mul (hf.comp (ha.add hz)))
  calc
    _ = ∫⁻ ω, G (Z ω, brownianNoise D ((k : Time) * h) h ω) ∂μ := by
      apply lintegral_congr
      intro ω
      simp only [G, Z, likelihoodChain_succ, freeWalk_succ, mul_assoc]
    _ = ∫⁻ ω, ∫⁻ z, G (Z ω, z) ∂gaussianReal 0 (2 * h) ∂μ :=
      lintegral_past_noise D _ h Z hZ G hG
    _ = _ := by
      apply lintegral_congr
      intro ω
      dsimp only [G, Z]
      let a := freeWalk D h x k ω
      have hinner : Measurable (fun z : ℝ => ENNReal.ofReal (stepLikelihood (β a) h a (a + z)) * f (a + z)) :=
        (((continuous_stepLikelihood_fixed _ h _).measurable.comp
          (measurable_const.add measurable_id)).ennreal_ofReal).mul
            (hf.comp (measurable_const.add measurable_id))
      rw [lintegral_const_mul (f := fun z : ℝ =>
        ENNReal.ofReal (stepLikelihood (β a) h a (a + z)) * f (a + z)) _ hinner,
        lintegral_centered_stepLikelihood_mul _ h hh _ f hf]
      rfl

lemma scalarEuler_step {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ) (k : ℕ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (scalarEuler β D h x (k + 1) ω) ∂μ) =
      ∫⁻ ω, backwardAction β h f (scalarEuler β D h x k ω) ∂μ := by
  have hG : Measurable (fun q : ℝ × ℝ => f (q.1 + (h : ℝ) * β q.1 + q.2)) :=
    hf.comp ((measurable_fst.add (measurable_const.mul (hβ.comp measurable_fst))).add measurable_snd)
  exact lintegral_past_noise D _ h (scalarEuler β D h x k)
    (measurable_scalarEuler_at hβ D h x k) _ hG

/-- Exact finite-chain Gaussian tilt on the actual supplied Brownian basis. -/
theorem likelihoodChain_terminal_law {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (hh : 0 < h) (x : ℝ) (m : ℕ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, likelihoodChain β D h x m ω * f (freeWalk D h x m ω) ∂μ) =
      ∫⁻ ω, f (scalarEuler β D h x m ω) ∂μ := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [weighted_free_step hβ D h hh x m f hf,
      ih (backwardAction β h f) (measurable_backwardAction hβ h hf)]
    exact (scalarEuler_step hβ D h x m f hf).symm

/-- The finite likelihood is normalized, proved from its terminal law. -/
theorem lintegral_likelihoodChain {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (hh : 0 < h) (x : ℝ) (m : ℕ) :
    (∫⁻ ω, likelihoodChain β D h x m ω ∂μ) = 1 := by
  simpa using likelihoodChain_terminal_law hβ D h hh x m (fun _ => 1) measurable_const

/-- Exact conditional squared-moment recursion on the original basis. -/
lemma likelihoodChain_sq_step {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (hh : 0 < h) (x : ℝ) (k : ℕ) :
    (∫⁻ ω, likelihoodChain β D h x (k + 1) ω ^ 2 ∂μ) =
      ∫⁻ ω, likelihoodChain β D h x k ω ^ 2 *
        ENNReal.ofReal (Real.exp ((h : ℝ) * β (freeWalk D h x k ω) ^ 2 / 2)) ∂μ := by
  let Z : Ω → ℝ × ℝ≥0∞ := fun ω => (freeWalk D h x k ω, likelihoodChain β D h x k ω)
  have hZ : Measurable[D.filtration ((k : Time) * h)] Z :=
    (measurable_freeWalk_at D h x k).prodMk (measurable_likelihoodChain_at hβ D h x k)
  let G : (ℝ × ℝ≥0∞) × ℝ → ℝ≥0∞ := fun q => q.1.2 ^ 2 *
    ENNReal.ofReal (stepLikelihood (β q.1.1) h q.1.1 (q.1.1 + q.2)) ^ 2
  have hG : Measurable G := by
    have ha : Measurable (fun q : (ℝ × ℝ≥0∞) × ℝ => q.1.1) := measurable_fst.fst
    have hz : Measurable (fun q : (ℝ × ℝ≥0∞) × ℝ => q.2) := measurable_snd
    exact measurable_fst.snd.pow_const 2 |>.mul
      ((((continuous_stepLikelihood h).measurable.comp
        ((hβ.comp ha).prodMk (ha.prodMk (ha.add hz)))).ennreal_ofReal).pow_const 2)
  calc
    _ = ∫⁻ ω, G (Z ω, brownianNoise D ((k : Time) * h) h ω) ∂μ := by
      apply lintegral_congr
      intro ω
      simp only [G, Z, likelihoodChain_succ, freeWalk_succ, mul_pow]
    _ = ∫⁻ ω, ∫⁻ z, G (Z ω, z) ∂gaussianReal 0 (2 * h) ∂μ :=
      lintegral_past_noise D _ h Z hZ G hG
    _ = _ := by
      apply lintegral_congr
      intro ω
      dsimp only [G, Z]
      let a := freeWalk D h x k ω
      have hinner : Measurable (fun z : ℝ => ENNReal.ofReal (stepLikelihood (β a) h a (a + z)) ^ 2) :=
        (((continuous_stepLikelihood_fixed _ h _).measurable.comp
          (measurable_const.add measurable_id)).ennreal_ofReal).pow_const 2
      rw [lintegral_const_mul (f := fun z : ℝ =>
        ENNReal.ofReal (stepLikelihood (β a) h a (a + z)) ^ 2) _ hinner,
        lintegral_centered_stepLikelihood_sq _ h hh _]

/-- Uniform finite-chain L² bound. The exact variance convention is `2h`. -/
theorem lintegral_likelihoodChain_sq_le {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (hh : 0 < h) (x : ℝ)
    {B : ℝ} (hbound : ∀ a, |β a| ≤ B) (m : ℕ) :
    (∫⁻ ω, likelihoodChain β D h x m ω ^ 2 ∂μ) ≤
      ENNReal.ofReal (Real.exp ((m : ℝ) * (h : ℝ) * B ^ 2 / 2)) := by
  let C := ENNReal.ofReal (Real.exp ((h : ℝ) * B ^ 2 / 2))
  have hB : 0 ≤ B := (abs_nonneg (β 0)).trans (hbound 0)
  have hstep (a : ℝ) : ENNReal.ofReal (Real.exp ((h : ℝ) * β a ^ 2 / 2)) ≤ C := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ h.coe_nonneg
    have hs := (sq_le_sq₀ (abs_nonneg (β a)) hB).mpr (hbound a)
    simpa only [sq_abs] using hs
  have hpow (k : ℕ) : (∫⁻ ω, likelihoodChain β D h x k ω ^ 2 ∂μ) ≤ C ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [likelihoodChain_sq_step hβ D h hh x k]
      calc
        _ ≤ ∫⁻ ω, likelihoodChain β D h x k ω ^ 2 * C ∂μ :=
          lintegral_mono fun ω => by gcongr; exact hstep _
        _ = (∫⁻ ω, likelihoodChain β D h x k ω ^ 2 ∂μ) * C := by
          exact lintegral_mul_const C
            (((measurable_likelihoodChain_at hβ D h x k).mono (D.filtration.le _) le_rfl).pow_const 2)
        _ ≤ C ^ k * C := by gcongr
        _ = C ^ (k + 1) := (pow_succ C k).symm
  apply (hpow m).trans_eq
  dsimp only [C]
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2
  ring

omit [IsProbabilityMeasure μ] in
lemma likelihoodChain_lt_top (β : ℝ → ℝ) (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ)
    (m : ℕ) (ω : Ω) : likelihoodChain β D h x m ω < ∞ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [likelihoodChain_succ]
    exact ENNReal.mul_lt_top ih ENNReal.ofReal_lt_top

noncomputable def realLikelihoodChain (β : ℝ → ℝ) (D : BrownianBasis 1 Ω μ) (h : Time)
    (x : ℝ) (m : ℕ) (ω : Ω) : ℝ := (likelihoodChain β D h x m ω).toReal

omit [IsProbabilityMeasure μ] in
@[simp] lemma realLikelihoodChain_zero (β : ℝ → ℝ) (D : BrownianBasis 1 Ω μ) (h : Time) (x : ℝ) (ω : Ω) :
    realLikelihoodChain β D h x 0 ω = 1 := by simp [realLikelihoodChain]

omit [IsProbabilityMeasure μ] in
lemma realLikelihoodChain_succ (β : ℝ → ℝ) (D : BrownianBasis 1 Ω μ) (h : Time)
    (x : ℝ) (m : ℕ) (ω : Ω) :
    realLikelihoodChain β D h x (m + 1) ω = realLikelihoodChain β D h x m ω *
      stepLikelihood (β (freeWalk D h x m ω)) h (freeWalk D h x m ω) (freeWalk D h x (m + 1) ω) := by
  rw [realLikelihoodChain, likelihoodChain_succ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (stepLikelihood_pos _ _ _ _).le]
  rfl

omit [IsProbabilityMeasure μ] in
lemma realLikelihoodChain_prod (β : ℝ → ℝ) (D : BrownianBasis 1 Ω μ) (h : Time)
    (x : ℝ) (m : ℕ) (ω : Ω) : realLikelihoodChain β D h x m ω =
      ∏ j ∈ Finset.range m, stepLikelihood (β (freeWalk D h x j ω)) h
        (freeWalk D h x j ω) (freeWalk D h x (j + 1) ω) := by
  induction m with
  | zero => simp
  | succ m ih => rw [realLikelihoodChain_succ, Finset.prod_range_succ, ih]

/-- Actual equality of the tilted and drifted finite-chain endpoint measures. -/
theorem likelihoodChain_tilted_terminal_map {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (hh : 0 < h) (x : ℝ) (m : ℕ) :
    (μ.withDensity (likelihoodChain β D h x m)).map (freeWalk D h x m) =
      μ.map (scalarEuler β D h x m) := by
  have hFree := (measurable_freeWalk_at D h x m).mono (D.filtration.le _) le_rfl
  have hEuler := (measurable_scalarEuler_at hβ D h x m).mono (D.filtration.le _) le_rfl
  have hL := (measurable_likelihoodChain_at hβ D h x m).mono (D.filtration.le _) le_rfl
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hFree, lintegral_map hf hEuler]
  have hden := lintegral_withDensity_eq_lintegral_mul μ hL
    (g := fun ω => f (freeWalk D h x m ω)) (hf.comp hFree)
  exact hden.trans (likelihoodChain_terminal_law hβ D h hh x m f hf)

lemma integrable_realLikelihoodChain {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (hh : 0 < h) (x : ℝ) (m : ℕ) :
    Integrable (realLikelihoodChain β D h x m) μ := by
  apply integrable_toReal_of_lintegral_ne_top
    (((measurable_likelihoodChain_at hβ D h x m).mono (D.filtration.le _) le_rfl).aemeasurable)
  rw [lintegral_likelihoodChain hβ D h hh x m]
  exact ENNReal.one_ne_top

lemma integral_realLikelihoodChain {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (hh : 0 < h) (x : ℝ) (m : ℕ) :
    (∫ ω, realLikelihoodChain β D h x m ω ∂μ) = 1 := by
  change (∫ ω, (likelihoodChain β D h x m ω).toReal ∂μ) = 1
  rw [integral_toReal
    (((measurable_likelihoodChain_at hβ D h x m).mono (D.filtration.le _) le_rfl).aemeasurable)
      (Eventually.of_forall (likelihoodChain_lt_top β D h x m)),
    lintegral_likelihoodChain hβ D h hh x m, ENNReal.toReal_one]

/-- Real signed payoff identity, obtained from equality of actual endpoint
measures. In particular it applies to every bounded continuous test. -/
theorem integral_realLikelihoodChain_terminal {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (hh : 0 < h) (x : ℝ) (m : ℕ)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ ω, realLikelihoodChain β D h x m ω * f (freeWalk D h x m ω) ∂μ) =
      ∫ ω, f (scalarEuler β D h x m ω) ∂μ := by
  have hFree := (measurable_freeWalk_at D h x m).mono (D.filtration.le _) le_rfl
  have hEuler := (measurable_scalarEuler_at hβ D h x m).mono (D.filtration.le _) le_rfl
  have hL := (measurable_likelihoodChain_at hβ D h x m).mono (D.filtration.le _) le_rfl
  calc
    _ = ∫ ω, f (freeWalk D h x m ω) ∂μ.withDensity (likelihoodChain β D h x m) := by
      simpa only [realLikelihoodChain, smul_eq_mul] using
        (integral_withDensity_eq_integral_toReal_smul hL
          (Eventually.of_forall (likelihoodChain_lt_top β D h x m))
          (fun ω => f (freeWalk D h x m ω))).symm
    _ = ∫ a, f a ∂(μ.withDensity (likelihoodChain β D h x m)).map (freeWalk D h x m) :=
      (integral_map hFree.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ a, f a ∂μ.map (scalarEuler β D h x m) := by
      rw [likelihoodChain_tilted_terminal_map hβ D h hh x m]
    _ = _ := integral_map hEuler.aemeasurable hf.aestronglyMeasurable

lemma integrable_realLikelihoodChain_mul_payoff {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (hh : 0 < h) (x : ℝ) (m : ℕ)
    (f : ℝ → ℝ) (hf : Continuous f) {C : ℝ} (hC : ∀ a, |f a| ≤ C) :
    Integrable (fun ω => realLikelihoodChain β D h x m ω * f (freeWalk D h x m ω)) μ := by
  have hm := (measurable_freeWalk_at D h x m).mono (D.filtration.le _) le_rfl
  exact (integrable_realLikelihoodChain hβ D h hh x m).mul_bdd
    (hf.measurable.comp hm).aestronglyMeasurable (Eventually.of_forall fun ω => hC _)

omit [IsProbabilityMeasure μ] in
lemma realLikelihoodChain_nonneg (β : ℝ → ℝ) (D : BrownianBasis 1 Ω μ) (h : Time)
    (x : ℝ) (m : ℕ) (ω : Ω) : 0 ≤ realLikelihoodChain β D h x m ω := ENNReal.toReal_nonneg

omit [IsProbabilityMeasure μ] in
lemma ofReal_realLikelihoodChain (β : ℝ → ℝ) (D : BrownianBasis 1 Ω μ) (h : Time)
    (x : ℝ) (m : ℕ) (ω : Ω) :
    ENNReal.ofReal (realLikelihoodChain β D h x m ω) = likelihoodChain β D h x m ω :=
  ENNReal.ofReal_toReal (likelihoodChain_lt_top β D h x m ω).ne

omit [IsProbabilityMeasure μ] in
lemma ofReal_realLikelihoodChain_sq (β : ℝ → ℝ) (D : BrownianBasis 1 Ω μ) (h : Time)
    (x : ℝ) (m : ℕ) (ω : Ω) :
    ENNReal.ofReal (realLikelihoodChain β D h x m ω ^ 2) = likelihoodChain β D h x m ω ^ 2 := by
  rw [ENNReal.ofReal_pow (realLikelihoodChain_nonneg β D h x m ω), ofReal_realLikelihoodChain]

/-- The real product likelihood has the same actual finite L² moment bound. -/
theorem integral_realLikelihoodChain_sq_le {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (hh : 0 < h) (x : ℝ)
    {B : ℝ} (hbound : ∀ a, |β a| ≤ B) (m : ℕ) :
    Integrable (fun ω => realLikelihoodChain β D h x m ω ^ 2) μ ∧
      (∫ ω, realLikelihoodChain β D h x m ω ^ 2 ∂μ) ≤
        Real.exp ((m : ℝ) * (h : ℝ) * B ^ 2 / 2) := by
  have hm : Measurable (fun ω => realLikelihoodChain β D h x m ω ^ 2) :=
    (((measurable_likelihoodChain_at hβ D h x m).mono (D.filtration.le _) le_rfl).ennreal_toReal).pow_const 2
  have hnonneg : 0 ≤ᵐ[μ] (fun ω => realLikelihoodChain β D h x m ω ^ 2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  have hle : (∫⁻ ω, ENNReal.ofReal (realLikelihoodChain β D h x m ω ^ 2) ∂μ) ≤
      ENNReal.ofReal (Real.exp ((m : ℝ) * (h : ℝ) * B ^ 2 / 2)) := by
    simp_rw [ofReal_realLikelihoodChain_sq]
    exact lintegral_likelihoodChain_sq_le hβ D h hh x hbound m
  have hInt := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hnonneg).mp
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hInt, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp
  rw [ofReal_integral_eq_lintegral_ofReal hInt hnonneg]
  exact hle

/-- Horizon form of the L² estimate, uniform over finite meshes below `T`. -/
theorem lintegral_likelihoodChain_sq_le_horizon {β : ℝ → ℝ} (hβ : Measurable β)
    (D : BrownianBasis 1 Ω μ) (h : Time) (hh : 0 < h) (x : ℝ)
    {B : ℝ} (hbound : ∀ a, |β a| ≤ B) (m : ℕ) {T : ℝ}
    (hmesh : (m : ℝ) * (h : ℝ) ≤ T) :
    (∫⁻ ω, likelihoodChain β D h x m ω ^ 2 ∂μ) ≤ ENNReal.ofReal (Real.exp (T * B ^ 2 / 2)) := by
  apply (lintegral_likelihoodChain_sq_le hβ D h hh x hbound m).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmesh (sq_nonneg B)) (by norm_num)

end HuaPickrell.ScalarGaugeEuler
