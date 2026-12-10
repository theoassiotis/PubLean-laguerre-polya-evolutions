module

public import HuaPickrell.ScalarGaugeEulerChain
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! Finite-grid likelihoods for coupled vector additive Euler chains. These
are finite-dimensional Gaussian changes of measure, not a Girsanov assertion. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace HuaPickrell.VectorEulerTilt
open ScalarGaugeEuler
set_option backward.isDefEq.respectTransparency false

abbrev Row (n : ℕ) := Fin n → ℝ

/-- Nonnegative finite-product Fubini, obtained from the actual integrable
real product rather than postulated as a density factorization. -/
lemma lintegral_ofReal_product {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (ν i)] (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) (ν i)) (hnonneg : ∀ i y, 0 ≤ f i y) :
    (∫⁻ z : Row n, ∏ i, ENNReal.ofReal (f i (z i)) ∂Measure.pi ν) =
      ∏ i, ∫⁻ y, ENNReal.ofReal (f i y) ∂ν i := by
  have hprod : Integrable (fun z : Row n => ∏ i, f i (z i)) (Measure.pi ν) :=
    Integrable.fintype_prod hf
  have hpoint (z : Row n) : ENNReal.ofReal (∏ i, f i (z i)) =
      ∏ i, ENNReal.ofReal (f i (z i)) :=
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hnonneg i (z i))
  simp_rw [← hpoint]
  rw [← ofReal_integral_eq_lintegral_ofReal hprod
    (Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => hnonneg i (z i)),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hnonneg i))]
  apply Finset.prod_congr rfl
  intro i _
  exact ofReal_integral_eq_lintegral_ofReal (hf i) (Eventually.of_forall (hnonneg i))

noncomputable def gaussianNoise (n : ℕ) (h : Time) : Measure (Row n) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 (2 * h)

instance gaussianNoise_probability (n : ℕ) (h : Time) : IsProbabilityMeasure (gaussianNoise n h) := by
  unfold gaussianNoise
  infer_instance

noncomputable def vectorLikelihood {n : ℕ} (d : Row n) (h : Time) (z : Row n) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (stepLikelihood (d i) h 0 (z i))

lemma measurable_vectorLikelihood {n : ℕ} (d : Row n) (h : Time) : Measurable (vectorLikelihood d h) := by
  apply Finset.measurable_prod
  intro i _
  exact ((continuous_stepLikelihood_fixed (d i) h 0).measurable.comp (measurable_pi_apply i)).ennreal_ofReal

lemma integrable_stepLikelihood (b : ℝ) (h : Time) (hh : 0 < h) :
    Integrable (stepLikelihood b h 0) (gaussianReal 0 (2 * h)) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (continuous_stepLikelihood_fixed b h 0).aestronglyMeasurable
    (Eventually.of_forall fun y => (stepLikelihood_pos b h 0 y).le)).mp
  have hm := lintegral_stepLikelihood_mul b h hh 0 (fun _ => 1)
  simp only [mul_one, lintegral_const, measure_univ] at hm
  rw [hm]
  exact ENNReal.one_ne_top

/-- Exact product-Gaussian shifted law of the one-step likelihood. -/
theorem gaussianNoise_withDensity_vectorLikelihood {n : ℕ} (d : Row n) (h : Time) (hh : 0 < h) :
    (gaussianNoise n h).withDensity (vectorLikelihood d h) =
      Measure.pi (fun i : Fin n => gaussianReal ((h : ℝ) * d i) (2 * h)) := by
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ z in Set.univ.pi s, ∏ i, ENNReal.ofReal (stepLikelihood (d i) h 0 (z i))
    ∂Measure.pi fun _ : Fin n => gaussianReal 0 (2 * h)) = _
  rw [Measure.restrict_pi_pi]
  rw [lintegral_ofReal_product _ _
    (fun i => (integrable_stepLikelihood (d i) h hh).integrableOn)
    (fun i y => (stepLikelihood_pos (d i) h 0 y).le)]
  apply Finset.prod_congr rfl
  intro i _
  have hm := gaussianReal_withDensity_stepLikelihood (d i) h hh 0
  simp only [zero_add] at hm
  rw [← hm, withDensity_apply _ (hs i)]

/-- Translation of all independent centered Gaussian coordinates. -/
lemma gaussianNoise_map_shift {n : ℕ} (d : Row n) (h : Time) :
    (gaussianNoise n h).map (fun z : Row n => fun i => (h : ℝ) * d i + z i) =
      Measure.pi (fun i : Fin n => gaussianReal ((h : ℝ) * d i) (2 * h)) := by
  rw [gaussianNoise, Measure.pi_map_pi (fun i =>
    (show Measurable (fun z : ℝ => (h : ℝ) * d i + z) from measurable_const.add measurable_id).aemeasurable)]
  congr 1
  funext i
  simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := 2 * h) ((h : ℝ) * d i)

/-- One-step vector tilt, valid for arbitrary coupled measurable payoffs. -/
theorem lintegral_vectorLikelihood_mul {n : ℕ} (d : Row n) (h : Time) (hh : 0 < h)
    (f : Row n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, vectorLikelihood d h z * f z ∂gaussianNoise n h) =
      ∫⁻ z, f (fun i => (h : ℝ) * d i + z i) ∂gaussianNoise n h := by
  calc
    _ = ∫⁻ z, f z ∂(gaussianNoise n h).withDensity (vectorLikelihood d h) :=
      (lintegral_withDensity_eq_lintegral_mul _ (measurable_vectorLikelihood d h) hf).symm
    _ = _ := by
      rw [gaussianNoise_withDensity_vectorLikelihood d h hh, ← gaussianNoise_map_shift d h]
      exact lintegral_map hf (by fun_prop)

lemma integrable_stepLikelihood_sq (b : ℝ) (h : Time) (hh : 0 < h) :
    Integrable (fun y => stepLikelihood b h 0 y ^ 2) (gaussianReal 0 (2 * h)) := by
  have hm : AEStronglyMeasurable (fun y => stepLikelihood b h 0 y ^ 2) (gaussianReal 0 (2 * h)) :=
    ((continuous_stepLikelihood_fixed b h 0).pow 2).aestronglyMeasurable
  apply (lintegral_ofReal_ne_top_iff_integrable
    hm
    (Eventually.of_forall fun y => sq_nonneg _)).mp
  simp_rw [ENNReal.ofReal_pow (stepLikelihood_pos _ _ _ _).le]
  rw [lintegral_stepLikelihood_sq b h hh 0]
  exact ENNReal.ofReal_ne_top

/-- Exact one-step second moment, with all coordinates included. -/
theorem lintegral_vectorLikelihood_sq {n : ℕ} (d : Row n) (h : Time) (hh : 0 < h) :
    (∫⁻ z, vectorLikelihood d h z ^ 2 ∂gaussianNoise n h) =
      ENNReal.ofReal (Real.exp ((h : ℝ) * (∑ i, d i ^ 2) / 2)) := by
  have hpoint (z : Row n) : vectorLikelihood d h z ^ 2 =
      ∏ i, ENNReal.ofReal (stepLikelihood (d i) h 0 (z i) ^ 2) := by
    simp only [vectorLikelihood, Finset.prod_pow, ENNReal.ofReal_pow (stepLikelihood_pos _ _ _ _).le]
  simp_rw [hpoint]
  rw [gaussianNoise, lintegral_ofReal_product _ _
    (fun i => integrable_stepLikelihood_sq (d i) h hh) (fun i y => sq_nonneg _)]
  simp_rw [ENNReal.ofReal_pow (stepLikelihood_pos _ _ _ _).le, lintegral_stepLikelihood_sq _ h hh 0]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  simp only [Finset.mul_sum, Finset.sum_div]

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def vectorNoise (D : BrownianBasis n Ω μ) (r h : Time) (ω : Ω) : Row n :=
  fun i => Real.sqrt 2 * (D.B i (r + h) ω - D.B i r ω)

omit [IsProbabilityMeasure μ] in
lemma measurable_vectorNoise_at (D : BrownianBasis n Ω μ) (r h : Time) :
    Measurable[D.filtration (r + h)] (vectorNoise D r h) := by
  apply @Measurable.of_eval Ω (Fin n) (fun _ => ℝ) (D.filtration (r + h)) (fun _ => inferInstance)
  intro i
  exact measurable_const.mul ((D.adapted i (r + h)).measurable.sub
    ((D.adapted i r).measurable.mono (D.filtration.mono (le_add_of_nonneg_right bot_le)) le_rfl))

omit [IsProbabilityMeasure μ] in
lemma vectorNoise_coordinate_hasLaw (D : BrownianBasis n Ω μ) (r h : Time) (i : Fin n) :
    HasLaw (fun ω => vectorNoise D r h ω i) (gaussianReal 0 (2 * h)) μ := by
  have hn := gaussianReal_const_mul (((D.shift r).brownian i).hasLaw_eval h) (Real.sqrt 2)
  have hv : (NNReal.mk (Real.sqrt 2 ^ 2) (sq_nonneg _) : ℝ≥0) = 2 := by
    apply NNReal.eq
    exact Real.sq_sqrt (by norm_num)
  simpa only [hv, mul_zero, BrownianBasis.shift, vectorNoise] using hn

omit [IsProbabilityMeasure μ] in
lemma vectorNoise_hasLaw (D : BrownianBasis n Ω μ) (r h : Time) :
    HasLaw (vectorNoise D r h) (gaussianNoise n h) μ := by
  have hi := D.independentPaths.comp (fun _ f => Real.sqrt 2 * (f (r + h) - f r))
    (fun _ => measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  have hm := (measurable_vectorNoise_at D r h).mono (D.filtration.le _) le_rfl
  refine ⟨hm.aemeasurable, ?_⟩
  rw [hi.map_fun_eq_pi_map (fun i => (vectorNoise_coordinate_hasLaw D r h i).aemeasurable)]
  simp_rw [(vectorNoise_coordinate_hasLaw D r h _).map_eq]
  rfl

lemma lintegral_past_vectorNoise (D : BrownianBasis n Ω μ) (r h : Time)
    {S : Type*} [MeasurableSpace S] (Z : Ω → S) (hZ : Measurable[D.filtration r] Z)
    (G : S × Row n → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, G (Z ω, vectorNoise D r h ω) ∂μ) =
      ∫⁻ ω, ∫⁻ z, G (Z ω, z) ∂gaussianNoise n h ∂μ := by
  have hmZ := hZ.mono (D.filtration.le _) le_rfl
  have hmN := (measurable_vectorNoise_at D r h).mono (D.filtration.le _) le_rfl
  have hi : IndepFun (fun ω i => D.B i (r + h) ω - D.B i r ω) Z μ :=
    indep_of_indep_of_le_right (D.incrementIndependent r (r + h)
      (le_add_of_nonneg_right bot_le)) hZ.comap_le
  have hscale : Measurable (fun v : Row n => fun i => Real.sqrt 2 * v i) := by fun_prop
  have hpair := (hi.comp hscale measurable_id).symm.map_prod_eq_prod_map_map hmZ.aemeasurable hmN.aemeasurable
  rw [(vectorNoise_hasLaw D r h).map_eq] at hpair
  rw [← lintegral_map hG (hmZ.prodMk hmN), hpair, lintegral_prod _ hG.aemeasurable]
  exact lintegral_map hG.lintegral_prod_right' hmZ

/-- Reversed observation history; entries before the initial time repeat the
initial state. Thus one fixed measurable carrier records every finite grid. -/
abbrev History (n : ℕ) := ℕ → Row n

def record {n : ℕ} (q : History n × Row n) : History n
  | 0 => q.2
  | k + 1 => q.1 k

lemma measurable_record (n : ℕ) : Measurable (@record n) := by
  apply Measurable.of_eval
  intro k
  cases k with
  | zero => exact measurable_snd
  | succ k => exact measurable_fst.eval

noncomputable def historyStep {n : ℕ} (b : Row n → Row n) (h : Time)
    (q : History n × Row n) : History n :=
  record (q.1, q.1 0 + (h : ℝ) • b (q.1 0) + q.2)

lemma measurable_historyStep {n : ℕ} {b : Row n → Row n} (hb : Measurable b) (h : Time) :
    Measurable (historyStep b h) := by
  have hp : Measurable (fun q : History n × Row n => q.1 0) := measurable_fst.eval
  exact (measurable_record n).comp (measurable_fst.prodMk
    ((hp.add ((hb.comp hp).const_smul (h : ℝ))).add measurable_snd))

noncomputable def historyChain (b : Row n → Row n) (D : BrownianBasis n Ω μ) (h : Time)
    (x : Row n) : ℕ → Ω → History n
  | 0 => fun _ _ => x
  | k + 1 => fun ω => historyStep b h (historyChain b D h x k ω, vectorNoise D ((k : Time) * h) h ω)

noncomputable def chainLikelihood (b₀ b₁ : Row n → Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : Row n) : ℕ → Ω → ℝ≥0∞
  | 0 => fun _ => 1
  | k + 1 => fun ω => chainLikelihood b₀ b₁ D h x k ω * vectorLikelihood
      (b₁ (historyChain b₀ D h x k ω 0) - b₀ (historyChain b₀ D h x k ω 0)) h
      (vectorNoise D ((k : Time) * h) h ω)

lemma measurable_vectorLikelihood_joint (n : ℕ) (h : Time) :
    Measurable (fun q : Row n × Row n => vectorLikelihood q.1 h q.2) := by
  apply Finset.measurable_prod
  intro i _
  have hd : Measurable (fun q : Row n × Row n => q.1 i) := measurable_fst.eval
  have hz : Measurable (fun q : Row n × Row n => q.2 i) := measurable_snd.eval
  exact ((continuous_stepLikelihood h).measurable.comp
    (hd.prodMk (measurable_const.prodMk hz))).ennreal_ofReal

omit [IsProbabilityMeasure μ] in
lemma measurable_historyChain_at {b : Row n → Row n} (hb : Measurable b)
    (D : BrownianBasis n Ω μ) (h : Time) (x : Row n) (k : ℕ) :
    Measurable[D.filtration ((k : Time) * h)] (historyChain b D h x k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hk : (k : Time) * h ≤ ((k + 1 : ℕ) : Time) * h := by
      rw [grid_succ]; exact le_add_of_nonneg_right bot_le
    have hp := ih.mono (D.filtration.mono hk) le_rfl
    have hn := measurable_vectorNoise_at D ((k : Time) * h) h
    rw [← grid_succ] at hn
    exact (measurable_historyStep hb h).comp (hp.prodMk hn)

omit [IsProbabilityMeasure μ] in
lemma measurable_chainLikelihood_at {b₀ b₁ : Row n → Row n} (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (x : Row n) (k : ℕ) :
    Measurable[D.filtration ((k : Time) * h)] (chainLikelihood b₀ b₁ D h x k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hk : (k : Time) * h ≤ ((k + 1 : ℕ) : Time) * h := by
      rw [grid_succ]; exact le_add_of_nonneg_right bot_le
    have hp : Measurable[D.filtration (((k + 1 : ℕ) : Time) * h)]
        (fun ω => historyChain b₀ D h x k ω 0) :=
      ((measurable_pi_apply (0 : ℕ)).comp
        (measurable_historyChain_at hb₀ D h x k)).mono (D.filtration.mono hk) le_rfl
    have hn := measurable_vectorNoise_at D ((k : Time) * h) h
    rw [← grid_succ] at hn
    have hd : Measurable[D.filtration (((k + 1 : ℕ) : Time) * h)]
        (fun ω => b₁ (historyChain b₀ D h x k ω 0) - b₀ (historyChain b₀ D h x k ω 0)) :=
      (hb₁.comp hp).sub (hb₀.comp hp)
    change Measurable[D.filtration (((k + 1 : ℕ) : Time) * h)] (fun ω =>
      chainLikelihood b₀ b₁ D h x k ω * ∏ i : Fin n, ENNReal.ofReal
        (stepLikelihood ((b₁ (historyChain b₀ D h x k ω 0) -
          b₀ (historyChain b₀ D h x k ω 0)) i) h 0 (vectorNoise D ((k : Time) * h) h ω i)))
    apply (ih.mono (D.filtration.mono hk) le_rfl).mul
    apply Finset.measurable_prod
    intro i _
    have hdi := (measurable_pi_apply i).comp hd
    have hni := (measurable_pi_apply i).comp hn
    exact ((continuous_stepLikelihood h).measurable.comp
      (hdi.prodMk (measurable_const.prodMk hni))).ennreal_ofReal

noncomputable def historyAction {n : ℕ} (b : Row n → Row n) (h : Time)
    (f : History n → ℝ≥0∞) (H : History n) : ℝ≥0∞ :=
  ∫⁻ z, f (historyStep b h (H, z)) ∂gaussianNoise n h

lemma measurable_historyAction {n : ℕ} {b : Row n → Row n} (hb : Measurable b) (h : Time)
    {f : History n → ℝ≥0∞} (hf : Measurable f) : Measurable (historyAction b h f) :=
  (hf.comp (measurable_historyStep hb h)).lintegral_prod_right'

lemma historyStep_shift {b₀ b₁ : Row n → Row n} (h : Time) (H : History n) (z : Row n) :
    historyStep b₀ h (H, fun i => (h : ℝ) * (b₁ (H 0) i - b₀ (H 0) i) + z i) =
      historyStep b₁ h (H, z) := by
  funext k i
  cases k with
  | zero => simp only [historyStep, record, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  | succ k => rfl

lemma historyStep_tilt {b₀ b₁ : Row n → Row n} (hb₀ : Measurable b₀)
    (h : Time) (hh : 0 < h) (H : History n) (f : History n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, vectorLikelihood (b₁ (H 0) - b₀ (H 0)) h z * f (historyStep b₀ h (H, z))
      ∂gaussianNoise n h) = historyAction b₁ h f H := by
  have hg : Measurable (fun z : Row n => f (historyStep b₀ h (H, z))) :=
    (hf.comp (measurable_historyStep hb₀ h)).comp measurable_prodMk_left
  rw [lintegral_vectorLikelihood_mul _ h hh _ hg]
  apply lintegral_congr
  intro z
  exact congrArg f (historyStep_shift h H z)

lemma weighted_history_step {b₀ b₁ : Row n → Row n} (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (hh : 0 < h) (x : Row n) (k : ℕ)
    (f : History n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, chainLikelihood b₀ b₁ D h x (k + 1) ω * f (historyChain b₀ D h x (k + 1) ω) ∂μ) =
      ∫⁻ ω, chainLikelihood b₀ b₁ D h x k ω * historyAction b₁ h f (historyChain b₀ D h x k ω) ∂μ := by
  let Z : Ω → History n × ℝ≥0∞ := fun ω =>
    (historyChain b₀ D h x k ω, chainLikelihood b₀ b₁ D h x k ω)
  have hZ : Measurable[D.filtration ((k : Time) * h)] Z :=
    (measurable_historyChain_at hb₀ D h x k).prodMk (measurable_chainLikelihood_at hb₀ hb₁ D h x k)
  let G : (History n × ℝ≥0∞) × Row n → ℝ≥0∞ := fun q => q.1.2 *
    (vectorLikelihood (b₁ (q.1.1 0) - b₀ (q.1.1 0)) h q.2 * f (historyStep b₀ h (q.1.1, q.2)))
  have hG : Measurable G := by
    have hH : Measurable (fun q : (History n × ℝ≥0∞) × Row n => q.1.1) := measurable_fst.fst
    have hp := (measurable_pi_apply (0 : ℕ)).comp hH
    have hd := (hb₁.comp hp).sub (hb₀.comp hp)
    have hz : Measurable (fun q : (History n × ℝ≥0∞) × Row n => q.2) := measurable_snd
    exact measurable_fst.snd.mul (((measurable_vectorLikelihood_joint n h).comp (hd.prodMk hz)).mul
      (hf.comp ((measurable_historyStep hb₀ h).comp (hH.prodMk hz))))
  calc
    _ = ∫⁻ ω, G (Z ω, vectorNoise D ((k : Time) * h) h ω) ∂μ := by
      apply lintegral_congr
      intro ω
      simp only [G, Z, chainLikelihood, historyChain, mul_assoc]
    _ = ∫⁻ ω, ∫⁻ z, G (Z ω, z) ∂gaussianNoise n h ∂μ :=
      lintegral_past_vectorNoise D _ h Z hZ G hG
    _ = _ := by
      apply lintegral_congr
      intro ω
      let H := historyChain b₀ D h x k ω
      have hinner : Measurable (fun z : Row n => vectorLikelihood (b₁ (H 0) - b₀ (H 0)) h z *
          f (historyStep b₀ h (H, z))) :=
        (measurable_vectorLikelihood _ h).mul
          ((hf.comp (measurable_historyStep hb₀ h)).comp measurable_prodMk_left)
      dsimp only [G, Z]
      rw [lintegral_const_mul (f := fun z : Row n =>
        vectorLikelihood (b₁ (H 0) - b₀ (H 0)) h z * f (historyStep b₀ h (H, z))) _ hinner,
        historyStep_tilt hb₀ h hh H f hf]

lemma historyChain_step {b : Row n → Row n} (hb : Measurable b)
    (D : BrownianBasis n Ω μ) (h : Time) (x : Row n) (k : ℕ)
    (f : History n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (historyChain b D h x (k + 1) ω) ∂μ) =
      ∫⁻ ω, historyAction b h f (historyChain b D h x k ω) ∂μ :=
  lintegral_past_vectorNoise D _ h (historyChain b D h x k)
    (measurable_historyChain_at hb D h x k) _ (hf.comp (measurable_historyStep hb h))

/-- Exact tilt for every measurable test of the entire finite observation
history, including bounded cylinder and grid-survival tests. -/
theorem chainLikelihood_history_law {b₀ b₁ : Row n → Row n} (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (hh : 0 < h) (x : Row n) (m : ℕ)
    (f : History n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, chainLikelihood b₀ b₁ D h x m ω * f (historyChain b₀ D h x m ω) ∂μ) =
      ∫⁻ ω, f (historyChain b₁ D h x m ω) ∂μ := by
  induction m generalizing f with
  | zero => simp [historyChain, chainLikelihood]
  | succ m ih =>
    rw [weighted_history_step hb₀ hb₁ D h hh x m f hf,
      ih (historyAction b₁ h f) (measurable_historyAction hb₁ h hf)]
    exact (historyChain_step hb₁ D h x m f hf).symm

/-- Terminal-row specialization, with arbitrary measurable payoff. -/
theorem chainLikelihood_terminal_law {b₀ b₁ : Row n → Row n} (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (hh : 0 < h) (x : Row n) (m : ℕ)
    (f : Row n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, chainLikelihood b₀ b₁ D h x m ω * f (historyChain b₀ D h x m ω 0) ∂μ) =
      ∫⁻ ω, f (historyChain b₁ D h x m ω 0) ∂μ :=
  chainLikelihood_history_law hb₀ hb₁ D h hh x m (fun H => f (H 0)) (hf.comp (measurable_pi_apply 0))

lemma lintegral_chainLikelihood {b₀ b₁ : Row n → Row n} (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (hh : 0 < h) (x : Row n) (m : ℕ) :
    (∫⁻ ω, chainLikelihood b₀ b₁ D h x m ω ∂μ) = 1 := by
  simpa using chainLikelihood_history_law hb₀ hb₁ D h hh x m (fun _ => 1) measurable_const

lemma chainLikelihood_sq_step {b₀ b₁ : Row n → Row n} (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (hh : 0 < h) (x : Row n) (k : ℕ) :
    (∫⁻ ω, chainLikelihood b₀ b₁ D h x (k + 1) ω ^ 2 ∂μ) =
      ∫⁻ ω, chainLikelihood b₀ b₁ D h x k ω ^ 2 * ENNReal.ofReal
        (Real.exp ((h : ℝ) * (∑ i, (b₁ (historyChain b₀ D h x k ω 0) i -
          b₀ (historyChain b₀ D h x k ω 0) i) ^ 2) / 2)) ∂μ := by
  let Z : Ω → History n × ℝ≥0∞ := fun ω =>
    (historyChain b₀ D h x k ω, chainLikelihood b₀ b₁ D h x k ω)
  have hZ : Measurable[D.filtration ((k : Time) * h)] Z :=
    (measurable_historyChain_at hb₀ D h x k).prodMk (measurable_chainLikelihood_at hb₀ hb₁ D h x k)
  let G : (History n × ℝ≥0∞) × Row n → ℝ≥0∞ := fun q => q.1.2 ^ 2 *
    vectorLikelihood (b₁ (q.1.1 0) - b₀ (q.1.1 0)) h q.2 ^ 2
  have hG : Measurable G := by
    have hH : Measurable (fun q : (History n × ℝ≥0∞) × Row n => q.1.1) := measurable_fst.fst
    have hp := (measurable_pi_apply (0 : ℕ)).comp hH
    have hd := (hb₁.comp hp).sub (hb₀.comp hp)
    have hz : Measurable (fun q : (History n × ℝ≥0∞) × Row n => q.2) := measurable_snd
    exact (measurable_fst.snd.pow_const 2).mul
      (((measurable_vectorLikelihood_joint n h).comp (hd.prodMk hz)).pow_const 2)
  calc
    _ = ∫⁻ ω, G (Z ω, vectorNoise D ((k : Time) * h) h ω) ∂μ := by
      apply lintegral_congr
      intro ω
      simp only [G, Z, chainLikelihood, mul_pow]
    _ = ∫⁻ ω, ∫⁻ z, G (Z ω, z) ∂gaussianNoise n h ∂μ :=
      lintegral_past_vectorNoise D _ h Z hZ G hG
    _ = _ := by
      apply lintegral_congr
      intro ω
      let d := b₁ (historyChain b₀ D h x k ω 0) - b₀ (historyChain b₀ D h x k ω 0)
      dsimp only [G, Z]
      rw [lintegral_const_mul (f := fun z : Row n => vectorLikelihood d h z ^ 2) _
        ((measurable_vectorLikelihood d h).pow_const 2), lintegral_vectorLikelihood_sq d h hh]
      rfl

/-- Uniform second-moment bound for bounded coupled drift differences. The
hypothesis is the squared Euclidean bound, stated directly in coordinates. -/
theorem lintegral_chainLikelihood_sq_le {b₀ b₁ : Row n → Row n} (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (hh : 0 < h) (x : Row n)
    {A : ℝ} (hbound : ∀ a : Row n, (∑ i, (b₁ a i - b₀ a i) ^ 2) ≤ A) (m : ℕ) :
    (∫⁻ ω, chainLikelihood b₀ b₁ D h x m ω ^ 2 ∂μ) ≤
      ENNReal.ofReal (Real.exp ((m : ℝ) * (h : ℝ) * A / 2)) := by
  let C := ENNReal.ofReal (Real.exp ((h : ℝ) * A / 2))
  have hstep (a : Row n) : ENNReal.ofReal (Real.exp ((h : ℝ) *
      (∑ i, (b₁ a i - b₀ a i) ^ 2) / 2)) ≤ C := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound a) h.coe_nonneg) (by norm_num)
  have hpow (k : ℕ) : (∫⁻ ω, chainLikelihood b₀ b₁ D h x k ω ^ 2 ∂μ) ≤ C ^ k := by
    induction k with
    | zero => simp [chainLikelihood]
    | succ k ih =>
      rw [chainLikelihood_sq_step hb₀ hb₁ D h hh x k]
      calc
        _ ≤ ∫⁻ ω, chainLikelihood b₀ b₁ D h x k ω ^ 2 * C ∂μ :=
          lintegral_mono fun ω => by gcongr; exact hstep _
        _ = (∫⁻ ω, chainLikelihood b₀ b₁ D h x k ω ^ 2 ∂μ) * C :=
          lintegral_mul_const C
            (((measurable_chainLikelihood_at hb₀ hb₁ D h x k).mono (D.filtration.le _) le_rfl).pow_const 2)
        _ ≤ C ^ k * C := by gcongr
        _ = C ^ (k + 1) := (pow_succ C k).symm
  apply (hpow m).trans_eq
  dsimp only [C]
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2
  ring

/-- The mesh-uniform horizon estimate used for finite-grid localization. -/
theorem lintegral_chainLikelihood_sq_le_horizon {b₀ b₁ : Row n → Row n}
    (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (hh : 0 < h) (x : Row n)
    {A : ℝ} (hbound : ∀ a : Row n, (∑ i, (b₁ a i - b₀ a i) ^ 2) ≤ A) (m : ℕ)
    {T : ℝ} (hmesh : (m : ℝ) * (h : ℝ) ≤ T) :
    (∫⁻ ω, chainLikelihood b₀ b₁ D h x m ω ^ 2 ∂μ) ≤ ENNReal.ofReal (Real.exp (T * A / 2)) := by
  have hA : 0 ≤ A := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hbound x)
  apply (lintegral_chainLikelihood_sq_le hb₀ hb₁ D h hh x hbound m).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmesh hA) (by norm_num)

omit [IsProbabilityMeasure μ] in
@[simp] lemma historyChain_current_zero (b : Row n → Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : Row n) (ω : Ω) : historyChain b D h x 0 ω 0 = x := rfl

omit [IsProbabilityMeasure μ] in
lemma historyChain_current_succ (b : Row n → Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : Row n) (k : ℕ) (ω : Ω) :
    historyChain b D h x (k + 1) ω 0 = historyChain b D h x k ω 0 +
      (h : ℝ) • b (historyChain b D h x k ω 0) + vectorNoise D ((k : Time) * h) h ω := rfl

omit [IsProbabilityMeasure μ] in
lemma historyChain_past_succ (b : Row n → Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : Row n) (k j : ℕ) (ω : Ω) :
    historyChain b D h x (k + 1) ω (j + 1) = historyChain b D h x k ω j := rfl

omit [IsProbabilityMeasure μ] in
/-- Entry `j` of the reversed history is exactly the Euler state at time
`(m-j)h`, for every observation within the grid. -/
lemma historyChain_observation (b : Row n → Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : Row n) (m j : ℕ) (hj : j ≤ m) (ω : Ω) :
    historyChain b D h x m ω j = historyChain b D h x (m - j) ω 0 := by
  induction m generalizing j with
  | zero => have hj₀ : j = 0 := Nat.eq_zero_of_le_zero hj; subst j; rfl
  | succ m ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [historyChain_past_succ, Nat.succ_sub_succ_eq_sub]
      exact ih j (Nat.le_of_succ_le_succ hj)

omit [IsProbabilityMeasure μ] in
lemma chainLikelihood_succ (b₀ b₁ : Row n → Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : Row n) (k : ℕ) (ω : Ω) :
    chainLikelihood b₀ b₁ D h x (k + 1) ω = chainLikelihood b₀ b₁ D h x k ω * vectorLikelihood
      (b₁ (historyChain b₀ D h x k ω 0) - b₀ (historyChain b₀ D h x k ω 0)) h
      (vectorNoise D ((k : Time) * h) h ω) := rfl

lemma vectorLikelihood_lt_top (d : Row n) (h : Time) (z : Row n) : vectorLikelihood d h z < ∞ :=
  ENNReal.prod_lt_top (fun _i _ => ENNReal.ofReal_lt_top)

omit [IsProbabilityMeasure μ] in
lemma chainLikelihood_lt_top (b₀ b₁ : Row n → Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : Row n) (m : ℕ) (ω : Ω) : chainLikelihood b₀ b₁ D h x m ω < ∞ := by
  induction m with
  | zero => simp [chainLikelihood]
  | succ m ih => exact ENNReal.mul_lt_top ih (vectorLikelihood_lt_top _ _ _)

noncomputable def realChainLikelihood (b₀ b₁ : Row n → Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : Row n) (m : ℕ) (ω : Ω) : ℝ := (chainLikelihood b₀ b₁ D h x m ω).toReal

omit [IsProbabilityMeasure μ] in
lemma realChainLikelihood_nonneg (b₀ b₁ : Row n → Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : Row n) (m : ℕ) (ω : Ω) : 0 ≤ realChainLikelihood b₀ b₁ D h x m ω :=
  ENNReal.toReal_nonneg

omit [IsProbabilityMeasure μ] in
lemma ofReal_realChainLikelihood (b₀ b₁ : Row n → Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : Row n) (m : ℕ) (ω : Ω) :
    ENNReal.ofReal (realChainLikelihood b₀ b₁ D h x m ω) = chainLikelihood b₀ b₁ D h x m ω :=
  ENNReal.ofReal_toReal (chainLikelihood_lt_top b₀ b₁ D h x m ω).ne

omit [IsProbabilityMeasure μ] in
lemma realChainLikelihood_succ (b₀ b₁ : Row n → Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : Row n) (k : ℕ) (ω : Ω) :
    realChainLikelihood b₀ b₁ D h x (k + 1) ω = realChainLikelihood b₀ b₁ D h x k ω *
      ∏ i, stepLikelihood (b₁ (historyChain b₀ D h x k ω 0) i - b₀ (historyChain b₀ D h x k ω 0) i)
        h 0 (vectorNoise D ((k : Time) * h) h ω i) := by
  simp only [realChainLikelihood, chainLikelihood_succ, vectorLikelihood, ENNReal.toReal_mul,
    ENNReal.toReal_prod, ENNReal.toReal_ofReal (stepLikelihood_pos _ _ _ _).le, Pi.sub_apply]

/-- Equality of actual measures of the whole finite observation history. -/
theorem tilted_history_map {b₀ b₁ : Row n → Row n} (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (hh : 0 < h) (x : Row n) (m : ℕ) :
    (μ.withDensity (chainLikelihood b₀ b₁ D h x m)).map (historyChain b₀ D h x m) =
      μ.map (historyChain b₁ D h x m) := by
  have hRef := (measurable_historyChain_at hb₀ D h x m).mono (D.filtration.le _) le_rfl
  have hTar := (measurable_historyChain_at hb₁ D h x m).mono (D.filtration.le _) le_rfl
  have hL := (measurable_chainLikelihood_at hb₀ hb₁ D h x m).mono (D.filtration.le _) le_rfl
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hRef, lintegral_map hf hTar]
  have hden := lintegral_withDensity_eq_lintegral_mul μ hL
    (g := fun ω => f (historyChain b₀ D h x m ω)) (hf.comp hRef)
  exact hden.trans (chainLikelihood_history_law hb₀ hb₁ D h hh x m f hf)

lemma integrable_realChainLikelihood {b₀ b₁ : Row n → Row n} (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (hh : 0 < h) (x : Row n) (m : ℕ) :
    Integrable (realChainLikelihood b₀ b₁ D h x m) μ := by
  apply integrable_toReal_of_lintegral_ne_top
    (((measurable_chainLikelihood_at hb₀ hb₁ D h x m).mono (D.filtration.le _) le_rfl).aemeasurable)
  rw [lintegral_chainLikelihood hb₀ hb₁ D h hh x m]
  exact ENNReal.one_ne_top

/-- Signed measurable history payoff identity. Bounded cylinder and survival
payoffs are included, even when discontinuous at a grid observation. -/
theorem integral_realChainLikelihood_history {b₀ b₁ : Row n → Row n}
    (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (hh : 0 < h) (x : Row n) (m : ℕ)
    (f : History n → ℝ) (hf : Measurable f) :
    (∫ ω, realChainLikelihood b₀ b₁ D h x m ω * f (historyChain b₀ D h x m ω) ∂μ) =
      ∫ ω, f (historyChain b₁ D h x m ω) ∂μ := by
  have hRef := (measurable_historyChain_at hb₀ D h x m).mono (D.filtration.le _) le_rfl
  have hTar := (measurable_historyChain_at hb₁ D h x m).mono (D.filtration.le _) le_rfl
  have hL := (measurable_chainLikelihood_at hb₀ hb₁ D h x m).mono (D.filtration.le _) le_rfl
  calc
    _ = ∫ ω, f (historyChain b₀ D h x m ω) ∂μ.withDensity (chainLikelihood b₀ b₁ D h x m) := by
      simpa only [realChainLikelihood, smul_eq_mul] using
        (integral_withDensity_eq_integral_toReal_smul hL
          (Eventually.of_forall (chainLikelihood_lt_top b₀ b₁ D h x m))
          (fun ω => f (historyChain b₀ D h x m ω))).symm
    _ = ∫ H, f H ∂(μ.withDensity (chainLikelihood b₀ b₁ D h x m)).map (historyChain b₀ D h x m) :=
      (integral_map hRef.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ H, f H ∂μ.map (historyChain b₁ D h x m) := by rw [tilted_history_map hb₀ hb₁ D h hh x m]
    _ = _ := integral_map hTar.aemeasurable hf.aestronglyMeasurable

lemma integrable_realChainLikelihood_mul_history {b₀ b₁ : Row n → Row n}
    (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (hh : 0 < h) (x : Row n) (m : ℕ)
    (f : History n → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ H, |f H| ≤ C) :
    Integrable (fun ω => realChainLikelihood b₀ b₁ D h x m ω * f (historyChain b₀ D h x m ω)) μ := by
  have hRef := (measurable_historyChain_at hb₀ D h x m).mono (D.filtration.le _) le_rfl
  exact (integrable_realChainLikelihood hb₀ hb₁ D h hh x m).mul_bdd
    (hf.comp hRef).aestronglyMeasurable (Eventually.of_forall fun ω => hC _)

omit [IsProbabilityMeasure μ] in
lemma realChainLikelihood_prod (b₀ b₁ : Row n → Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : Row n) (m : ℕ) (ω : Ω) :
    realChainLikelihood b₀ b₁ D h x m ω = ∏ j ∈ Finset.range m, ∏ i,
      stepLikelihood (b₁ (historyChain b₀ D h x j ω 0) i - b₀ (historyChain b₀ D h x j ω 0) i)
        h 0 (vectorNoise D ((j : Time) * h) h ω i) := by
  induction m with
  | zero => simp [realChainLikelihood, chainLikelihood]
  | succ m ih => rw [realChainLikelihood_succ, Finset.prod_range_succ, ih]

omit [IsProbabilityMeasure μ] in
lemma ofReal_realChainLikelihood_sq (b₀ b₁ : Row n → Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : Row n) (m : ℕ) (ω : Ω) :
    ENNReal.ofReal (realChainLikelihood b₀ b₁ D h x m ω ^ 2) = chainLikelihood b₀ b₁ D h x m ω ^ 2 := by
  rw [ENNReal.ofReal_pow (realChainLikelihood_nonneg b₀ b₁ D h x m ω), ofReal_realChainLikelihood]

/-- Actual real squared-moment integrability and its exact finite-grid bound. -/
theorem integral_realChainLikelihood_sq_le {b₀ b₁ : Row n → Row n}
    (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (hh : 0 < h) (x : Row n)
    {A : ℝ} (hbound : ∀ a : Row n, (∑ i, (b₁ a i - b₀ a i) ^ 2) ≤ A) (m : ℕ) :
    Integrable (fun ω => realChainLikelihood b₀ b₁ D h x m ω ^ 2) μ ∧
      (∫ ω, realChainLikelihood b₀ b₁ D h x m ω ^ 2 ∂μ) ≤ Real.exp ((m : ℝ) * (h : ℝ) * A / 2) := by
  have hm : Measurable (fun ω => realChainLikelihood b₀ b₁ D h x m ω ^ 2) :=
    (((measurable_chainLikelihood_at hb₀ hb₁ D h x m).mono (D.filtration.le _) le_rfl).ennreal_toReal).pow_const 2
  have hnonneg : 0 ≤ᵐ[μ] (fun ω => realChainLikelihood b₀ b₁ D h x m ω ^ 2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  have hle : (∫⁻ ω, ENNReal.ofReal (realChainLikelihood b₀ b₁ D h x m ω ^ 2) ∂μ) ≤
      ENNReal.ofReal (Real.exp ((m : ℝ) * (h : ℝ) * A / 2)) := by
    simp_rw [ofReal_realChainLikelihood_sq]
    exact lintegral_chainLikelihood_sq_le hb₀ hb₁ D h hh x hbound m
  have hInt := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hnonneg).mp
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hInt, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp
  rw [ofReal_integral_eq_lintegral_ofReal hInt hnonneg]
  exact hle

/-- Coordinatewise bounded differences give the dimension-explicit bound. -/
theorem lintegral_chainLikelihood_sq_le_coordinateBound {b₀ b₁ : Row n → Row n}
    (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (hh : 0 < h) (x : Row n)
    {B : ℝ} (hbound : ∀ a : Row n, ∀ i, |b₁ a i - b₀ a i| ≤ B) (m : ℕ) :
    (∫⁻ ω, chainLikelihood b₀ b₁ D h x m ω ^ 2 ∂μ) ≤
      ENNReal.ofReal (Real.exp ((m : ℝ) * (h : ℝ) * ((n : ℝ) * B ^ 2) / 2)) := by
  apply lintegral_chainLikelihood_sq_le hb₀ hb₁ D h hh x (fun a => ?_) m
  calc
    _ ≤ ∑ _i : Fin n, B ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hs := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg B)).mpr ((hbound a i).trans (le_abs_self B))
      simpa only [sq_abs] using hs
    _ = _ := by simp

omit [IsProbabilityMeasure μ] in
/-- The increment in the likelihood is exactly the reference Euler increment
with its reference drift removed. -/
lemma reference_centeredIncrement (b : Row n → Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : Row n) (k : ℕ) (ω : Ω) :
    (fun i => historyChain b D h x (k + 1) ω 0 i - historyChain b D h x k ω 0 i -
      (h : ℝ) * b (historyChain b D h x k ω 0) i) = vectorNoise D ((k : Time) * h) h ω := by
  funext i
  rw [historyChain_current_succ]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Survival at every recorded grid observation, including the initial row. -/
def gridSurvival (C : Set (Row n)) (m : ℕ) : Set (History n) := {H | ∀ j ≤ m, H j ∈ C}

lemma measurableSet_gridSurvival {C : Set (Row n)} (hC : MeasurableSet C) (m : ℕ) :
    MeasurableSet (gridSurvival C m) := by
  simp only [gridSurvival, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hC.preimage (measurable_pi_apply j)

noncomputable def gridSurvivalPayoff (C : Set (Row n)) (m : ℕ) (f : Row n → ℝ≥0∞) : History n → ℝ≥0∞ :=
  (gridSurvival C m).indicator (fun H => f (H 0))

lemma measurable_gridSurvivalPayoff {C : Set (Row n)} (hC : MeasurableSet C) (m : ℕ)
    {f : Row n → ℝ≥0∞} (hf : Measurable f) : Measurable (gridSurvivalPayoff C m f) :=
  (hf.comp (measurable_pi_apply 0)).indicator (measurableSet_gridSurvival hC m)

/-- Direct finite-grid survival localization identity, on the actual basis. -/
theorem chainLikelihood_gridSurvival_law {b₀ b₁ : Row n → Row n}
    (hb₀ : Measurable b₀) (hb₁ : Measurable b₁)
    (D : BrownianBasis n Ω μ) (h : Time) (hh : 0 < h) (x : Row n) (m : ℕ)
    {C : Set (Row n)} (hC : MeasurableSet C) (f : Row n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, chainLikelihood b₀ b₁ D h x m ω *
      gridSurvivalPayoff C m f (historyChain b₀ D h x m ω) ∂μ) =
      ∫⁻ ω, gridSurvivalPayoff C m f (historyChain b₁ D h x m ω) ∂μ :=
  chainLikelihood_history_law hb₀ hb₁ D h hh x m _ (measurable_gridSurvivalPayoff hC m hf)

end HuaPickrell.VectorEulerTilt
