module

public import InterlacingDiffusions.Stochastic.GaussianDriftTilt
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
import Mathlib.Tactic

/-! The actual finite-grid Brownian corrected sum, its weighted Gaussian law,
and a uniform event bound for bounded adapted drift. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.DriftTilt

def stepVariance (s : ℕ → ℝ≥0) (i : ℕ) : ℝ≥0 :=
  nndist (s (i+1) : ℝ) (s i : ℝ)

def stepIncrement {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (s : ℕ → ℝ≥0) (i : ℕ) (ω : Ω) : ℝ := B (s (i+1)) ω - B (s i) ω

def finiteBrownianLikelihood {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (s : ℕ → ℝ≥0) (β : ℕ → Ω → ℝ) : ℕ → Ω → ℝ≥0∞
  | 0 => fun _ => 1
  | n+1 => fun ω => finiteBrownianLikelihood B s β n ω *
      gaussianTilt (stepVariance s n) (β n ω) (stepIncrement B s n ω)

def finiteBrownianCorrectedSum {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (s : ℕ → ℝ≥0) (β : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n+1 => fun ω => finiteBrownianCorrectedSum B s β n ω +
      (stepIncrement B s n ω + β n ω * (stepVariance s n : ℝ))

def finiteBrownianVariance (s : ℕ → ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | n+1 => finiteBrownianVariance s n + stepVariance s n

private theorem stepIncrement_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : Adapted ℱ B) {s : ℕ → ℝ≥0} (hs : Monotone s) (i : ℕ) :
    Measurable[ℱ (s (i+1))] (stepIncrement B s i) :=
  (hB _).sub ((hB _).mono (ℱ.mono (hs (Nat.le_succ i))) le_rfl)

private theorem finiteBrownianLikelihood_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : Adapted ℱ B) {s : ℕ → ℝ≥0} (hs : Monotone s)
    {β : ℕ → Ω → ℝ} (hβ : ∀ i, Measurable[ℱ (s i)] (β i)) (i : ℕ) :
    Measurable[ℱ (s i)] (finiteBrownianLikelihood B s β i) := by
  induction i with
  | zero => exact measurable_const
  | succ n ih =>
    have hprev := ℱ.mono (hs (Nat.le_succ n))
    have hβnext : Measurable[ℱ (s (n+1))] (β n) := (hβ n).mono hprev le_rfl
    have hZ := stepIncrement_measurable hB hs n
    have hTilt : Measurable[ℱ (s (n+1))]
        (fun ω => gaussianTilt (stepVariance s n) (β n ω) (stepIncrement B s n ω)) := by
      simp only [gaussianTilt]
      fun_prop
    exact (ih.mono hprev le_rfl).mul hTilt

theorem finiteBrownianCorrectedSum_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : Adapted ℱ B) {s : ℕ → ℝ≥0} (hs : Monotone s)
    {β : ℕ → Ω → ℝ} (hβ : ∀ i, Measurable[ℱ (s i)] (β i)) (i : ℕ) :
    Measurable[ℱ (s i)] (finiteBrownianCorrectedSum B s β i) := by
  induction i with
  | zero => exact measurable_const
  | succ n ih =>
    have hprev := ℱ.mono (hs (Nat.le_succ n))
    exact (ih.mono hprev le_rfl).add
      ((stepIncrement_measurable hB hs n).add (((hβ n).mono hprev le_rfl).mul_const _))

/-- On a finite deterministic grid, synchronous Gaussian tilting of every
past-measurable drift step leaves the corrected terminal sum centred
Gaussian with the sum of the step variances. The theorem concerns every
nonnegative Borel terminal test, including the constant normalization test. -/
theorem lintegral_finiteBrownianLikelihood
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {ℱ : Filtration ℝ≥0 mΩ}
    (hBa : Adapted ℱ B)
    (hind : ∀ p q, p ≤ q → Indep
      (MeasurableSpace.comap (fun ω => B q ω - B p ω) inferInstance) (ℱ p) P)
    {s : ℕ → ℝ≥0} (hs : StrictMono s)
    {β : ℕ → Ω → ℝ} (hβ : ∀ i, Measurable[ℱ (s i)] (β i)) (n : ℕ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, finiteBrownianLikelihood B s β n ω * f (finiteBrownianCorrectedSum B s β n ω) ∂P) =
      ∫⁻ z, f z ∂gaussianReal 0 (finiteBrownianVariance s n) := by
  induction n generalizing f with
  | zero => simp [finiteBrownianLikelihood,finiteBrownianCorrectedSum,
      finiteBrownianVariance,gaussianReal_zero_var,lintegral_dirac' _ hf]
  | succ n ih =>
    let U : Ω → ℝ≥0∞ × ℝ × ℝ := fun ω =>
      (finiteBrownianLikelihood B s β n ω,finiteBrownianCorrectedSum B s β n ω,β n ω)
    let v := stepVariance s n
    let Z := stepIncrement B s n
    have hU : Measurable[ℱ (s n)] U :=
      (finiteBrownianLikelihood_measurable hBa hs.monotone hβ n).prodMk
        ((finiteBrownianCorrectedSum_measurable hBa hs.monotone hβ n).prodMk (hβ n))
    have hUm : Measurable U := hU.mono (ℱ.le _) le_rfl
    have hZ : Measurable Z := (stepIncrement_measurable hBa hs.monotone n).mono (ℱ.le _) le_rfl
    have hI : IndepFun U Z P := by
      change Indep (MeasurableSpace.comap U inferInstance) (MeasurableSpace.comap Z inferInstance) P
      exact indep_of_indep_of_le_left (hind (s n) (s (n+1)) (hs.monotone (Nat.le_succ n))).symm
        (measurable_iff_comap_le.mp hU)
    have hv : 0 < v := by
      change 0 < dist (s (n+1) : ℝ) (s n : ℝ)
      exact dist_pos.mpr (by exact_mod_cast (hs (Nat.lt_succ_self n)).ne')
    have hzG : Measure.map Z P = gaussianReal 0 v :=
      (hB.toIsPreBrownianReal.hasLaw_sub (s (n+1)) (s n)).map_eq
    let g : (ℝ≥0∞ × ℝ × ℝ) × ℝ → ℝ≥0∞ := fun q => q.1.1 * f (q.1.2.1 + q.2)
    have hg : Measurable g := by unfold g; fun_prop
    have hstep := lintegral_gaussian_tilt_of_indepFun hUm hZ hI hv hzG
      (b := fun q => q.2.2) (by fun_prop) hg
    let F : ℝ → ℝ≥0∞ := fun w => ∫⁻ z, f (w+z) ∂gaussianReal 0 v
    have hF : Measurable F := Measurable.lintegral_prod_right (by fun_prop)
    calc
      _ = ∫⁻ ω, gaussianTilt v (β n ω) (Z ω) *
          g (U ω,Z ω + β n ω * (v : ℝ)) ∂P := by
        apply lintegral_congr
        intro ω
        simp only [finiteBrownianLikelihood, finiteBrownianCorrectedSum, g, U, v, Z]
        ac_rfl
      _ = ∫⁻ w, ∫⁻ z, g (w,z) ∂gaussianReal 0 v ∂Measure.map U P := hstep
      _ = ∫⁻ ω, finiteBrownianLikelihood B s β n ω * F (finiteBrownianCorrectedSum B s β n ω) ∂P := by
        rw [lintegral_map hg.lintegral_prod_right' hUm]
        apply lintegral_congr
        intro ω
        exact lintegral_const_mul _ (hf.comp (measurable_const.add measurable_id))
      _ = ∫⁻ w, F w ∂gaussianReal 0 (finiteBrownianVariance s n) := ih hF
      _ = ∫⁻ z, f z ∂(gaussianReal 0 (finiteBrownianVariance s n) ∗ gaussianReal 0 v) :=
        (Measure.lintegral_conv hf).symm
      _ = _ := by rw [gaussianReal_conv_gaussianReal,zero_add,finiteBrownianVariance]

private def finiteBrownianLogLikelihood {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (s : ℕ → ℝ≥0) (β : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n+1 => fun ω => finiteBrownianLogLikelihood B s β n ω -
      β n ω * stepIncrement B s n ω - (β n ω)^2 * (stepVariance s n : ℝ)/2

private def finiteBrownianPenalty {Ω : Type*} (s : ℕ → ℝ≥0)
    (β : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n+1 => fun ω => finiteBrownianPenalty s β n ω + (β n ω)^2 * (stepVariance s n : ℝ)

private theorem finiteBrownianLikelihood_eq_exp {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (s : ℕ → ℝ≥0) (β : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    finiteBrownianLikelihood B s β i ω = ENNReal.ofReal (Real.exp (finiteBrownianLogLikelihood B s β i ω)) := by
  induction i with
  | zero => simp [finiteBrownianLikelihood,finiteBrownianLogLikelihood]
  | succ n ih =>
    simp only [finiteBrownianLikelihood,finiteBrownianLogLikelihood]
    rw [ih,gaussianTilt,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring

private theorem neg_finiteBrownianLogLikelihood {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (s : ℕ → ℝ≥0) (β : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    -finiteBrownianLogLikelihood B s β i ω =
      finiteBrownianLogLikelihood B s (fun n ω => -β n ω) i ω + finiteBrownianPenalty s β i ω := by
  induction i with
  | zero => simp [finiteBrownianLogLikelihood,finiteBrownianPenalty]
  | succ n ih =>
    simp only [finiteBrownianLogLikelihood,finiteBrownianPenalty]
    linarith only [ih, show (-β n ω)^2 = (β n ω)^2 from neg_sq _,
      show (-β n ω)*(stepIncrement B s n ω) = -(β n ω * stepIncrement B s n ω) by ring]

private theorem finiteBrownianPenalty_le {Ω : Type*}
    (s : ℕ → ℝ≥0) (β : ℕ → Ω → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ n ω, |β n ω| ≤ K) (i : ℕ) (ω : Ω) :
    finiteBrownianPenalty s β i ω ≤ K^2 * (finiteBrownianVariance s i : ℝ) := by
  induction i with
  | zero => simp [finiteBrownianPenalty,finiteBrownianVariance]
  | succ n ih =>
    have hb : (β n ω)^2 ≤ K^2 := (sq_le_sq.mpr (by simpa only [abs_of_nonneg hK] using hβ n ω))
    have hv := mul_le_mul_of_nonneg_right hb (stepVariance s n).coe_nonneg
    simp only [finiteBrownianPenalty,finiteBrownianVariance,NNReal.coe_add,mul_add]
    linarith only [ih,hv]

/-- The finite-grid inverse likelihood moments are bounded uniformly by
the path-independent square-drift penalty. -/
theorem lintegral_inv_finiteBrownianLikelihood_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {ℱ : Filtration ℝ≥0 mΩ}
    (hBa : Adapted ℱ B)
    (hind : ∀ p q, p ≤ q → Indep
      (MeasurableSpace.comap (fun ω => B q ω - B p ω) inferInstance) (ℱ p) P)
    {s : ℕ → ℝ≥0} (hs : StrictMono s)
    {β : ℕ → Ω → ℝ} (hβ : ∀ i, Measurable[ℱ (s i)] (β i))
    {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ i ω, |β i ω| ≤ K) (n : ℕ) :
    (∫⁻ ω, (finiteBrownianLikelihood B s β n ω)⁻¹ ∂P) ≤
      ENNReal.ofReal (Real.exp (K^2*(finiteBrownianVariance s n : ℝ))) := by
  let βneg : ℕ → Ω → ℝ := fun i ω => -β i ω
  let C := ENNReal.ofReal (Real.exp (K^2*(finiteBrownianVariance s n : ℝ)))
  have hMeas : ∀ i, Measurable[ℱ (s i)] (βneg i) := fun i => (hβ i).neg
  have hW := (finiteBrownianLikelihood_measurable hBa hs.monotone hMeas n).mono (ℱ.le _) le_rfl
  have hN := lintegral_finiteBrownianLikelihood hB hBa hind hs hMeas n
    (f := fun _ => 1) measurable_const
  simp only [mul_one,lintegral_const,measure_univ] at hN
  calc
    _ ≤ ∫⁻ ω, C * finiteBrownianLikelihood B s βneg n ω ∂P := by
      apply lintegral_mono
      intro ω
      change (finiteBrownianLikelihood B s β n ω)⁻¹ ≤
        ENNReal.ofReal (Real.exp (K^2*(finiteBrownianVariance s n : ℝ))) * finiteBrownianLikelihood B s βneg n ω
      rw [finiteBrownianLikelihood_eq_exp B s β n ω,
        ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
        neg_finiteBrownianLogLikelihood, finiteBrownianLikelihood_eq_exp B s βneg n ω,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        linarith only [finiteBrownianPenalty_le s β hK hBound n ω]))
    _ = _ := by rw [lintegral_const_mul C hW,hN,mul_one]

/-- The variances of the actual deterministic Brownian steps telescope. -/
theorem finiteBrownianVariance_coe {s : ℕ → ℝ≥0} (hs : Monotone s) (n : ℕ) :
    (finiteBrownianVariance s n : ℝ) = (s n : ℝ)-(s 0 : ℝ) := by
  induction n with
  | zero => simp [finiteBrownianVariance]
  | succ n ih =>
    have h : (s n : ℝ) ≤ (s (n+1) : ℝ) := hs (Nat.le_succ n)
    simp only [finiteBrownianVariance,NNReal.coe_add,ih,stepVariance,coe_nndist,
      Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- A deterministic positive threshold splits a probability into its
likelihood-weighted part and the inverse-likelihood tail. -/
theorem measure_le_weighted_add_inv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Set Ω} (hA : MeasurableSet A)
    {W : Ω → ℝ≥0∞} (hW : Measurable W) {M : ℝ≥0∞} (hM0 : M ≠ 0) (hMtop : M ≠ ⊤) :
    P A ≤ M * (∫⁻ ω, W ω * A.indicator (fun _ => 1) ω ∂P) +
      M⁻¹ * (∫⁻ ω, (W ω)⁻¹ ∂P) := by
  have hInd : Measurable (A.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hA
  have hWInd : Measurable (fun ω => W ω * A.indicator (fun _ => (1 : ℝ≥0∞)) ω) := hW.mul hInd
  have h1 : (∫⁻ ω, M * (W ω * A.indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂P) =
      M * (∫⁻ ω, W ω * A.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) :=
    lintegral_const_mul M hWInd
  have h2 : (∫⁻ ω, M⁻¹ * (W ω)⁻¹ ∂P) = M⁻¹ * (∫⁻ ω, (W ω)⁻¹ ∂P) :=
    lintegral_const_mul M⁻¹ hW.inv
  have h3 : Measurable (fun ω => M * (W ω * A.indicator (fun _ => (1 : ℝ≥0∞)) ω)) :=
    measurable_const.mul hWInd
  rw [← lintegral_indicator_one hA, ← h1, ← h2, ← lintegral_add_left h3]
  apply lintegral_mono
  intro ω
  change A.indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
    M * (W ω * A.indicator (fun _ => (1 : ℝ≥0∞)) ω) + M⁻¹ * (W ω)⁻¹
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω,mul_one]
    by_cases hw : M⁻¹ ≤ W ω
    · calc
        1 = M * M⁻¹ := (ENNReal.mul_inv_cancel hM0 hMtop).symm
        _ ≤ M * W ω := mul_le_mul_of_nonneg_left hw bot_le
        _ ≤ _ := le_self_add
    · calc
        1 = M⁻¹ * M := (ENNReal.inv_mul_cancel hM0 hMtop).symm
        _ ≤ M⁻¹ * (W ω)⁻¹ := mul_le_mul_of_nonneg_left
          (by simpa using ENNReal.inv_le_inv.mpr (le_of_not_ge hw)) bot_le
        _ ≤ _ := le_add_self
  · rw [indicator_of_notMem hω]
    exact bot_le

/-- A uniform absolute-continuity bound for the actual unweighted law of the
finite-grid corrected endpoint. The free positive threshold permits
Gaussian-small events to be controlled uniformly in the partition. -/
theorem finiteBrownianCorrectedSum_event_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {ℱ : Filtration ℝ≥0 mΩ}
    (hBa : Adapted ℱ B)
    (hind : ∀ p q, p ≤ q → Indep
      (MeasurableSpace.comap (fun ω => B q ω - B p ω) inferInstance) (ℱ p) P)
    {s : ℕ → ℝ≥0} (hs : StrictMono s)
    {β : ℕ → Ω → ℝ} (hβ : ∀ i, Measurable[ℱ (s i)] (β i))
    {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ i ω, |β i ω| ≤ K)
    (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) {M : ℝ≥0∞} (hM0 : M ≠ 0) (hMtop : M ≠ ⊤) :
    Measure.map (finiteBrownianCorrectedSum B s β n) P A ≤
      M * gaussianReal 0 (finiteBrownianVariance s n) A +
      M⁻¹ * ENNReal.ofReal (Real.exp (K^2*(finiteBrownianVariance s n : ℝ))) := by
  let W := finiteBrownianLikelihood B s β n
  let X := finiteBrownianCorrectedSum B s β n
  have hX : Measurable X :=
    (finiteBrownianCorrectedSum_measurable hBa hs.monotone hβ n).mono (ℱ.le _) le_rfl
  have hW : Measurable W :=
    (finiteBrownianLikelihood_measurable hBa hs.monotone hβ n).mono (ℱ.le _) le_rfl
  have hw := measure_le_weighted_add_inv (P := P) (hX hA) hW hM0 hMtop
  have hTilt := lintegral_finiteBrownianLikelihood hB hBa hind hs hβ n
    (f := A.indicator (fun _ => 1)) (measurable_const.indicator hA)
  rw [show (∫⁻ z, A.indicator (fun _ => (1 : ℝ≥0∞)) z ∂gaussianReal 0 (finiteBrownianVariance s n)) =
    gaussianReal 0 (finiteBrownianVariance s n) A from lintegral_indicator_one hA] at hTilt
  change Measure.map X P A ≤ _
  rw [Measure.map_apply hX hA]
  have hEq : (X ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) =
      fun ω => A.indicator (fun _ => 1) (X ω) := rfl
  rw [hEq,show (∫⁻ ω, W ω * A.indicator (fun _ => 1) (X ω) ∂P) =
      gaussianReal 0 (finiteBrownianVariance s n) A from hTilt] at hw
  exact hw.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (lintegral_inv_finiteBrownianLikelihood_le hB hBa hind hs hβ hK hBound n) bot_le) _)

end InterlacingDiffusions.Stochastic.DriftTilt
