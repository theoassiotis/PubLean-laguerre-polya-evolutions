module

public import MatrixBougerol.JointMultiplicativeProduct
public import MatrixBougerol.ContinuousAdaptedPrimitive
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FunProp

/-! Actual continuous adapted Hermitian forcing, with no moment hypotheses. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousMatrixItoProduct
open MatrixBougerol.JointMultiplicativeProduct

namespace MatrixBougerol.HermitianForcingIntegral

variable {n Ω : Type*} [Fintype n] [DecidableEq n]

/-- The source's Hermitian noise direction for one variance-dt real Brownian coordinate. -/
noncomputable def hermitianDirection (a : n × n × Bool) : Matrix n n ℂ :=
  (Real.sqrt 2)⁻¹ • (NoiseAlgebra.direction a + (NoiseAlgebra.direction a)ᴴ)

omit [Fintype n] in
lemma hermitianDirection_isHermitian (a : n × n × Bool) :
    (hermitianDirection a).IsHermitian := by
  simp [hermitianDirection, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, add_comm]

noncomputable def forcingDiffusion (M : Matrix n n ℂ) (a : n × n × Bool) : Matrix n n ℂ :=
  M * hermitianDirection a * Mᴴ

noncomputable def forcingDrift (μ : ℝ) (M : Matrix n n ℂ) : Matrix n n ℂ :=
  (Real.sqrt 2 * μ) • (M * Mᴴ)

lemma forcingDiffusion_isHermitian (M : Matrix n n ℂ) (a : n × n × Bool) :
    (forcingDiffusion M a).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose M (hermitianDirection_isHermitian a)

/-- The symmetrized real-coordinate diffusion has exactly the source factor. -/
lemma forcingDiffusion_eq (M : Matrix n n ℂ) (a : n × n × Bool) :
    forcingDiffusion M a = (Real.sqrt 2)⁻¹ •
      (M * NoiseAlgebra.direction a * Mᴴ + M * (NoiseAlgebra.direction a)ᴴ * Mᴴ) := by
  simp [forcingDiffusion, hermitianDirection, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq n] in
lemma forcingDrift_isHermitian (μ : ℝ) (M : Matrix n n ℂ) :
    (forcingDrift μ M).IsHermitian := by
  simp [forcingDrift, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul]

lemma continuous_forcingDiffusion (a : n × n × Bool) :
    Continuous (fun M : Matrix n n ℂ => forcingDiffusion M a) := by
  exact (continuous_id.mul continuous_const).mul continuous_id.matrix_conjTranspose

omit [DecidableEq n] in
lemma continuous_forcingDrift (μ : ℝ) : Continuous (forcingDrift (n := n) μ) := by
  exact ((continuous_id : Continuous (fun M : Matrix n n ℂ => M)).mul
    continuous_id.matrix_conjTranspose).const_smul (Real.sqrt 2 * μ)

noncomputable def entry (r : Bool) (i j : n) (M : Matrix n n ℂ) : ℝ :=
  if r then (M i j).im else (M i j).re

omit [Fintype n] [DecidableEq n] in
lemma continuous_entry (r : Bool) (i j : n) : Continuous (entry r i j) := by
  cases r <;> unfold entry <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

omit [Fintype n] [DecidableEq n] in
lemma entry_adapted {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (A : ℝ≥0 → Ω → Matrix n n ℂ) (hAa : StronglyAdapted ℱ A) (r : Bool) (i j : n) :
    StronglyAdapted ℱ (fun t ω => entry r i j (A t ω)) :=
  fun t => (continuous_entry r i j).comp_stronglyMeasurable (hAa t)

omit [Fintype n] [DecidableEq n] in
lemma entry_continuous {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (A : ℝ≥0 → Ω → Matrix n n ℂ)
    (hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω)) (r : Bool) (i j : n) :
    ∀ᵐ ω ∂P, Continuous (fun t => entry r i j (A t ω)) :=
  hAc.mono fun _ h => (continuous_entry r i j).comp h

/-- Actual entrywise scalar integrals plus the canonical ordinary time primitive. -/
noncomputable def forcingIntegral
    {ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (K : ι → ℝ≥0 → Ω → Matrix n n ℂ) (D : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : ∀ a, StronglyAdapted ℱ (K a)) (_hDa : StronglyAdapted ℱ D)
    (hKc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => K a t ω))
    (_hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (t : ℝ≥0) (ω : Ω) : Matrix n n ℂ := fun i j =>
  ⟨(∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
      (fun u v => entry false i j (K a u v)) (entry_adapted ℱ _ (hKa a) false i j)
      (entry_continuous _ (hKc a) false i j) t ω) +
    adaptedTimePrimitive (fun u v => entry false i j (D u v)) t ω,
   (∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
      (fun u v => entry true i j (K a u v)) (entry_adapted ℱ _ (hKa a) true i j)
      (entry_continuous _ (hKc a) true i j) t ω) +
    adaptedTimePrimitive (fun u v => entry true i j (D u v)) t ω⟩

omit [DecidableEq n] in
/-- Arbitrary continuous adapted Hermitian coefficients produce a genuine Hermitian
continuous adapted process. This is a construction, without any SDE or law claim. -/
theorem forcingIntegral_spec
    {ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (K : ι → ℝ≥0 → Ω → Matrix n n ℂ) (D : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : ∀ a, StronglyAdapted ℱ (K a)) (hDa : StronglyAdapted ℱ D)
    (hKc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => K a t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (hKh : ∀ a t ω, (K a t ω).IsHermitian) (hDh : ∀ t ω, (D t ω).IsHermitian) :
    StronglyAdapted ℱ (forcingIntegral hB ℱ hBa hind K D hKa hDa hKc hDc) ∧
      ∀ᵐ ω ∂P, Continuous (fun t => forcingIntegral hB ℱ hBa hind K D hKa hDa hKc hDc t ω) ∧
        forcingIntegral hB ℱ hBa hind K D hKa hDa hKc hDc 0 ω = 0 ∧
        ∀ t, (forcingIntegral hB ℱ hBa hind K D hKa hDa hKc hDc t ω).IsHermitian := by
  classical
  let E := fun a r i j t ω => entry r i j (K a t ω)
  let V := fun r i j t ω => entry r i j (D t ω)
  let I := fun a r i j => continuousLocalIto (hB a) ℱ (hBa a) (hind a)
    (E a r i j) (entry_adapted ℱ _ (hKa a) r i j) (entry_continuous _ (hKc a) r i j)
  have hIa a r i j : StronglyAdapted ℱ (I a r i j) :=
    (continuousLocalIto_spec (hB a) ℱ (hBa a) (hind a) _ _ _).1
  have hIc a r i j : ∀ᵐ ω ∂P, Continuous (fun t => I a r i j t ω) :=
    (continuousLocalIto_spec (hB a) ℱ (hBa a) (hind a) _ _ _).2.1
  have hI0 a r i j : I a r i j 0 =ᵐ[P] 0 :=
    continuousLocalIto_zero_time (hB a) ℱ (hBa a) (hind a) _ _ _
  have hVa r i j := adaptedTimePrimitive_stronglyAdapted ℱ (V r i j) (entry_adapted ℱ D hDa r i j)
  have hVc r i j := (adaptedTimePrimitive_spec P (V r i j) (entry_continuous D hDc r i j)).2
  have heq a i j : I a false j i = I a false i j := by
    apply continuousLocalIto_eq_of_integrand_eq
    funext t ω
    have h := congrArg Complex.re (congrFun (congrFun (hKh a t ω).eq i) j)
    simpa [E, entry, Matrix.conjTranspose_apply] using h
  have hneg a i j : ∀ᵐ ω ∂P, ∀ t, I a true j i t ω + I a true i j t ω = 0 := by
    apply continuousLocalIto_add_eq_zero
    intro t ω
    have h := congrArg Complex.im (congrFun (congrFun (hKh a t ω).eq i) j)
    have hh : -((K a t ω j i).im) = (K a t ω i j).im := by
      simpa [Matrix.conjTranspose_apply] using h
    dsimp [E, entry]
    linarith
  have hVeq i j : V false j i = V false i j := by
    funext t ω
    have h := congrArg Complex.re (congrFun (congrFun (hDh t ω).eq i) j)
    simpa [V, entry, Matrix.conjTranspose_apply] using h
  have hVneg i j t ω : V true j i t ω = -V true i j t ω := by
    have h := congrArg Complex.im (congrFun (congrFun (hDh t ω).eq i) j)
    have hh : -((D t ω j i).im) = (D t ω i j).im := by
      simpa [Matrix.conjTranspose_apply] using h
    dsimp [V, entry]
    linarith
  have hVp i j : ∀ᵐ ω ∂P, ∀ t,
      adaptedTimePrimitive (V true j i) t ω = -adaptedTimePrimitive (V true i j) t ω := by
    filter_upwards [entry_continuous D hDc true j i, entry_continuous D hDc true i j] with ω hc hc'
    intro t
    rw [adaptedTimePrimitive_eq_integral _ ω hc,
      adaptedTimePrimitive_eq_integral _ ω hc', ← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => hVneg i j u.toNNReal ω
  have hmk : Continuous (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)) := by
    convert (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul
        (continuous_const : Continuous (fun _ : ℝ × ℝ => Complex.I))) using 1
    funext p
    apply Complex.ext <;> simp
  constructor
  · intro t
    let : MeasurableSpace Ω := ℱ t
    change StronglyMeasurable (fun ω => fun i j => forcingIntegral hB ℱ hBa hind K D hKa hDa hKc hDc t ω i j)
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (hmk.comp_stronglyMeasurable
      (((Finset.stronglyMeasurable_fun_sum _ (fun a _ => hIa a false i j t)).add (hVa false i j t)).prodMk
        ((Finset.stronglyMeasurable_fun_sum _ (fun a _ => hIa a true i j t)).add (hVa true i j t)))).measurable
  · filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun i => ae_all_iff.mpr (hIc a r i)))),
      ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun i => ae_all_iff.mpr (hI0 a r i)))),
      ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun i => ae_all_iff.mpr (hVc r i))),
      ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun i => ae_all_iff.mpr (hneg a i))),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hVp i))] with ω hc hz hvc hn hvp
    refine ⟨?_, ?_, ?_⟩
    · apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact hmk.comp (((continuous_finsetSum _ (fun a _ => hc a false i j)).add (hvc false i j)).prodMk
        ((continuous_finsetSum _ (fun a _ => hc a true i j)).add (hvc true i j)))
    · apply Matrix.ext
      intro i j
      apply Complex.ext
      · change (∑ a, I a false i j 0 ω) + adaptedTimePrimitive (V false i j) 0 ω = 0
        simp only [adaptedTimePrimitive_zero, Pi.zero_apply, add_zero]
        exact Finset.sum_eq_zero (fun a _ => hz a false i j)
      · change (∑ a, I a true i j 0 ω) + adaptedTimePrimitive (V true i j) 0 ω = 0
        simp only [adaptedTimePrimitive_zero, Pi.zero_apply, add_zero]
        exact Finset.sum_eq_zero (fun a _ => hz a true i j)
    · intro t
      apply Matrix.ext
      intro i j
      apply Complex.ext
      · change (∑ a, I a false j i t ω) + adaptedTimePrimitive (V false j i) t ω =
          (∑ a, I a false i j t ω) + adaptedTimePrimitive (V false i j) t ω
        simp only [heq, hVeq]
      · change -((∑ a, I a true j i t ω) + adaptedTimePrimitive (V true j i) t ω) =
          (∑ a, I a true i j t ω) + adaptedTimePrimitive (V true i j) t ω
        have hs : (∑ a, I a true j i t ω) = -(∑ a, I a true i j t ω) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro a _
          linarith [hn a i j t]
        rw [hs, hvp i j t]
        ring


omit [Fintype n] [DecidableEq n] in
/-- Every coordinate agrees simultaneously at all times with the actual local
Itô sum and the actual ordinary Lebesgue time integral. -/
theorem forcingIntegral_coordinate_eq
    {ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (K : ι → ℝ≥0 → Ω → Matrix n n ℂ) (D : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : ∀ a, StronglyAdapted ℱ (K a)) (hDa : StronglyAdapted ℱ D)
    (hKc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => K a t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω)) :
    ∀ᵐ ω ∂P, ∀ T r i j,
      entry r i j (forcingIntegral hB ℱ hBa hind K D hKa hDa hKc hDc T ω) =
        (∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
          (fun u v => entry r i j (K a u v)) (entry_adapted ℱ _ (hKa a) r i j)
          (entry_continuous _ (hKc a) r i j) T ω) +
        ∫ u in Ioc (0 : ℝ) (T : ℝ), entry r i j (D u.toNNReal ω) := by
  filter_upwards [hDc] with ω hc
  intro T r i j
  cases r with
  | false =>
    change _ + adaptedTimePrimitive (fun u v => entry false i j (D u v)) T ω = _
    rw [adaptedTimePrimitive_eq_integral _ ω ((continuous_entry false i j).comp hc)]
  | true =>
    change _ + adaptedTimePrimitive (fun u v => entry true i j (D u v)) T ω = _
    rw [adaptedTimePrimitive_eq_integral _ ω ((continuous_entry true i j).comp hc)]


section Source

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (μ : ℝ)
    (hMa : StronglyAdapted ℱ M) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))

/-- The actual interior forcing in Proposition 2.3: M(dB+dB†)M†/sqrt(2)
plus sqrt(2) μ M M† dt, interpreted in real Brownian coordinates. -/
noncomputable def sourceForcingIntegral : ℝ≥0 → Ω → Matrix n n ℂ :=
  forcingIntegral hB ℱ hBa hind
    (fun a t ω => forcingDiffusion (M t ω) a) (fun t ω => forcingDrift μ (M t ω))
    (fun a t => (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMa t))
    (fun t => (continuous_forcingDrift μ).comp_stronglyMeasurable (hMa t))
    (fun a => hMc.mono fun _ hc => (continuous_forcingDiffusion a).comp hc)
    (hMc.mono fun _ hc => (continuous_forcingDrift μ).comp hc)

/-- No moment or deterministic bound is required for constructing the paper's
interior forcing. All-time Hermiticity holds on the same event as continuity. -/
theorem sourceForcingIntegral_spec :
    StronglyAdapted ℱ (sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc) ∧
      ∀ᵐ ω ∂P, Continuous (fun t => sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc t ω) ∧
        sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc 0 ω = 0 ∧
        ∀ t, (sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc t ω).IsHermitian := by
  exact forcingIntegral_spec hB ℱ hBa hind
    (fun a t ω => forcingDiffusion (M t ω) a) (fun t ω => forcingDrift μ (M t ω))
    (fun a t => (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMa t))
    (fun t => (continuous_forcingDrift μ).comp_stronglyMeasurable (hMa t))
    (fun a => hMc.mono fun _ hc => (continuous_forcingDiffusion a).comp hc)
    (hMc.mono fun _ hc => (continuous_forcingDrift μ).comp hc)
    (fun a t ω => forcingDiffusion_isHermitian (M t ω) a)
    (fun t ω => forcingDrift_isHermitian μ (M t ω))

/-- A general deterministic Hermitian initial matrix may be added before the
outer multiplicative conjugation in the source's variation-of-constants formula. -/
theorem sourceForcingIntegral_add_initial_spec (X₀ : Matrix n n ℂ) (hX₀ : X₀.IsHermitian) :
    StronglyAdapted ℱ (fun t ω => X₀ + sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc t ω) ∧
      ∀ᵐ ω ∂P, Continuous (fun t => X₀ + sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc t ω) ∧
        X₀ + sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc 0 ω = X₀ ∧
        ∀ t, (X₀ + sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc t ω).IsHermitian := by
  obtain ⟨ha, hc⟩ := sourceForcingIntegral_spec hB ℱ hBa hind M μ hMa hMc
  refine ⟨fun t => stronglyMeasurable_const.add (ha t), ?_⟩
  filter_upwards [hc] with ω hω
  exact ⟨continuous_const.add hω.1, by rw [hω.2.1, add_zero], fun t => hX₀.add (hω.2.2 t)⟩

end Source

end MatrixBougerol.HermitianForcingIntegral
