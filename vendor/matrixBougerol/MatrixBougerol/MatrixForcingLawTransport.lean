module

public import MatrixBougerol.HermitianForcingIntegral
public import MatrixBougerol.JointSourceMatrices
public import MatrixBougerol.CanonicalItoLawTransport
public import MatrixBougerol.PicardLawTransportMaps

/-! Actual source forcing preserves joint multiplicative/driver path laws.
The stochastic integrals are transported by their actual uniform left sums;
the ordinary primitives are literal measurable limsup maps. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.HermitianForcingIntegral
open MatrixBougerol.CanonicalItoLawTransport MatrixBougerol.PicardLawTransportMaps

namespace MatrixBougerol.MatrixForcingLawTransport

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev Coordinate (n : Type*) := n × n × Bool
abbrev RetainedIndex (n : Type*) := ℝ≥0 × Coordinate n
abbrev ObservationIndex (n : Type*) := ((Coordinate n × Coordinate n) × ℝ≥0) ⊕ RetainedIndex n

noncomputable def retainedMatrix (f : RetainedIndex n → ℝ) (t : ℝ≥0) : Matrix n n ℂ :=
  MultiplicativeCoordinates.matrixOfCoordinates (fun c => f (t,c))

omit [DecidableEq n] in
lemma measurable_retainedMatrix_path :
    Measurable (fun f : RetainedIndex n → ℝ => retainedMatrix f) := by
  apply Measurable.of_eval
  intro t
  exact JointSourceMatrices.continuous_matrixOfCoordinates.measurable.comp
    (Measurable.of_eval fun c => measurable_pi_apply _)

noncomputable def forcingInput (z : (ℝ≥0 → Matrix n n ℂ) × ((Coordinate n × ℝ≥0) → ℝ)) :
    ((Coordinate n × Coordinate n) → ℝ≥0 → ℝ) ×
      ((Coordinate n × Coordinate n) → ℝ≥0 → ℝ) × (RetainedIndex n → ℝ) :=
  (fun p t => z.2 (p.2,t),
    fun p t => entry p.1.2.2 p.1.1 p.1.2.1 (forcingDiffusion (z.1 t) p.2),
    fun p => entry p.2.2.2 p.2.1 p.2.2.1 (z.1 p.1))

lemma measurable_forcingInput : Measurable (forcingInput (n := n)) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun p => Measurable.of_eval fun t =>
      (measurable_pi_apply _).comp measurable_snd
  · apply Measurable.prodMk
    · exact Measurable.of_eval fun p => Measurable.of_eval fun t =>
        ((continuous_entry p.1.2.2 p.1.1 p.1.2.1).comp (continuous_forcingDiffusion p.2)).measurable.comp
          ((measurable_pi_apply t).comp measurable_fst)
    · exact Measurable.of_eval fun p =>
        (continuous_entry p.2.2.2 p.2.1 p.2.2.1).measurable.comp
          ((measurable_pi_apply p.1).comp measurable_fst)

noncomputable def forcingOutput (μ : ℝ) (f : ObservationIndex n → ℝ) :
    (ℝ≥0 → Matrix n n ℂ) × (ℝ≥0 → Matrix n n ℂ) :=
  ((fun t i j =>
    ⟨(∑ a : Coordinate n, f (.inl (((i,j,false),a),t))) +
      adaptedTimePrimitive (fun u (g : ObservationIndex n → ℝ) =>
        entry false i j (forcingDrift μ (retainedMatrix (fun p => g (.inr p)) u))) t f,
     (∑ a : Coordinate n, f (.inl (((i,j,true),a),t))) +
      adaptedTimePrimitive (fun u (g : ObservationIndex n → ℝ) =>
        entry true i j (forcingDrift μ (retainedMatrix (fun p => g (.inr p)) u))) t f⟩),
    retainedMatrix (fun p => f (.inr p)))

omit [DecidableEq n] in
lemma measurable_forcingOutput (μ : ℝ) : Measurable (forcingOutput (n := n) μ) := by
  have hret : Measurable (fun f : ObservationIndex n → ℝ =>
      retainedMatrix (fun p => f (.inr p))) :=
    measurable_retainedMatrix_path.comp (Measurable.of_eval fun p : RetainedIndex n =>
      (measurable_pi_apply (Sum.inr p) : Measurable (fun f : ObservationIndex n → ℝ => f (Sum.inr p))))
  have hd (r : Bool) (i j : n) (t : ℝ≥0) : Measurable (fun f : ObservationIndex n → ℝ =>
      adaptedTimePrimitive (fun u (g : ObservationIndex n → ℝ) =>
        entry r i j (forcingDrift μ (retainedMatrix (fun p => g (.inr p)) u))) t f) := by
    apply Measurable.limsup
    intro k
    apply Finset.measurable_fun_sum
    intro a ha
    apply Measurable.mul_const
    exact ((continuous_entry r i j).comp (continuous_forcingDrift μ)).measurable.comp
      ((measurable_pi_apply _).comp hret)
  have hmk : Continuous (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)) := by
    convert (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul
        (continuous_const : Continuous (fun _ : ℝ × ℝ => Complex.I))) using 1
    funext p
    apply Complex.ext <;> simp
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro t
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    have hs (r : Bool) : Measurable (fun f : ObservationIndex n → ℝ =>
        ∑ a : Coordinate n, f (.inl (((i,j,r),a),t))) :=
      Finset.measurable_fun_sum _ fun a _ => measurable_pi_apply _
    exact hmk.measurable.comp (((hs false).add (hd false i j t)).prodMk
      ((hs true).add (hd true i j t)))
  · exact hret

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Coordinate n → ℝ≥0 → Ω → ℝ}

noncomputable def actualObservation
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (ω : Ω) : ObservationIndex n → ℝ :=
  fun z => itoObservation (fun p : Coordinate n × Coordinate n => hB p.2) ℱ
    (fun p => hBa p.2) (fun p => hind p.2)
    (fun p t ω => entry p.1.2.2 p.1.1 p.1.2.1 (forcingDiffusion (M t ω) p.2))
    (fun p t => ((continuous_entry p.1.2.2 p.1.1 p.1.2.1).comp
      (continuous_forcingDiffusion p.2)).comp_stronglyMeasurable (hMa t))
    (fun p => hMc.mono fun _ h => ((continuous_entry p.1.2.2 p.1.1 p.1.2.1).comp
      (continuous_forcingDiffusion p.2)).comp h)
    (fun (p : RetainedIndex n) ω => entry p.2.2.2 p.2.1 p.2.2.1 (M p.1 ω)) z ω

lemma forcingOutput_actual
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (μ : ℝ) (ω : Ω) :
    forcingOutput μ (actualObservation hB ℱ hBa hind M hMa hMc ω) =
      ((fun t => sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc t ω), fun t => M t ω) := by
  apply Prod.ext
  · funext t i j
    apply Complex.ext <;> rfl
  · funext t i j
    rfl

/-- Actual forcing integrals retain the same whole-path law, jointly with
M, whenever the full pair (M,B) has the same law across actual Brownian models.
No integrability or state bound is required. -/
theorem sourceForcingIntegral_joint_identDistrib
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {C : Coordinate n → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (hC : ∀ a, IsBrownianReal (C a) Q) (𝒢 : Filtration ℝ≥0 mΩ')
    (hCa : ∀ a, StronglyAdapted 𝒢 (C a))
    (hinc : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C a t ω - C a s ω) inferInstance) (𝒢 s) Q)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (N : ℝ≥0 → Ω' → Matrix n n ℂ)
    (hMa : StronglyAdapted ℱ M) (hNa : StronglyAdapted 𝒢 N)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hNc : ∀ᵐ ω ∂Q, Continuous (fun t => N t ω)) (μ : ℝ)
    (hpaths : IdentDistrib
      (fun ω => ((fun t => M t ω), (fun p : Coordinate n × ℝ≥0 => B p.1 p.2 ω)))
      (fun ω => ((fun t => N t ω), (fun p : Coordinate n × ℝ≥0 => C p.1 p.2 ω))) P Q) :
    IdentDistrib
      (fun ω => ((fun t => sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc t ω), fun t => M t ω))
      (fun ω => ((fun t => sourceForcingIntegral hC 𝒢 hCa hinc N μ hNa hNc t ω), fun t => N t ω)) P Q := by
  have hi := hpaths.comp measurable_forcingInput
  have ho := continuousLocalIto_joint_path_identDistrib
    (fun p : Coordinate n × Coordinate n => hB p.2) ℱ (fun p => hBa p.2) (fun p => hind p.2)
    (fun p : Coordinate n × Coordinate n => hC p.2) 𝒢 (fun p => hCa p.2) (fun p => hinc p.2)
    (fun p t ω => entry p.1.2.2 p.1.1 p.1.2.1 (forcingDiffusion (M t ω) p.2))
    (fun p t => ((continuous_entry p.1.2.2 p.1.1 p.1.2.1).comp
      (continuous_forcingDiffusion p.2)).comp_stronglyMeasurable (hMa t))
    (fun p => hMc.mono fun _ h => ((continuous_entry p.1.2.2 p.1.1 p.1.2.1).comp
      (continuous_forcingDiffusion p.2)).comp h)
    (fun p t ω => entry p.1.2.2 p.1.1 p.1.2.1 (forcingDiffusion (N t ω) p.2))
    (fun p t => ((continuous_entry p.1.2.2 p.1.1 p.1.2.1).comp
      (continuous_forcingDiffusion p.2)).comp_stronglyMeasurable (hNa t))
    (fun p => hNc.mono fun _ h => ((continuous_entry p.1.2.2 p.1.1 p.1.2.1).comp
      (continuous_forcingDiffusion p.2)).comp h)
    (fun (p : RetainedIndex n) ω => entry p.2.2.2 p.2.1 p.2.2.1 (M p.1 ω))
    (fun (p : RetainedIndex n) ω => entry p.2.2.2 p.2.1 p.2.2.1 (N p.1 ω)) hi
  have hlaw := ho.comp (measurable_forcingOutput μ)
  have heM : (fun ω => forcingOutput μ (actualObservation hB ℱ hBa hind M hMa hMc ω)) =
      fun ω => ((fun t => sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc t ω), fun t => M t ω) :=
    funext fun ω => forcingOutput_actual hB ℱ hBa hind M hMa hMc μ ω
  have heN : (fun ω => forcingOutput μ (actualObservation hC 𝒢 hCa hinc N hNa hNc ω)) =
      fun ω => ((fun t => sourceForcingIntegral hC 𝒢 hCa hinc N μ hNa hNc t ω), fun t => N t ω) :=
    funext fun ω => forcingOutput_actual hC 𝒢 hCa hinc N hNa hNc μ ω
  change IdentDistrib
    (fun ω => forcingOutput μ (actualObservation hB ℱ hBa hind M hMa hMc ω))
    (fun ω => forcingOutput μ (actualObservation hC 𝒢 hCa hinc N hNa hNc ω)) P Q at hlaw
  rw [heM, heN] at hlaw
  exact hlaw

end MatrixBougerol.MatrixForcingLawTransport
