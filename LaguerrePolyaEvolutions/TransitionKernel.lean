module

public import LaguerrePolyaEvolutions.DeterminingMeasures
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.Semicontinuity.Basic

/-! Borel recovery of a probability kernel from countably many rational product moments. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set BoundedContinuousFunction
open scoped BigOperators ComplexConjugate Pointwise Topology

namespace LaguerrePolyaEvolutions

/-- Scalar bounded-continuous integrals depend continuously on the weak probability law. -/
theorem continuous_probability_integral_rclike {C 𝕜 : Type*} [MeasurableSpace C]
    [TopologicalSpace C] [OpensMeasurableSpace C] [RCLike 𝕜] (f : C →ᵇ 𝕜) :
    Continuous (fun ρ : ProbabilityMeasure C => ∫ x, f x ∂ρ) := by
  have hr := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (RCLike.reCLM.compLeftContinuousBounded C f)
  have hi := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (RCLike.imCLM.compLeftContinuousBounded C f)
  have h := (RCLike.continuous_ofReal.comp hr).add
    ((RCLike.continuous_ofReal.comp hi).mul
      (continuous_const : Continuous (fun _ : ProbabilityMeasure C => (RCLike.I : 𝕜))))
  convert h using 1
  funext ρ
  change (∫ x, f x ∂ρ) = (RCLike.ofReal (∫ x, RCLike.re (f x) ∂ρ) : 𝕜) +
    RCLike.ofReal (∫ x, RCLike.im (f x) ∂ρ) * RCLike.I
  rw [integral_re (f.integrable (ρ : Measure C)), integral_im (f.integrable (ρ : Measure C)),
    RCLike.re_add_im]

/-- The weak Borel structure on probability measures makes all Borel set evaluations measurable.
This is proved from Portmanteau on open sets and the checked Giry π-system theorem. -/
theorem measurable_probability_toMeasure_weakBorel {C : Type*} [MeasurableSpace C]
    [TopologicalSpace C] [BorelSpace C] [HasOuterApproxClosed C] :
    @Measurable (ProbabilityMeasure C) (Measure C) (borel (ProbabilityMeasure C))
      inferInstance (fun ρ => (ρ : Measure C)) := by
  let : MeasurableSpace (ProbabilityMeasure C) := borel (ProbabilityMeasure C)
  let : BorelSpace (ProbabilityMeasure C) := ⟨rfl⟩
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {U : Set C | IsOpen U}) (BorelSpace.measurable_eq (α := C)) isPiSystem_isOpen
  intro U hU
  apply LowerSemicontinuous.measurable
  rw [lowerSemicontinuous_iff_le_liminf]
  intro ρ
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hU

/-- Compact-ambient kernel recovery. Only product moments of the candidate laws are assumed
measurable; measurability of the laws themselves is a conclusion. -/
theorem measurable_lawFamily_of_compact_products
    {A S C ι 𝕜 : Type*} [MeasurableSpace A] [MeasurableSpace S]
    [TopologicalSpace C] [PolishSpace C] [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
    [Countable ι] [RCLike 𝕜]
    (e : S → C) (he : MeasurableEmbedding e)
    (v : ι → C →ᵇ 𝕜) (hsep : Function.Injective (fun x : C => fun i => v i x))
    (hstar : ∀ i, ∃ j, star (v i) = v j)
    (laws : A → ProbabilityMeasure S)
    (hmom : ∀ (n : ℕ) (q : Fin n → ι), Measurable
      (fun a => ∫ s, (∏ i, v (q i)) (e s) ∂(laws a))) :
    Measurable (fun a => (laws a : Measure S)) := by
  let J := Σ n : ℕ, Fin n → ι
  let M : ProbabilityMeasure C → J → 𝕜 := fun ρ j => ∫ x, (∏ i, v (j.2 i)) x ∂ρ
  have hMc : Continuous M := continuous_pi fun j => continuous_probability_integral_rclike _
  have hMi : Function.Injective M := by
    intro ρ τ heq
    apply ProbabilityMeasure.toMeasure_injective
    apply measure_eq_of_finite_products v hsep hstar
    intro n q
    exact congrFun heq ⟨n, q⟩
  let T : A → ProbabilityMeasure C := fun a => (laws a).map e
  let : MeasurableSpace (ProbabilityMeasure C) := borel (ProbabilityMeasure C)
  let : BorelSpace (ProbabilityMeasure C) := ⟨rfl⟩
  have hM : MeasurableEmbedding M := (hMc.isClosedEmbedding hMi).measurableEmbedding
  have hMT : Measurable (M ∘ T) := by
    apply Measurable.of_eval
    intro j
    have heq (a : A) : M (T a) j = ∫ s, (∏ i, v (j.2 i)) (e s) ∂(laws a) := by
      dsimp [M, T]
      rw [integral_map he.measurable.aemeasurable
        ((∏ i, v (j.2 i)).continuous.aestronglyMeasurable)]
    simpa only [Function.comp_def, heq] using hmom j.1 j.2
  have hT : Measurable T := hM.measurable_comp_iff.mp hMT
  have hTmeasure : Measurable (fun a => (T a : Measure C)) :=
    measurable_probability_toMeasure_weakBorel.comp hT
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have h := (Measure.measurable_coe (he.measurableSet_image.mpr hB)).comp hTmeasure
  have heq (a : A) : (T a : Measure C) (e '' B) = (laws a : Measure S) B := by
    dsimp [T]
    rw [he.map_apply, he.injective.preimage_image]
  simpa only [Function.comp_def, heq] using h

/-- Countably many bounded, separating, conjugation-stable probes recover the Borel probability
law from measurable finite-product moments. Compactification is constructed inside the proof. -/
theorem measurable_lawFamily_of_bounded_products
    {A S ι 𝕜 : Type*} [MeasurableSpace A] [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] [Countable ι] [RCLike 𝕜]
    [PolishSpace 𝕜] [ProperSpace 𝕜]
    (p : ι → S →ᵇ 𝕜) (hp : ∀ i s, ‖p i s‖ ≤ 1)
    (hsep : Function.Injective (fun s : S => fun i => p i s))
    (hstar : ∀ i, ∃ j, star (p i) = p j)
    (laws : A → ProbabilityMeasure S)
    (hmom : ∀ (n : ℕ) (q : Fin n → ι), Measurable
      (fun a => ∫ s, (∏ i, p (q i)) s ∂(laws a))) :
    Measurable (fun a => (laws a : Measure S)) := by
  let Ball := Metric.closedBall (0 : 𝕜) 1
  let Cube := ι → Ball
  let : PolishSpace Ball := Metric.isClosed_closedBall.polishSpace
  let pbar : S → Cube := fun s i => ⟨p i s, by
    change dist (p i s) 0 ≤ 1
    simpa only [dist_zero_right] using hp i s⟩
  have hpc : Continuous pbar := continuous_pi fun i => (p i).continuous.subtype_mk _
  have hpi : Function.Injective pbar := by
    intro x y heq
    apply hsep
    funext i
    exact congrArg Subtype.val (congrFun heq i)
  let C := closure (range pbar)
  let : PolishSpace C := isClosed_closure.polishSpace
  let : CompactSpace C := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let e : S → C := fun s => ⟨pbar s, subset_closure (mem_range_self s)⟩
  have hec : Continuous e := hpc.subtype_mk _
  have hei : Function.Injective e := fun _ _ h => hpi (congrArg Subtype.val h)
  have he : MeasurableEmbedding e := hec.measurableEmbedding hei
  let v : ι → C →ᵇ 𝕜 := fun i => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ((x.1 i : Ball) : 𝕜))
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)) 1
    (fun x => by
      have hx := (x.1 i).2
      change dist (((x.1 i : Ball) : 𝕜)) 0 ≤ 1 at hx
      simpa only [dist_zero_right] using hx)
  have hvsep : Function.Injective (fun x : C => fun i => v i x) := by
    intro x y hxy
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrFun hxy i
  have hvstar (i : ι) : ∃ j, star (v i) = v j := by
    obtain ⟨j, hj⟩ := hstar i
    have hbase : EqOn (fun x : Cube => star ((x i : Ball) : 𝕜))
        (fun x : Cube => ((x j : Ball) : 𝕜)) (range pbar) := by
      rintro x ⟨s, rfl⟩
      exact congrFun (congrArg DFunLike.coe hj) s
    have hclosure := hbase.closure
      (continuous_subtype_val.comp (continuous_apply i)).star
      (continuous_subtype_val.comp (continuous_apply j))
    refine ⟨j, BoundedContinuousFunction.ext fun x => ?_⟩
    exact hclosure x.2
  apply measurable_lawFamily_of_compact_products e he v hvsep hvstar laws
  intro n q
  have heval (s : S) : (∏ i, v (q i)) (e s) = (∏ i, p (q i)) s := by
    simp only [BoundedContinuousFunction.prod_apply]
    rfl
  simpa only [heval] using hmom n q

/-- Measurable positive rational product moments imply measurability of the candidate laws. -/
theorem measurable_positive_lawFamily {A : Type*} [MeasurableSpace A]
    (laws : A → ProbabilityMeasure EPlus)
    (hmom : ∀ (n : ℕ) (q : Fin n → PositiveRational), Measurable
      (fun a => ∫ g, positiveProductProbe g (fun i => ((q i).1 : ℝ)) ∂(laws a))) :
    Measurable (fun a => (laws a : Measure EPlus)) := by
  apply measurable_lawFamily_of_bounded_products boundedPositiveRationalProbe
  · intro q g
    rw [boundedPositiveRationalProbe_apply,
      Real.norm_of_nonneg (positiveProbe_pos g _ (Rat.cast_nonneg.mpr q.2.le)).le]
    exact positiveProbe_le_one g _ (Rat.cast_nonneg.mpr q.2.le)
  · intro f g hfg
    exact injective_positiveRationalProbes hfg
  · intro q
    exact ⟨q, BoundedContinuousFunction.ext fun g => by simp⟩
  · intro n q
    simpa only [BoundedContinuousFunction.prod_apply, boundedPositiveRationalProbe_apply,
      positiveProductProbe] using hmom n q

/-- Measurable nonzero rational signed product moments imply measurability of candidate laws. -/
theorem measurable_signed_lawFamily {A : Type*} [MeasurableSpace A]
    (laws : A → ProbabilityMeasure E)
    (hmom : ∀ (n : ℕ) (q : Fin n → NonzeroRational), Measurable
      (fun a => ∫ g, signedProductProbe g (fun i => ((q i).1 : ℝ)) ∂(laws a))) :
    Measurable (fun a => (laws a : Measure E)) := by
  apply measurable_lawFamily_of_bounded_products boundedSignedRationalProbe
  · intro q g
    exact norm_signedProbe_le_one g (q.1 : ℝ)
  · intro f g hfg
    exact injective_signedRationalProbes hfg
  · intro q
    let qneg : NonzeroRational := ⟨-q.1, neg_ne_zero.mpr q.2⟩
    refine ⟨qneg, BoundedContinuousFunction.ext fun g => ?_⟩
    change star (signedProbe g (q.1 : ℝ)) = signedProbe g ((-q.1 : ℚ) : ℝ)
    rw [Rat.cast_neg, signedProbe_neg]
  · intro n q
    simpa only [BoundedContinuousFunction.prod_apply, boundedSignedRationalProbe_apply,
      signedProductProbe] using hmom n q

/-- Borel Markov-kernel recovery for the positive rational product class. A matching probability
law is only assumed to exist separately at every state; no measurable choice is assumed. -/
theorem exists_positive_transitionKernel {A : Type*} [MeasurableSpace A]
    (F : (n : ℕ) → (Fin n → PositiveRational) → A → ℝ)
    (hF : ∀ n q, Measurable (F n q))
    (hrealize : ∀ a, ∃ ρ : ProbabilityMeasure EPlus,
      ∀ n q, (∫ g, positiveProductProbe g (fun i => ((q i).1 : ℝ)) ∂ρ) = F n q a) :
    ∃ κ : Kernel A EPlus, IsMarkovKernel κ ∧
      ∀ a n q, (∫ g, positiveProductProbe g (fun i => ((q i).1 : ℝ)) ∂(κ a)) = F n q a := by
  let laws : A → ProbabilityMeasure EPlus := fun a => Classical.choose (hrealize a)
  have hmatch (a : A) : ∀ n q,
      (∫ g, positiveProductProbe g (fun i => ((q i).1 : ℝ)) ∂(laws a)) = F n q a :=
    Classical.choose_spec (hrealize a)
  have hmeas : Measurable (fun a => (laws a : Measure EPlus)) :=
    measurable_positive_lawFamily laws (fun n q => by simpa only [hmatch] using hF n q)
  let κ : Kernel A EPlus := ⟨fun a => (laws a : Measure EPlus), hmeas⟩
  refine ⟨κ, ⟨fun a => ?_⟩, fun a n q => hmatch a n q⟩
  change IsProbabilityMeasure (laws a : Measure EPlus)
  infer_instance

/-- Borel Markov-kernel recovery for the signed rational product class, from statewise existence
of matching laws and measurable product moments. -/
theorem exists_signed_transitionKernel {A : Type*} [MeasurableSpace A]
    (F : (n : ℕ) → (Fin n → NonzeroRational) → A → ℂ)
    (hF : ∀ n q, Measurable (F n q))
    (hrealize : ∀ a, ∃ ρ : ProbabilityMeasure E,
      ∀ n q, (∫ g, signedProductProbe g (fun i => ((q i).1 : ℝ)) ∂ρ) = F n q a) :
    ∃ κ : Kernel A E, IsMarkovKernel κ ∧
      ∀ a n q, (∫ g, signedProductProbe g (fun i => ((q i).1 : ℝ)) ∂(κ a)) = F n q a := by
  let laws : A → ProbabilityMeasure E := fun a => Classical.choose (hrealize a)
  have hmatch (a : A) : ∀ n q,
      (∫ g, signedProductProbe g (fun i => ((q i).1 : ℝ)) ∂(laws a)) = F n q a :=
    Classical.choose_spec (hrealize a)
  have hmeas : Measurable (fun a => (laws a : Measure E)) :=
    measurable_signed_lawFamily laws (fun n q => by simpa only [hmatch] using hF n q)
  let κ : Kernel A E := ⟨fun a => (laws a : Measure E), hmeas⟩
  refine ⟨κ, ⟨fun a => ?_⟩, fun a n q => hmatch a n q⟩
  change IsProbabilityMeasure (laws a : Measure E)
  infer_instance

/-- The recovered positive transition kernel is uniquely specified by the product moments. -/
theorem existsUnique_positive_transitionKernel {A : Type*} [MeasurableSpace A]
    (F : (n : ℕ) → (Fin n → PositiveRational) → A → ℝ)
    (hF : ∀ n q, Measurable (F n q))
    (hrealize : ∀ a, ∃ ρ : ProbabilityMeasure EPlus,
      ∀ n q, (∫ g, positiveProductProbe g (fun i => ((q i).1 : ℝ)) ∂ρ) = F n q a) :
    ∃! κ : Kernel A EPlus, IsMarkovKernel κ ∧
      ∀ a n q, (∫ g, positiveProductProbe g (fun i => ((q i).1 : ℝ)) ∂(κ a)) = F n q a := by
  obtain ⟨κ, hκ, hmatch⟩ := exists_positive_transitionKernel F hF hrealize
  refine ⟨κ, ⟨hκ, hmatch⟩, ?_⟩
  intro η hη
  let : IsMarkovKernel κ := hκ
  let : IsMarkovKernel η := hη.1
  apply Kernel.ext
  intro a
  apply positiveMeasure_eq_of_rational_product_integrals
  intro n q
  exact (hη.2 a n q).trans (hmatch a n q).symm

/-- The recovered signed transition kernel is uniquely specified by the product moments. -/
theorem existsUnique_signed_transitionKernel {A : Type*} [MeasurableSpace A]
    (F : (n : ℕ) → (Fin n → NonzeroRational) → A → ℂ)
    (hF : ∀ n q, Measurable (F n q))
    (hrealize : ∀ a, ∃ ρ : ProbabilityMeasure E,
      ∀ n q, (∫ g, signedProductProbe g (fun i => ((q i).1 : ℝ)) ∂ρ) = F n q a) :
    ∃! κ : Kernel A E, IsMarkovKernel κ ∧
      ∀ a n q, (∫ g, signedProductProbe g (fun i => ((q i).1 : ℝ)) ∂(κ a)) = F n q a := by
  obtain ⟨κ, hκ, hmatch⟩ := exists_signed_transitionKernel F hF hrealize
  refine ⟨κ, ⟨hκ, hmatch⟩, ?_⟩
  intro η hη
  let : IsMarkovKernel κ := hκ
  let : IsMarkovKernel η := hη.1
  apply Kernel.ext
  intro a
  apply signedMeasure_eq_of_rational_product_integrals
  intro n q
  exact (hη.2 a n q).trans (hmatch a n q).symm

end LaguerrePolyaEvolutions
