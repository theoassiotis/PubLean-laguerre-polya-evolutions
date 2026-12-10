module

public import HuaPickrell.BrownianFuture
public import HuaPickrell.BrownianBasis
public import LaguerreEvolution.Internal.ScalarBrownianConstruction
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Measurable endpoint evaluators assemble actual transition kernels. The law
of the entire Brownian field is fixed by its scalar finite-dimensional laws,
independently of the supplied probability space and its universe. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace HuaPickrell.EndpointSemigroup

set_option backward.isDefEq.respectTransparency false

abbrev BrownianField (n : ℕ) := Time → Fin n → ℝ

variable {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def field (D : BrownianBasis n Ω μ) (ω : Ω) : BrownianField n := fun t i => D.B i t ω

def futureField (D : BrownianBasis n Ω μ) (r : Time) (ω : Ω) : BrownianField n :=
  fun t i => D.B i (r + t) ω - D.B i r ω

omit [IsProbabilityMeasure μ] in
lemma measurable_field (D : BrownianBasis n Ω μ) : Measurable (field D) := by
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro i
  exact ((D.adapted i t).mono (D.filtration.le t)).measurable

omit [IsProbabilityMeasure μ] in
lemma measurable_futureField (D : BrownianBasis n Ω μ) (r : Time) :
    Measurable (futureField D r) := by
  apply Measurable.of_eval
  intro t
  exact BrownianFuture.vector_measurable D r t

omit [IsProbabilityMeasure μ] in
/-- Scalar path laws agree across arbitrary probability-space universes. -/
theorem scalar_field_identDistrib (D : BrownianBasis n Ω μ) (E : BrownianBasis n Ξ ν) (i : Fin n) :
    IdentDistrib (fun ω (t : Time) => D.B i t ω) (fun ξ (t : Time) => E.B i t ξ) μ ν := by
  have hD : Measurable (fun ω (t : Time) => D.B i t ω) :=
    Measurable.of_eval fun t => ((D.adapted i t).mono (D.filtration.le t)).measurable
  have hE : Measurable (fun ξ (t : Time) => E.B i t ξ) :=
    Measurable.of_eval fun t => ((E.adapted i t).mono (E.filtration.le t)).measurable
  refine ⟨hD.aemeasurable, hE.aemeasurable, ?_⟩
  have hfinite (I : Finset Time) :
      μ.map (fun ω => I.restrict (fun t => D.B i t ω)) =
        ν.map (fun ξ => I.restrict (fun t => E.B i t ξ)) :=
    ((D.brownian i).hasLaw I).map_eq.trans ((E.brownian i).hasLaw I).map_eq.symm
  have hproj := isProjectiveLimit_map (P := μ) hD.aemeasurable
  simp_rw [hfinite] at hproj
  exact hproj.unique (isProjectiveLimit_map (P := ν) hE.aemeasurable)

omit [IsProbabilityMeasure μ] in
/-- Independence of coordinate paths gives the full field law. -/
theorem field_identDistrib (D : BrownianBasis n Ω μ) (E : BrownianBasis n Ξ ν) :
    IdentDistrib (field D) (field E) μ ν := by
  have h := IdentDistrib.pi (scalar_field_identDistrib D E) D.independentPaths E.independentPaths
  have ht : Measurable (fun f : Fin n → Time → ℝ => fun t i => f i t) := by fun_prop
  exact h.comp ht

noncomputable def referenceMeasure (n : ℕ) : Measure (Fin n → Time → ℝ) :=
  Measure.pi fun _ : Fin n => LaguerreGeneral.Internal.ScalarBrownianConstruction.measure

instance referenceMeasure_probability (n : ℕ) : IsProbabilityMeasure (referenceMeasure n) := by
  unfold referenceMeasure
  infer_instance

noncomputable def referenceBasis (n : ℕ) : BrownianBasis n (Fin n → Time → ℝ) (referenceMeasure n) :=
  BrownianBasis.ofScalar n
    LaguerreGeneral.Internal.ScalarBrownianConstruction.isBrownianReal_process
    LaguerreGeneral.Internal.ScalarBrownianConstruction.measurable_process

/-- The canonical probability law of the entire time-first Brownian field. -/
noncomputable def fieldLaw (n : ℕ) : Measure (BrownianField n) :=
  (referenceMeasure n).map (field (referenceBasis n))

instance fieldLaw_probability (n : ℕ) : IsProbabilityMeasure (fieldLaw n) := by
  unfold fieldLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_field _).aemeasurable).mpr inferInstance

omit [IsProbabilityMeasure μ] in
theorem map_field_eq_fieldLaw (D : BrownianBasis n Ω μ) : μ.map (field D) = fieldLaw n :=
  (field_identDistrib D (referenceBasis n)).map_eq

theorem map_future_eq_fieldLaw (D : BrownianBasis n Ω μ) (r : Time) :
    μ.map (futureField D r) = fieldLaw n :=
  (BrownianFuture.map_future_eq_map D r).trans (map_field_eq_fieldLaw D)

/-- Restricted joint law with an arbitrary event in the full supplied past.
No normalization or conditional-probability measure is introduced. -/
theorem restricted_joint_law (D : BrownianBasis n Ω μ) (r : Time)
    {S : Type*} [MeasurableSpace S] (Y : Ω → S) (hY : Measurable[D.filtration r] Y)
    (A : Set Ω) (hA : MeasurableSet[D.filtration r] A) :
    (μ.restrict A).map (fun ω => (Y ω, futureField D r ω)) =
      ((μ.restrict A).map Y).prod (fieldLaw n) := by
  have hYm : Measurable Y := hY.mono (D.filtration.le r) le_rfl
  have hAm : MeasurableSet A := (D.filtration.le r) _ hA
  have hFm := measurable_futureField D r
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply (hYm.prodMk hFm) (hU.prod hV), Measure.prod_prod,
    Measure.map_apply hYm hU, ← map_future_eq_fieldLaw D r, Measure.map_apply hFm hV]
  rw [Measure.restrict_apply ((hYm.prodMk hFm) (hU.prod hV)), Measure.restrict_apply (hYm hU)]
  have hF : MeasurableSet[MeasurableSpace.comap (futureField D r) inferInstance]
      (futureField D r ⁻¹' V) := hV.preimage (measurable_iff_comap_le.mpr le_rfl)
  have hPast : MeasurableSet[D.filtration r] (Y ⁻¹' U ∩ A) := (hY hU).inter hA
  have hi := ((BrownianFuture.future_indep D r).indepSet_of_measurableSet hF hPast).measure_inter_eq_mul
  have hset : (fun ω => (Y ω, futureField D r ω)) ⁻¹' (U ×ˢ V) ∩ A =
      (futureField D r ⁻¹' V) ∩ (Y ⁻¹' U ∩ A) := by ext; simp; tauto
  rw [hset, hi, mul_comm]

variable {S : Type*} [MeasurableSpace S]

/-- Push the independent Brownian field through a jointly measurable endpoint. -/
noncomputable def endpointKernel (E : Time → S × BrownianField n → S) (t : Time) : Kernel S S :=
  (Kernel.id ×ₖ Kernel.const S (fieldLaw n)).map (E t)

lemma endpointKernel_markov (E : Time → S × BrownianField n → S)
    (hE : ∀ t, Measurable (E t)) (t : Time) : IsMarkovKernel (endpointKernel E t) :=
  Kernel.IsMarkovKernel.map _ (hE t)

lemma endpointKernel_apply (E : Time → S × BrownianField n → S)
    (hE : ∀ t, Measurable (E t)) (t : Time) (x : S) :
    endpointKernel E t x = (fieldLaw n).map (fun f => E t (x, f)) := by
  rw [endpointKernel, Kernel.map_apply _ (hE t), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (hE t) measurable_prodMk_left]
  rfl

lemma endpointKernel_apply_set (E : Time → S × BrownianField n → S)
    (hE : ∀ t, Measurable (E t)) (t : Time) (x : S) {U : Set S} (hU : MeasurableSet U) :
    endpointKernel E t x U = fieldLaw n (Prod.mk x ⁻¹' (E t ⁻¹' U)) := by
  rw [endpointKernel_apply E hE]
  exact Measure.map_apply (show Measurable (fun f : BrownianField n => E t (x, f)) from
    (hE t).comp measurable_prodMk_left) hU

/-- The endpoint restart identity gives every restricted transition identity on
any supplied Brownian basis. -/
theorem restricted_transition_of_endpoint (D : BrownianBasis n Ω μ)
    (E : Time → S × BrownianField n → S) (hE : ∀ t, Measurable (E t))
    (r t : Time) (Y Z : Ω → S) (hY : Measurable[D.filtration r] Y)
    (heq : Z =ᵐ[μ] fun ω => E t (Y ω, futureField D r ω))
    (A : Set Ω) (hA : MeasurableSet[D.filtration r] A) (U : Set S) (hU : MeasurableSet U) :
    ((μ.restrict A).map Z) U = ∫⁻ ω, endpointKernel E t (Y ω) U ∂μ.restrict A := by
  have hYm : Measurable Y := hY.mono (D.filtration.le r) le_rfl
  have hpair := hYm.prodMk (measurable_futureField D r)
  have hmap : (μ.restrict A).map Z =
      (((μ.restrict A).map Y).prod (fieldLaw n)).map (E t) := by
    rw [← restricted_joint_law D r Y hY A hA, Measure.map_map (hE t) hpair]
    exact Measure.map_congr (ae_restrict_of_ae heq)
  rw [hmap, Measure.map_apply (hE t) hU, Measure.prod_apply ((hE t) hU)]
  have hm : Measurable (fun y => endpointKernel E t y U) := (endpointKernel E t).measurable_coe hU
  rw [← lintegral_map hm hYm]
  apply lintegral_congr
  intro y
  exact (endpointKernel_apply_set E hE t y hU).symm

/-- A measurable endpoint realization, with restart relative to the original
supplied filtration rather than a natural filtration. -/
structure IsEndpointTrajectory (D : BrownianBasis n Ω μ)
    (E : Time → S × BrownianField n → S) (x : S) (X : Time → Ω → S) : Prop where
  adapted : ∀ t, Measurable[D.filtration t] (X t)
  initial : X 0 =ᵐ[μ] fun _ => x
  restart : ∀ r t : Time, X (r + t) =ᵐ[μ] fun ω => E t (X r ω, futureField D r ω)

/-- Every past-event transition identity follows from adapted endpoint restart. -/
theorem endpoint_transition (D : BrownianBasis n Ω μ)
    (E : Time → S × BrownianField n → S) (hE : ∀ t, Measurable (E t))
    {x : S} {X : Time → Ω → S} (hX : IsEndpointTrajectory D E x X)
    (r t : Time) (A : Set Ω) (hA : MeasurableSet[D.filtration r] A)
    (U : Set S) (hU : MeasurableSet U) :
    ((μ.restrict A).map (X (r + t))) U =
      ∫⁻ ω, endpointKernel E t (X r ω) U ∂μ.restrict A :=
  restricted_transition_of_endpoint D E hE r t (X r) (X (r + t))
    (hX.adapted r) (hX.restart r t) A hA U hU

/-- Fixed-time laws are exactly the endpoint kernels. -/
theorem map_eq_endpointKernel (D : BrownianBasis n Ω μ)
    (E : Time → S × BrownianField n → S) (hE : ∀ t, Measurable (E t))
    {x : S} {X : Time → Ω → S} (hX : IsEndpointTrajectory D E x X) (t : Time) :
    μ.map (X t) = endpointKernel E t x := by
  apply Measure.ext
  intro U hU
  have h := endpoint_transition D E hE hX 0 t univ MeasurableSet.univ U hU
  simp only [zero_add, Measure.restrict_univ] at h
  rw [h]
  calc
    _ = ∫⁻ _ω, endpointKernel E t x U ∂μ :=
      lintegral_congr_ae (hX.initial.mono fun ω hω => by rw [hω])
    _ = _ := by simp

/-- A trajectory from every deterministic state gives the identity kernel. -/
theorem endpointKernel_zero (D : BrownianBasis n Ω μ)
    (E : Time → S × BrownianField n → S) (hE : ∀ t, Measurable (E t))
    (htraj : ∀ x : S, ∃ X : Time → Ω → S, IsEndpointTrajectory D E x X) :
    endpointKernel E 0 = Kernel.id := by
  apply Kernel.ext
  intro x
  obtain ⟨X, hX⟩ := htraj x
  rw [← map_eq_endpointKernel D E hE hX 0, Measure.map_congr hX.initial, Measure.map_const]
  simp [Kernel.id_apply]

/-- Actual reference-basis trajectories imply Chapman–Kolmogorov, without an
assumed endpoint cocycle on every raw Brownian field. -/
theorem endpointKernel_add (D : BrownianBasis n Ω μ)
    (E : Time → S × BrownianField n → S) (hE : ∀ t, Measurable (E t))
    (htraj : ∀ x : S, ∃ X : Time → Ω → S, IsEndpointTrajectory D E x X) (t u : Time) :
    endpointKernel E (t + u) = (endpointKernel E u).comp (endpointKernel E t) := by
  apply Kernel.ext
  intro x
  apply Measure.ext
  intro U hU
  obtain ⟨X, hX⟩ := htraj x
  rw [Kernel.comp_apply' _ _ _ hU, ← map_eq_endpointKernel D E hE hX (t + u)]
  have h := endpoint_transition D E hE hX t u univ MeasurableSet.univ U hU
  simp only [Measure.restrict_univ] at h
  rw [h, ← map_eq_endpointKernel D E hE hX t]
  exact (lintegral_map ((endpointKernel E u).measurable_coe hU)
    ((hX.adapted t).mono (D.filtration.le t) le_rfl)).symm

/-- Generic measurable endpoint-to-Markov assembly. Its kernels use the fixed
canonical Brownian field law; reference trajectories can live on any one basis. -/
noncomputable def markovSemigroupOfTrajectories (D : BrownianBasis n Ω μ)
    (E : Time → S × BrownianField n → S) (hE : ∀ t, Measurable (E t))
    (htraj : ∀ x : S, ∃ X : Time → Ω → S, IsEndpointTrajectory D E x X) : MarkovSemigroup S where
  kernel := endpointKernel E
  isMarkov := endpointKernel_markov E hE
  zero := endpointKernel_zero D E hE htraj
  add := endpointKernel_add D E hE htraj

/-- Assembly on the explicit scalar-Brownian finite-product reference basis. -/
noncomputable def canonicalMarkovSemigroup (E : Time → S × BrownianField n → S)
    (hE : ∀ t, Measurable (E t))
    (htraj : ∀ x : S, ∃ X : Time → (Fin n → Time → ℝ) → S,
      IsEndpointTrajectory (referenceBasis n) E x X) : MarkovSemigroup S :=
  markovSemigroupOfTrajectories (referenceBasis n) E hE htraj

/-- The semigroup built on one reference basis has the actual transition law
on every supplied basis, including a different probability-space universe. -/
theorem hasTransitionLaw_of_endpoint
    (D₀ : BrownianBasis n Ξ ν) (E : Time → S × BrownianField n → S)
    (hE : ∀ t, Measurable (E t))
    (htraj : ∀ x : S, ∃ X : Time → Ξ → S, IsEndpointTrajectory D₀ E x X)
    (D : BrownianBasis n Ω μ) {x : S} {X : Time → Ω → S}
    (hX : IsEndpointTrajectory D E x X) :
    HasTransitionLaw D (markovSemigroupOfTrajectories D₀ E hE htraj) X := by
  intro r t A hA U hU
  exact endpoint_transition D E hE hX r t A hA U hU

/-- Canonical-reference version of the full supplied-filtration transition law. -/
theorem hasTransitionLaw_canonical_of_endpoint
    (E : Time → S × BrownianField n → S) (hE : ∀ t, Measurable (E t))
    (htraj : ∀ x : S, ∃ X : Time → (Fin n → Time → ℝ) → S,
      IsEndpointTrajectory (referenceBasis n) E x X)
    (D : BrownianBasis n Ω μ) {x : S} {X : Time → Ω → S}
    (hX : IsEndpointTrajectory D E x X) :
    HasTransitionLaw D (canonicalMarkovSemigroup E hE htraj) X :=
  hasTransitionLaw_of_endpoint (referenceBasis n) E hE htraj D hX

end HuaPickrell.EndpointSemigroup
