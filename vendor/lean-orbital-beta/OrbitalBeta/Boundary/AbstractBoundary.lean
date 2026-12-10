module

public import OrbitalBeta.Boundary.ExtremalDisintegration
public import OrbitalBeta.Boundary.MixtureConstruction

/-! The abstract measurable boundary and barycentric representation from
arXiv:1905.08684v2, Proposition 3.4, before identifying the boundary with Omega.
The inherited sigma algebra does not require the extremality predicate to be
Borel. A measurable modification of the tail conditional laws supplies an
actual probability measure on this boundary for each coherent array law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace OrbitalBeta
open Draft Foundations

/-- The abstract boundary consists of the actual extremal coherent array laws,
with the sigma algebra inherited from probability measures on arrays. -/
abbrev AbstractBoundary (θ : Theta) :=
  {P : Draft.Law // Extremal (dixonAnderson θ) P}

/-- The extremal law associated with an abstract boundary point. -/
def abstractBoundaryLaw (θ : Theta) (w : AbstractBoundary θ) : Draft.Law := w.val

theorem abstractBoundaryLaw_extremal (θ : Theta) (w : AbstractBoundary θ) :
    Extremal (dixonAnderson θ) (abstractBoundaryLaw θ w) := w.property

theorem abstractBoundaryLaw_injective (θ : Theta) :
    Function.Injective (abstractBoundaryLaw θ) := fun _ _ h => Subtype.ext h

theorem exists_abstractBoundaryLaw_eq (θ : Theta) (P : Draft.Law)
    (hP : Extremal (dixonAnderson θ) P) :
    ∃ w : AbstractBoundary θ, abstractBoundaryLaw θ w = P := ⟨⟨P, hP⟩, rfl⟩

theorem measurable_abstractBoundaryLaw (θ : Theta) : Measurable (abstractBoundaryLaw θ) :=
  measurable_subtype_coe

/-- Event evaluations on the abstract boundary are measurable for every
ambient measurable array event. -/
theorem measurable_abstractBoundaryLaw_event (θ : Theta)
    {E : Set Draft.Array} (hE : MeasurableSet E) :
    Measurable (fun w : AbstractBoundary θ => (abstractBoundaryLaw θ w : Measure Draft.Array) E) :=
  (Measure.measurable_coe hE).comp
    (measurable_subtype_coe.comp (measurable_abstractBoundaryLaw θ))

/-- The actual Markov kernel of extremal boundary laws. -/
def abstractBoundaryKernel (θ : Theta) : Kernel (AbstractBoundary θ) Draft.Array where
  toFun w := (abstractBoundaryLaw θ w : Measure Draft.Array)
  measurable' := Measure.measurable_of_measurable_coe _ (fun _ hE =>
    measurable_abstractBoundaryLaw_event θ hE)

instance abstractBoundaryKernel_isMarkov (θ : Theta) : IsMarkovKernel (abstractBoundaryKernel θ) :=
  ⟨fun w => (abstractBoundaryLaw θ w).property⟩

/-- Probability mixture over the abstract boundary. -/
def abstractBoundaryMixture (θ : Theta) (ν : ProbabilityMeasure (AbstractBoundary θ)) : Draft.Law :=
  ⟨abstractBoundaryKernel θ ∘ₘ (ν : Measure (AbstractBoundary θ)), inferInstance⟩

theorem abstractBoundaryMixture_formula (θ : Theta)
    (ν : ProbabilityMeasure (AbstractBoundary θ)) (E : Set Draft.Array) (hE : MeasurableSet E) :
    (abstractBoundaryMixture θ ν : Measure Draft.Array) E =
      ∫⁻ w, (abstractBoundaryLaw θ w : Measure Draft.Array) E ∂(ν : Measure (AbstractBoundary θ)) :=
  Measure.bind_apply hE (Kernel.aemeasurable _)

/-- Every probability mixture of abstract boundary laws is coherent. -/
theorem abstractBoundaryMixture_coherent (θ : Theta)
    (ν : ProbabilityMeasure (AbstractBoundary θ)) :
    Coherent (dixonAnderson θ) (abstractBoundaryMixture θ ν) := by
  constructor
  · exact Measure.ae_comp_of_ae_ae measurableSet_isInterlacing
      (ae_of_all _ fun w => (abstractBoundaryLaw_extremal θ w).1.1)
  · intro n E hE B hB
    have hEa : MeasurableSet E := tailSigma_le (n+1) E hE
    have hEB : MeasurableSet (E ∩ {a : Draft.Array | a n ∈ B}) :=
      hEa.inter ((measurable_pi_apply n) hB)
    have hf : Measurable (fun a : Draft.Array => dixonAnderson θ n (a (n+1)) B) :=
      ((dixonAnderson θ n).measurable_coe hB).comp (measurable_pi_apply (n+1))
    rw [abstractBoundaryMixture_formula θ ν _ hEB]
    calc
      _ = ∫⁻ w, ∫⁻ a in E, dixonAnderson θ n (a (n+1)) B
          ∂(abstractBoundaryLaw θ w : Measure Draft.Array) ∂(ν : Measure (AbstractBoundary θ)) := by
        apply lintegral_congr
        intro w
        exact (abstractBoundaryLaw_extremal θ w).1.2 n E hE B hB
      _ = _ := by
        rw [← lintegral_indicator hEa]
        change _ = ∫⁻ a, E.indicator (fun a => dixonAnderson θ n (a (n+1)) B) a
          ∂Measure.bind (ν : Measure (AbstractBoundary θ)) (abstractBoundaryKernel θ)
        rw [Measure.lintegral_bind (Kernel.aemeasurable _) (hf.indicator hEa).aemeasurable]
        apply lintegral_congr
        intro w
        exact (lintegral_indicator hEa _).symm

/-- A measurable boundary-valued version of the almost-everywhere extremal
conditional law. The modification takes place on a measurable null set, so no
measurability of the set of all extremal laws is assumed. -/
theorem exists_measurable_abstractBoundary_map (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) :
    ∃ q : Draft.Array → AbstractBoundary θ, Measurable q ∧
      ∀ᵐ a ∂(M : Measure Draft.Array), abstractBoundaryLaw θ (q a) = tailConditionalArrayLaw M a := by
  classical
  have hext := extremal_tailConditionalArrayLaw_ae θ M hM
  obtain ⟨a₀, ha₀⟩ := hext.exists
  obtain ⟨N, hbadN, hNm, hNμ⟩ := exists_measurable_superset_of_null (ae_iff.mp hext)
  let R : Draft.Array → Draft.Law :=
    N.piecewise (fun _ => tailConditionalArrayLaw M a₀) (tailConditionalArrayLaw M)
  have hRm : Measurable R := measurable_const.piecewise hNm (measurable_tailConditionalArrayLaw M)
  have hRp (a : Draft.Array) : Extremal (dixonAnderson θ) (R a) := by
    by_cases ha : a ∈ N
    · simpa only [R, piecewise_eq_of_mem _ _ _ ha] using ha₀
    · have hg : Extremal (dixonAnderson θ) (tailConditionalArrayLaw M a) := by
        by_contra hbad
        exact ha (hbadN hbad)
      simpa only [R, piecewise_eq_of_notMem _ _ _ ha] using hg
  let q : Draft.Array → AbstractBoundary θ := fun a => ⟨R a, hRp a⟩
  refine ⟨q, hRm.subtype_mk, ?_⟩
  filter_upwards [show ∀ᵐ a ∂(M : Measure Draft.Array), a ∉ N from compl_mem_ae_iff.mpr hNμ]
    with a ha
  change R a = tailConditionalArrayLaw M a
  exact piecewise_eq_of_notMem _ _ _ ha

/-- Proposition 3.4's actual probability representation on the abstract
boundary. This applies to every theta, including the deterministic infinity
case. It asserts existence; identification with Omega is a separate theorem. -/
theorem exists_abstractBoundary_representation (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) :
    ∃ ν : ProbabilityMeasure (AbstractBoundary θ),
      ∀ E : Set Draft.Array, MeasurableSet E →
        (M : Measure Draft.Array) E =
          ∫⁻ w, (abstractBoundaryLaw θ w : Measure Draft.Array) E
            ∂(ν : Measure (AbstractBoundary θ)) := by
  obtain ⟨q, hq, hae⟩ := exists_measurable_abstractBoundary_map θ M hM
  let ν : ProbabilityMeasure (AbstractBoundary θ) :=
    (Measure.map q (M : Measure Draft.Array)).toProbabilityMeasure
  refine ⟨ν, fun E hE => ?_⟩
  change (M : Measure Draft.Array) E =
    ∫⁻ w, (abstractBoundaryLaw θ w : Measure Draft.Array) E
      ∂Measure.map q (M : Measure Draft.Array)
  rw [lintegral_map (measurable_abstractBoundaryLaw_event θ hE) hq]
  rw [tailConditionalArrayLaw_mixture_formula M E hE]
  exact lintegral_congr_ae (hae.mono fun a ha =>
    congrArg (fun P : Draft.Law => (P : Measure Draft.Array) E) ha.symm)

/-- Every coherent law is an actual probability mixture of abstract extremal
boundary laws. -/
theorem exists_eq_abstractBoundaryMixture (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) :
    ∃ ν : ProbabilityMeasure (AbstractBoundary θ), M = abstractBoundaryMixture θ ν := by
  obtain ⟨ν, hν⟩ := exists_abstractBoundary_representation θ M hM
  refine ⟨ν, ProbabilityMeasure.toMeasure_injective ?_⟩
  exact Measure.ext fun E hE => (hν E hE).trans (abstractBoundaryMixture_formula θ ν E hE).symm

end OrbitalBeta
