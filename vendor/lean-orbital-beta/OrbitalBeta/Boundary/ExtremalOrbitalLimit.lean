module

public import OrbitalBeta.Foundations.OrbitalPrefixTopology
public import OrbitalBeta.Foundations.AlmostSureWeakConvergence
public import OrbitalBeta.Boundary.ExtremalConditionalAE




@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction
namespace OrbitalBeta
open Draft Foundations

/-- The actual first `k+1` row marginal of an array probability law. -/
def arrayPrefixLaw (M : Draft.Law) (k : ℕ) : ProbabilityMeasure (OrbitalPrefix (k+1)) :=
  (Measure.map (arrayPrefix k) (M : Measure Draft.Array)).toProbabilityMeasure

/-- The actual orbital-beta law from array top row at index `k+n`, projected
to the first `k+1` rows. This indexing always supplies the required `k ≤ k+n`. -/
def orbitalPrefixLaw (θ : Theta) (k n : ℕ) (a : Draft.Array) :
    ProbabilityMeasure (OrbitalPrefix (k+1)) :=
  (finiteOrbitalProjection (dixonAnderson θ) k (k+n) (Nat.le_add_right k n) (a (k+n))).toProbabilityMeasure

theorem integral_arrayPrefixLaw (M : Draft.Law) (k : ℕ)
    (f : OrbitalPrefix (k+1) → ℝ) (hf : Measurable f) :
    ∫ p, f p ∂(arrayPrefixLaw M k : Measure (OrbitalPrefix (k+1))) =
      ∫ a, f (arrayPrefix k a) ∂(M : Measure Draft.Array) :=
  integral_map (measurable_arrayPrefix k).aemeasurable hf.aestronglyMeasurable

theorem integral_orbitalPrefixLaw (θ : Theta) (k n : ℕ) (a : Draft.Array)
    (f : OrbitalPrefix (k+1) → ℝ) (hf : Measurable f) :
    ∫ p, f p ∂(orbitalPrefixLaw θ k n a : Measure (OrbitalPrefix (k+1))) =
      orbitalPrefixExpectation (dixonAnderson θ) k (k+n) (Nat.le_add_right k n) f (a (k+n)) :=
  (orbitalPrefixExpectation_eq_integral_projection _ k (k+n) (Nat.le_add_right k n) f hf _).symm

/-- Reusable integral-limit reduction with its conditional-expectation limit
input explicit. The final extremal theorem below supplies that input. -/
theorem orbitalPrefixLaw_integral_ae_tendsto_of_condExp
    (θ : Theta) (M : Draft.Law) (hM : Coherent (dixonAnderson θ) M)
    (k : ℕ) (f : OrbitalPrefix (k+1) → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ p, ‖f p‖ ≤ C)
    (hlimit : ∀ᵐ a ∂(M : Measure Draft.Array),
      Tendsto (fun N => (M : Measure Draft.Array)[(fun a => f (arrayPrefix k a)) | tailSigma N] a)
        atTop (𝓝 (∫ a, f (arrayPrefix k a) ∂(M : Measure Draft.Array)))) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      Tendsto (fun n => ∫ p, f p ∂(orbitalPrefixLaw θ k n a : Measure (OrbitalPrefix (k+1))))
        atTop (𝓝 (∫ p, f p ∂(arrayPrefixLaw M k : Measure (OrbitalPrefix (k+1))))) := by
  have hidx : Tendsto (fun n : ℕ => k+n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b, fun n hn => by omega⟩
  filter_upwards [hlimit, dixonAnderson_condExp_prefix_ae_all θ M hM k f hf C hbound]
    with a ha hce
  have ht := ha.comp hidx
  rw [← integral_arrayPrefixLaw M k f hf] at ht
  convert ht using 1
  funext n
  rw [integral_orbitalPrefixLaw θ k n a f hf]
  exact (hce (k+n) (Nat.le_add_right k n)).symm

/-- Conditional intermediate packaging: full-a.e. conditional-expectation
limits for bounded continuous prefix tests imply full-a.e. weak convergence
of the actual projected orbital probability laws. -/
theorem orbitalPrefixLaw_ae_tendsto_of_condExp
    (θ : Theta) (M : Draft.Law) (hM : Coherent (dixonAnderson θ) M) (k : ℕ)
    (hlimit : ∀ f : OrbitalPrefix (k+1) →ᵇ ℝ,
      ∀ᵐ a ∂(M : Measure Draft.Array),
        Tendsto (fun N => (M : Measure Draft.Array)[(fun a => f (arrayPrefix k a)) | tailSigma N] a)
          atTop (𝓝 (∫ a, f (arrayPrefix k a) ∂(M : Measure Draft.Array)))) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      Tendsto (fun n => orbitalPrefixLaw θ k n a) atTop (𝓝 (arrayPrefixLaw M k)) := by
  apply ae_tendsto_probabilityMeasure_of_forall_integral_separable
  intro f
  exact orbitalPrefixLaw_integral_ae_tendsto_of_condExp θ M hM k f
    f.continuous.measurable ‖f‖ (fun p => f.norm_coe_le_norm p) (hlimit f)

/-- Full-sequence almost-everywhere weak convergence for a fixed finite
prefix, with every conditional-expectation limit premise discharged. -/
theorem extremal_orbitalPrefixLaw_ae_tendsto_fixed (θ : Theta) (M : Draft.Law)
    (hM : Draft.Extremal (dixonAnderson θ) M) (k : ℕ) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      Tendsto (fun n => orbitalPrefixLaw θ k n a) atTop (𝓝 (arrayPrefixLaw M k)) := by
  apply orbitalPrefixLaw_ae_tendsto_of_condExp θ M hM.1 k
  intro f
  exact extremal_condExp_tail_ae_tendsto hM
    (memLp_two_prefix_observable M k f f.continuous.measurable ‖f‖ (fun p => f.norm_coe_le_norm p))






theorem extremal_orbitalPrefixLaw_ae_tendsto (θ : Theta) (M : Draft.Law)
    (hM : Draft.Extremal (dixonAnderson θ) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array), ∀ k : ℕ,
      Tendsto (fun n => orbitalPrefixLaw θ k n a) atTop (𝓝 (arrayPrefixLaw M k)) :=
  ae_all_iff.mpr fun k => extremal_orbitalPrefixLaw_ae_tendsto_fixed θ M hM k

end OrbitalBeta
