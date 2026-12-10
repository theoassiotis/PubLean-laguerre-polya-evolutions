module

public import OrbitalBeta.Boundary.ExtremalOrbitalLimit
public import OrbitalBeta.Foundations.CoherentExtremality
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous




@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction
namespace OrbitalBeta
open Draft Foundations

/-- Coherence preserves the mean of every bounded continuous orbital prefix test. -/
theorem integral_orbitalPrefixLaw_coherent (θ : Theta) (P : Draft.Law)
    (hP : Coherent (dixonAnderson θ) P) (k n : ℕ)
    (f : OrbitalPrefix (k+1) →ᵇ ℝ) :
    (∫ a, ∫ p, f p ∂(orbitalPrefixLaw θ k n a : Measure (OrbitalPrefix (k+1)))
      ∂(P : Measure Draft.Array)) =
      ∫ p, f p ∂(arrayPrefixLaw P k : Measure (OrbitalPrefix (k+1))) := by
  simp_rw [integral_orbitalPrefixLaw θ k n _ f f.continuous.measurable]
  rw [integral_arrayPrefixLaw P k f f.continuous.measurable]
  have h := coherent_prefix_setIntegral (dixonAnderson θ) P hP k (k+n)
    (Nat.le_add_right k n) Set.univ MeasurableSet.univ f f.continuous.measurable ‖f‖
    (fun p => f.norm_coe_le_norm p)
  simpa only [Measure.restrict_univ] using h.symm

/-- If coherent orbital prefixes converge almost surely to a fixed probability
measure, that measure is necessarily the actual corresponding prefix marginal. -/
theorem arrayPrefixLaw_eq_of_orbitalPrefixLaw_ae_tendsto (θ : Theta) (P : Draft.Law)
    (hP : Coherent (dixonAnderson θ) P) (k : ℕ)
    (ν : ProbabilityMeasure (OrbitalPrefix (k+1)))
    (hlim : ∀ᵐ a ∂(P : Measure Draft.Array),
      Tendsto (fun n => orbitalPrefixLaw θ k n a) atTop (𝓝 ν)) :
    arrayPrefixLaw P k = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F : ℕ → Draft.Array → ℝ := fun n a =>
    ∫ p, f p ∂(orbitalPrefixLaw θ k n a : Measure (OrbitalPrefix (k+1)))
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) (P : Measure Draft.Array) := by
    have heq : F n = fun a => orbitalPrefixExpectation (dixonAnderson θ)
        k (k+n) (Nat.le_add_right k n) f (a (k+n)) := by
      funext a
      exact integral_orbitalPrefixLaw θ k n a f f.continuous.measurable
    rw [heq]
    exact ((stronglyMeasurable_orbitalPrefixExpectation (dixonAnderson θ)
      k (k+n) (Nat.le_add_right k n) f f.continuous.measurable).comp_measurable
        (measurable_pi_apply (k+n))).aestronglyMeasurable
  have hFb (n : ℕ) : ∀ᵐ a ∂(P : Measure Draft.Array), ‖F n a‖ ≤ ‖f‖ := by
    apply ae_of_all
    intro a
    have h := norm_integral_le_of_norm_le_const
      (μ := (orbitalPrefixLaw θ k n a : Measure (OrbitalPrefix (k+1))))
      (ae_of_all _ fun p => f.norm_coe_le_norm p)
    simpa only [F, probReal_univ, mul_one] using h
  have hFlim : ∀ᵐ a ∂(P : Measure Draft.Array),
      Tendsto (fun n => F n a) atTop
        (𝓝 (∫ p, f p ∂(ν : Measure (OrbitalPrefix (k+1))))) := by
    filter_upwards [hlim] with a ha
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ha) f
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ : Draft.Array => ‖f‖)
    hFm (integrable_const _) hFb hFlim
  have hmean (n : ℕ) : (∫ a, F n a ∂(P : Measure Draft.Array)) =
      ∫ p, f p ∂(arrayPrefixLaw P k : Measure (OrbitalPrefix (k+1))) :=
    integral_orbitalPrefixLaw_coherent θ P hP k n f
  simp_rw [hmean] at hDCT
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hDCT
  exact tendsto_nhds_unique tendsto_const_nhds hDCT

/-- Coherent array laws with all the same finite prefix laws coincide. -/
theorem coherent_eq_of_arrayPrefixLaw_eq (θ : Theta) (P M : Draft.Law)
    (hP : Coherent (dixonAnderson θ) P) (hM : Coherent (dixonAnderson θ) M)
    (hprefix : ∀ k, arrayPrefixLaw P k = arrayPrefixLaw M k) : P = M := by
  apply coherent_law_ext θ P M hP hM
  intro k
  have h := congrArg (fun ν : ProbabilityMeasure (OrbitalPrefix (k+1)) =>
    Measure.map Prod.snd (ν : Measure (OrbitalPrefix (k+1)))) (hprefix k)
  simpa only [arrayPrefixLaw, Measure.coe_toProbabilityMeasure,
    Measure.map_map measurable_snd (measurable_arrayPrefix k), Function.comp_def,
    arrayPrefix_top] using h

/-- An absolutely continuous coherent component of a law with a fixed almost-sure
orbital prefix limit must equal that law. -/
theorem coherent_eq_of_absolutelyContinuous_of_orbitalPrefixLaw_ae_tendsto
    (θ : Theta) (P M : Draft.Law)
    (hP : Coherent (dixonAnderson θ) P) (hM : Coherent (dixonAnderson θ) M)
    (hPM : (P : Measure Draft.Array) ≪ (M : Measure Draft.Array))
    (hlim : ∀ᵐ a ∂(M : Measure Draft.Array), ∀ k : ℕ,
      Tendsto (fun n => orbitalPrefixLaw θ k n a) atTop (𝓝 (arrayPrefixLaw M k))) :
    P = M := by
  apply coherent_eq_of_arrayPrefixLaw_eq θ P M hP hM
  intro k
  apply arrayPrefixLaw_eq_of_orbitalPrefixLaw_ae_tendsto θ P hP k (arrayPrefixLaw M k)
  have hPae : ∀ᵐ a ∂(P : Measure Draft.Array), ∀ k : ℕ,
      Tendsto (fun n => orbitalPrefixLaw θ k n a) atTop (𝓝 (arrayPrefixLaw M k)) :=
    hPM.ae_le hlim
  exact hPae.mono fun a ha => ha k



theorem extremal_of_orbitalPrefixLaw_ae_tendsto (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M)
    (hlim : ∀ᵐ a ∂(M : Measure Draft.Array), ∀ k : ℕ,
      Tendsto (fun n => orbitalPrefixLaw θ k n a) atTop (𝓝 (arrayPrefixLaw M k))) :
    Draft.Extremal (dixonAnderson θ) M := by
  refine ⟨hM, ?_⟩
  intro P Q r hP hQ hr0 hr1 hdec
  have hP0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hQ0 : ENNReal.ofReal (1-r) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr1)).ne'
  have hlimMix := hlim
  rw [hdec, ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff hP0,
    Measure.ae_ennreal_smul_measure_iff hQ0] at hlimMix
  constructor
  · apply coherent_eq_of_arrayPrefixLaw_eq θ P M hP hM
    intro k
    exact arrayPrefixLaw_eq_of_orbitalPrefixLaw_ae_tendsto θ P hP k (arrayPrefixLaw M k)
      (hlimMix.1.mono fun a ha => ha k)
  · apply coherent_eq_of_arrayPrefixLaw_eq θ Q M hQ hM
    intro k
    exact arrayPrefixLaw_eq_of_orbitalPrefixLaw_ae_tendsto θ Q hQ k (arrayPrefixLaw M k)
      (hlimMix.2.mono fun a ha => ha k)



theorem extremal_iff_orbitalPrefixLaw_ae_tendsto (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) :
    Draft.Extremal (dixonAnderson θ) M ↔
      ∀ᵐ a ∂(M : Measure Draft.Array), ∀ k : ℕ,
        Tendsto (fun n => orbitalPrefixLaw θ k n a) atTop (𝓝 (arrayPrefixLaw M k)) :=
  ⟨extremal_orbitalPrefixLaw_ae_tendsto θ M,
    extremal_of_orbitalPrefixLaw_ae_tendsto θ M hM⟩

end OrbitalBeta
