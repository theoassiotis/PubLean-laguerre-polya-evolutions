import ISDE.InverseWishartPositiveState
import ISDE.InverseWishartFiniteRowTests
import ISDE.Probability.SkorokhodCoupling
import InverseWishart.LocalFactorialLimit
import InverseWishart.LaguerreHardEdge
import Batteries.Tactic.OpenPrivate

/-! Passage from the finite normalized inverse-Wishart factorial tests
to the actual coherent ISDE boundary probability, following Proposition 4.2
of arXiv:1901.03117v3. -/

open Filter MeasureTheory
open scoped Topology

open private integrable_and_tendsto_integral_of_ae_of_eventually_square_bound
  from InverseWishart.LocalFactorialLimit

namespace ISDE

open InverseWishart (Positive positiveLebesgue factorialTest correlationTest measurable_factorialTest
  measurable_finiteFactorialTest)
open InverseWishart.Draft (finiteFactorialTest scaledFiniteEigenvalueLaw scaledInverseLaguerreKernel)

/-- The coherent native boundary in the companion's spectral coordinates. -/
noncomputable def nativeInverseWishartBoundaryCoordinates (η : OV.Ensembles.ILParameter) :
    ProbabilityMeasure InverseWishart.Omega :=
  (nativeInverseLaguerrePositiveBoundary η).map inverseWishartPositiveState

/-- Compact tests against the native factor-eight kernel agree with the
factorial tests of the coherent ISDE boundary. The finite row law and
its scaling are identified before passing to the limit. -/
theorem nativeInverseWishartBoundary_factorialTest (η : OV.Ensembles.ILParameter)
    {r : ℕ} {φ : (Fin r → Positive) → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    let m := nativeInverseWishartBoundaryCoordinates η
    let K := InverseWishart.inverseBesselKernel η.value
    Integrable (factorialTest φ) m.toMeasure ∧
      Integrable (correlationTest K φ) (Measure.pi fun _ : Fin r => positiveLebesgue) ∧
      (∫ ω, factorialTest φ ω ∂m.toMeasure) =
        ∫ x, correlationTest K φ x ∂(Measure.pi fun _ : Fin r => positiveLebesgue) := by
  let μ := nativeInverseLaguerrePositiveBoundary η
  let ν (n : ℕ) := (nativeInverseLaguerrePositiveRow η (n+1)).map embedUnscaled
  let m := nativeInverseWishartBoundaryCoordinates η
  obtain ⟨c, hcν, hcμ, hconv⟩ := Skorokhod.exists_coupling_of_weak_tendsto ν μ
    (tendsto_nativeInverseLaguerrePositiveRow_embedUnscaled η)
  let P := (ℕ → OmegaPlus) × OmegaPlus
  let H := factorialTest φ ∘ inverseWishartPositiveState
  let F (n : ℕ) (p : P) := H (p.1 n)
  let G (p : P) := H p.2
  have ht : Measurable (factorialTest φ) := measurable_factorialTest hφ.measurable
  have hH : Measurable H := ht.comp measurable_inverseWishartPositiveState
  have hEval (n : ℕ) : Measurable (fun p : P => p.1 n) :=
    (measurable_pi_apply n).comp measurable_fst
  have hf (n : ℕ) : Measurable (F n) := hH.comp (hEval n)
  have hg : Measurable G := hH.comp measurable_snd
  let A (N : ℕ) := scaledFiniteEigenvalueLaw η.value N
  let T (N : ℕ) := finiteFactorialTest (N := N) φ
  have hT (N : ℕ) : Measurable (T N) := measurable_finiteFactorialTest hφ.measurable
  have hFmap (n : ℕ) : c.toMeasure.map (F n) = (A (n+1)).map (T (n+1)) := by
    change c.toMeasure.map (H ∘ fun p : P => p.1 n) = _
    have hn := congrArg ProbabilityMeasure.toMeasure (hcν n)
    rw [ProbabilityMeasure.toMeasure_map] at hn
    rw [← Measure.map_map hH (hEval n), hn]
    change (((nativeInverseLaguerrePositiveRow η (n+1)).map embedUnscaled).toMeasure).map H = _
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hH continuous_embedUnscaled.measurable]
    let q (b : WFin (n+1)) := fun i => b.val i / ((n+1 : ℕ) : ℝ)
    have hq : Measurable q := measurable_pi_iff.mpr (fun i =>
      ((measurable_pi_apply i).comp measurable_subtype_coe).div_const _)
    have hEq : (H ∘ embedUnscaled : WFin (n+1) → ℝ) = T (n+1) ∘ q :=
      funext fun b => factorialTest_inverseWishartPositiveState_embedUnscaled b φ
    rw [hEq, ← Measure.map_map (hT _) hq]
    congr 1
    exact nativeInverseLaguerrePositiveRow_map_scaled_eq η.value η.admissible (n+1)
  have hGmap : c.toMeasure.map G = m.toMeasure.map (factorialTest φ) := by
    change c.toMeasure.map (H ∘ Prod.snd) = _
    have h := congrArg ProbabilityMeasure.toMeasure hcμ
    rw [ProbabilityMeasure.toMeasure_map] at h
    rw [← Measure.map_map hH measurable_snd, h]
    change μ.toMeasure.map (factorialTest φ ∘ inverseWishartPositiveState) = _
    rw [← Measure.map_map ht measurable_inverseWishartPositiveState]
    rfl
  have hFG : ∀ᵐ p ∂c.toMeasure, Tendsto (fun n => F n p) atTop (𝓝 (G p)) :=
    hconv.mono fun _ hp => tendsto_factorialTest_inverseWishartPositiveState hp hφ hs
  have hK := InverseWishart.inverseLaguerreKernelLimit_of_hardEdge InverseWishart.laguerreHardEdgeLimit
  obtain ⟨B, hB, hbound⟩ := eventually_square_integral_bound_scaledFiniteEigenvalueLaw hK η.admissible hφ hs
  have hL2 : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      Integrable (fun p => (F n p)^2) c.toMeasure ∧ ∫ p, (F n p)^2 ∂c.toMeasure ≤ B := by
    refine ⟨B, hB, ?_⟩
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hbound] with n hn
    let sq : ℝ → ℝ := fun x => x^2
    have hsq : Measurable sq := measurable_id.pow_const _
    have hI := (integrable_map_measure hsq.aestronglyMeasurable (hT (n+1)).aemeasurable).mpr hn.1
    rw [← hFmap n] at hI
    refine ⟨(integrable_map_measure hsq.aestronglyMeasurable (hf n).aemeasurable).mp hI, ?_⟩
    change (∫ p, sq (F n p) ∂c.toMeasure) ≤ B
    rw [← integral_map (hf n).aemeasurable hsq.aestronglyMeasurable,
      hFmap n, integral_map (hT (n+1)).aemeasurable hsq.aestronglyMeasurable]
    exact hn.2
  obtain ⟨hGI, hlim⟩ := integrable_and_tendsto_integral_of_ae_of_eventually_square_bound hf hFG hL2
  have hInt : Integrable (factorialTest φ) m.toMeasure := by
    have hI := (integrable_map_measure measurable_id.aestronglyMeasurable hg.aemeasurable).mpr hGI
    rw [hGmap] at hI
    exact (integrable_map_measure measurable_id.aestronglyMeasurable ht.aemeasurable).mp hI
  have hGint : (∫ p, G p ∂c.toMeasure) = ∫ ω, factorialTest φ ω ∂m.toMeasure := by
    change (∫ p, id (G p) ∂c.toMeasure) = ∫ ω, id (factorialTest φ ω) ∂m.toMeasure
    rw [← integral_map hg.aemeasurable measurable_id.aestronglyMeasurable,
      hGmap, integral_map ht.aemeasurable measurable_id.aestronglyMeasurable]
  let ε (n : ℕ) := ∫ x, correlationTest (scaledInverseLaguerreKernel η.value (n+1)) φ x
    ∂(Measure.pi fun _ : Fin r => positiveLebesgue)
  have hε (n : ℕ) : (∫ p, F n p ∂c.toMeasure) = ε n := by
    change (∫ p, id (F n p) ∂c.toMeasure) = _
    rw [← integral_map (hf n).aemeasurable measurable_id.aestronglyMeasurable, hFmap n,
      integral_map (hT (n+1)).aemeasurable measurable_id.aestronglyMeasurable]
    obtain ⟨D, hD⟩ := InverseWishart.exists_norm_bound_of_compactSupport hφ hs
    exact (InverseWishart.finiteInverseLaguerreCorrelation_bounded η.value η.admissible
      (Nat.succ_pos n) φ hφ.measurable hD).2.2
  have hlim₁ : Tendsto ε atTop (𝓝 (∫ ω, factorialTest φ ω ∂m.toMeasure)) := by
    rw [← hGint]
    exact hlim.congr hε
  obtain ⟨hKI, hlim₂⟩ := InverseWishart.correlationIntegral_tendsto_of_hardEdge
    InverseWishart.laguerreHardEdgeLimit η.value η.admissible hφ hs
  exact ⟨hInt, hKI, tendsto_nhds_unique hlim₁ (hlim₂.comp (tendsto_add_atTop_nat 1))⟩

end ISDE
