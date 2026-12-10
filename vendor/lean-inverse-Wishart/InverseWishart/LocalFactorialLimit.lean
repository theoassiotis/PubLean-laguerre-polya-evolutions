module

public import InverseWishart.LocalParticleMoments
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! Passing the compact factorial integrals to the recovered spectrum in Proposition 4.2. -/

@[expose] public section

open scoped BigOperators Classical ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace InverseWishart

open Draft

private theorem uniformIntegrable_one_of_square_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {F : ℕ → X → ℝ} {B : ℝ} (hB : 0 < B)
    (hF : ∀ n, Measurable (F n))
    (hF₂ : ∀ n, Integrable (fun x => (F n x)^2) μ ∧ (∫ x, (F n x)^2 ∂μ) ≤ B) :
    UniformIntegrable F 1 μ := by
  have hF₁ (n) : Integrable (F n) μ :=
    ((memLp_two_iff_integrable_sq (hF n).aestronglyMeasurable).mpr (hF₂ n).1).integrable (by norm_num)
  apply uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hF n).aestronglyMeasurable)
  intro ε hε
  by_cases hεtop : ε = ⊤
  · exact ⟨1, fun _ => hεtop ▸ le_top⟩
  have hεR : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  let C₀ := B / ε.toReal + 1
  have hC : 0 < C₀ := by dsimp [C₀]; positivity
  let C : ℝ≥0 := ⟨C₀, hC.le⟩
  refine ⟨C, fun n => ?_⟩
  let S := {x : X | C ≤ ‖F n x‖₊}
  have hS : MeasurableSet S := measurableSet_le measurable_const (hF n).nnnorm
  let f := S.indicator (F n)
  have hf : Integrable f μ := (hF₁ n).indicator hS
  have hI : Integrable (fun x => (F n x)^2 / C₀) μ := (hF₂ n).1.div_const _
  have hfI : (∫ x, ‖f x‖ ∂μ) ≤ B / C₀ := by
    calc
      _ ≤ ∫ x, (F n x)^2 / C₀ ∂μ := by
        apply integral_mono hf.norm hI
        intro x
        change ‖S.indicator (F n) x‖ ≤ _
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx, Real.norm_eq_abs, le_div_iff₀ hC]
          have hx' : C₀ ≤ |F n x| := hx
          simpa only [sq_abs, ← pow_two] using mul_le_mul_of_nonneg_left hx' (abs_nonneg (F n x))
        · rw [indicator_of_notMem hx, norm_zero]
          positivity
      _ ≤ _ := by rw [integral_div]; exact div_le_div_of_nonneg_right (hF₂ n).2 hC.le
  have hCu : B / C₀ ≤ ε.toReal := by
    apply (div_le_iff₀ hC).mpr
    have h := (div_le_iff₀ hεR).mp (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num) :
      B / ε.toReal ≤ C₀)
    simpa only [mul_comm] using h
  change eLpNorm f 1 μ ≤ ε
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hf,
    ← ENNReal.ofReal_toReal hεtop]
  · exact ENNReal.ofReal_le_ofReal (hfI.trans hCu)
  · exact hf.aestronglyMeasurable

private theorem integrable_and_tendsto_integral_of_ae_of_eventually_square_bound
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : ℕ → X → ℝ} {G : X → ℝ} (hF : ∀ N, Measurable (F N))
    (hFG : ∀ᵐ x ∂μ, Tendsto (fun N => F N x) atTop (𝓝 (G x)))
    (hB : ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop,
      Integrable (fun x => (F N x)^2) μ ∧ (∫ x, (F N x)^2 ∂μ) ≤ B) :
    Integrable G μ ∧
      Tendsto (fun N => ∫ x, F N x ∂μ) atTop (𝓝 (∫ x, G x ∂μ)) := by
  obtain ⟨B, hB, hev⟩ := hB
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let f := fun n => F (n + N₀)
  have hf (n) : Measurable (f n) := hF _
  have hi (n) : Integrable (f n) μ :=
    ((memLp_two_iff_integrable_sq (hf n).aestronglyMeasurable).mpr
      (hN₀ (n+N₀) (Nat.le_add_left ..)).1).integrable (by norm_num)
  have hfg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (G x)) := by
    filter_upwards [hFG] with x hx
    exact (tendsto_add_atTop_iff_nat N₀).mpr hx
  have hUI : UniformIntegrable f 1 μ := uniformIntegrable_one_of_square_bound hB hf
    (fun n => hN₀ (n+N₀) (Nat.le_add_left ..))
  have hG := hUI.integrable_of_ae_tendsto hfg
  have hLp := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hf n).aestronglyMeasurable) (memLp_one_iff_integrable.mpr hG)
    hUI.unifIntegrable hfg
  refine ⟨hG, (tendsto_add_atTop_iff_nat N₀).mp ?_⟩
  exact tendsto_integral_of_L1' G (Eventually.of_forall hi) hLp

theorem measurable_factorialTest {r : ℕ} {φ : (Fin r → Positive) → ℝ} (hφ : Measurable φ) :
    Measurable (factorialTest φ) := by
  have he (i : ℕ) : Measurable (fun ω : Omega => alphaPlus ω i) :=
    (measurable_pi_apply i).comp <| measurable_fst.comp <| measurable_fst.comp measurable_subtype_coe
  have : Countable (Fin r ↪ ℕ) :=
    (Function.Embedding.coe_injective (α := Fin r) (β := ℕ)).countable
  unfold factorialTest
  apply Measurable.tsum
  intro e
  let S := {ω : Omega | ∀ j, 0 < alphaPlus ω (e j)}
  have hS : MeasurableSet S := by
    simp only [S, ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (he (e j))
  have hm : Measurable (fun ω : S => φ (fun j => ⟨alphaPlus ω.val (e j), ω.property j⟩)) := by
    apply hφ.comp
    exact measurable_pi_iff.mpr fun j => ((he (e j)).comp measurable_subtype_coe).subtype_mk
  exact hm.dite measurable_const hS

/-- The full factorial correlation equalities of Proposition 4.2, conditional on
finite Weyl integration, measurable recovery and the ordinary Laguerre hard-edge limit. -/
theorem inverseBesselFactorialIdentity_of_hardEdge (hW : FiniteWeylFormula)
    (hK : LaguerreHardEdgeLimit) {ν : ℝ} (hν : -1 < ν)
    {M : ProbabilityMeasure InfiniteHermitian} (hM : IsInverseWishart ν M)
    {R : InfiniteHermitian → Omega} (hR : Measurable R)
    (hrec : ∀ᵐ A ∂(M : Measure InfiniteHermitian), Recovers A (R A))
    {m : ProbabilityMeasure Omega} (hm : (M : Measure InfiniteHermitian).map R = (m : Measure Omega))
    {r : ℕ} {φ : (Fin r → Positive) → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (factorialTest φ) (m : Measure Omega) ∧
    Integrable (correlationTest (inverseBesselKernel ν) φ) (Measure.pi fun _ : Fin r => positiveLebesgue) ∧
    (∫ ω, factorialTest φ ω ∂(m : Measure Omega)) =
      ∫ x, correlationTest (inverseBesselKernel ν) φ x ∂(Measure.pi fun _ : Fin r => positiveLebesgue) := by
  let F := fun N A => finiteFactorialTest φ (scaledCornerEigenvalues N A)
  let G := factorialTest φ ∘ R
  have hf (N) : Measurable (F N) :=
    (measurable_finiteFactorialTest hφ.measurable).comp (measurable_scaledCornerEigenvalues hW N)
  have hFG : ∀ᵐ A ∂(M : Measure InfiniteHermitian), Tendsto (fun N => F N A) atTop (𝓝 (G A)) := by
    filter_upwards [inverseWishart_ae_positiveInfinite hW hM, hrec] with A hA hrA
    exact factorialTest_tendsto_of_recovery hA hrA hφ hs
  obtain ⟨hG, hlim⟩ := integrable_and_tendsto_integral_of_ae_of_eventually_square_bound hf hFG
    (eventual_square_integral_bound_of_kernelLimit hW
      (inverseLaguerreKernelLimit_of_hardEdge hK) hν hM hφ hs)
  obtain ⟨hi, hlim'⟩ := correlationIntegral_tendsto_of_hardEdge hK ν hν hφ hs
  have hg := measurable_factorialTest hφ.measurable
  have hI : Integrable (factorialTest φ) (m : Measure Omega) := by
    rw [← hm, integrable_map_measure hg.aestronglyMeasurable hR.aemeasurable]
    exact hG
  have hev : ∀ᶠ N in atTop, (∫ A, F N A ∂(M : Measure InfiniteHermitian)) =
        ∫ x, correlationTest (scaledInverseLaguerreKernel ν N) φ x
          ∂(Measure.pi fun _ : Fin r => positiveLebesgue) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    cases N with
    | zero => omega
    | succ n =>
      have hmap := map_scaledCornerEigenvalues_of_weyl hW hν hM n
      have hmeas := measurable_scaledCornerEigenvalues hW (n+1)
      have hf' := measurable_finiteFactorialTest (N := n+1) hφ.measurable
      obtain ⟨B, hB⟩ := exists_norm_bound_of_compactSupport hφ hs
      change (∫ A, finiteFactorialTest φ (scaledCornerEigenvalues (n+1) A)
        ∂(M : Measure InfiniteHermitian)) = _
      rw [← integral_map hmeas.aemeasurable hf'.aestronglyMeasurable, hmap]
      exact (finiteInverseLaguerreCorrelation_bounded ν hν hN φ hφ.measurable hB).2.2
  refine ⟨hI, hi, ?_⟩
  rw [← hm, integral_map hR.aemeasurable hg.aestronglyMeasurable]
  exact tendsto_nhds_unique hlim (hlim'.congr' (hev.mono fun _ h => h.symm))

end InverseWishart
