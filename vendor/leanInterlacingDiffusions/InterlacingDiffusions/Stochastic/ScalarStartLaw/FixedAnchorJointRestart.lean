module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GlobalRestartLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelFactor

/-! Whole-path restart of independent coordinates from jointly random initial
states on a common Brownian basis. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.RelativeNullAugmentation
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {L C : ℝ≥0}
  (hσ : LipschitzWith L σ) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
  (Z : ∀ i x, GlobalScalarSolution P (B i) (hB i) ℱ (hBa i) (hind i) σ hσ.continuous x)

/-- Raw joint path of the actual deterministic-start coordinate family,
indexed by coordinate and then time. -/
def globalScalarJointPath (x : ι → ℝ) (ω : Ω) (p : ι × ℝ≥0) : ℝ :=
  (Z p.1 (x p.1)).path p.2 ω

theorem globalScalarJointPath_measurable (x : ι → ℝ) :
    Measurable (globalScalarJointPath hσ Z x) :=
  Measurable.of_eval fun p => (((Z p.1 (x p.1)).adapted p.2).mono (ℱ.le p.2)).measurable

/-- Actual joint deterministic path laws are measurable in all starting
coordinates. This conclusion does not require the drivers to be independent. -/
theorem measurable_globalScalarJointPath_law [Fintype ι] :
    Measurable (fun x => Measure.map (globalScalarJointPath hσ Z x) P) := by
  apply measurable_path_law_of_coordinate_tendstoInMeasure
    (globalScalarJointPath hσ Z)
    (fun x p => (((Z p.1 (x p.1)).adapted p.2).mono (ℱ.le p.2)).measurable)
  intro xs x hx p
  exact globalScalarSolutions_tendstoInMeasure_of_start hσ (Z p.1)
    (((continuous_apply p.1).tendsto x).comp hx) p.2

include hσb

/-- Independence of the full vector of drivers from an initial sigma algebra
passes to the full vector of deterministic-start solutions. -/
theorem globalScalarJointPath_indep (x : ι → ℝ) {m : MeasurableSpace Ω}
    (hI : Indep (MeasurableSpace.comap (fun ω i t => B i t ω) inferInstance) m P) :
    Indep (MeasurableSpace.comap (globalScalarJointPath hσ Z x) inferInstance) m P := by
  let β := fun ω i t => B i t ω
  let mβ := MeasurableSpace.comap β inferInstance
  have hProj (i : ι) :
      MeasurableSpace.comap (fun ω t => B i t ω) inferInstance ≤ mβ :=
    MeasurableSpace.comap_le_comap_of_eq_comp _ (measurable_pi_apply i) rfl
  have hpath : Measurable[relativeCompletion P mβ] (globalScalarJointPath hσ Z x) := by
    let : MeasurableSpace Ω := relativeCompletion P mβ
    apply Measurable.of_eval
    intro p
    have he := (measurable_pi_apply p.2).comp
      (global_scalar_path_measurable_brownian_completion hσ hσb (Z p.1 (x p.1)))
    exact he.mono (relativeCompletion_mono P (hProj p.1)) le_rfl
  exact indep_of_indep_of_le_left (indep_relativeCompletion_left P hI) hpath.comap_le

/-- Independence of the raw Brownian coordinates gives the product law of
the actual deterministic-start coordinate paths. -/
theorem globalScalarJointPath_product_law [Fintype ι]
    (hI : iIndepFun (fun i ω t => B i t ω) P) (x : ι → ℝ) :
    Measure.map (fun ω i t => (Z i (x i)).path t ω) P =
      Measure.pi (fun i => Measure.map (fun ω t => (Z i (x i)).path t ω) P) := by
  choose D hD hEq using fun i => exists_measurable_global_scalar_path_map hσ hσb (Z i (x i))
  have hEq' (i : ι) : (fun ω => D i (fun t => B i t ω)) =ᵐ[P] (fun ω t => (Z i (x i)).path t ω) :=
    (hEq i).mono fun ω hw => funext fun t => (hw t).symm
  have hProd := (hI.comp D hD).congr hEq'
  exact hProd.map_fun_eq_pi_map (fun i => (Measurable.of_eval (fun t =>
    (((Z i (x i)).adapted t).mono (ℱ.le t)).measurable)).aemeasurable)

/-- All random-start solution coordinates are jointly the mixture of
deterministic-start joint path laws, conditional on each event measurable at
the initial time. The rounded starts are chosen together; no independence of
their initial values is required. -/
theorem randomInitialScalarJointPath_law_eq_bind [Fintype ι]
    {η : Ω → ι → ℝ}
    (Y : ∀ i, RandomInitialScalarSolution P (B i) (hB i) ℱ (hBa i) (hind i)
      σ hσ.continuous (fun ω => η ω i))
    (hη2 : ∀ i, MemLp (fun ω => η ω i) 2 P)
    (hIndependent : Indep
      (MeasurableSpace.comap (fun ω i t => B i t ω) inferInstance) (ℱ 0) P)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    Measure.map (fun ω (p : ι × ℝ≥0) => (Y p.1).path p.2 ω) (P.restrict A) =
      (Measure.map η (P.restrict A)).bind
        (fun x => Measure.map (globalScalarJointPath hσ Z x) P) := by
  let i (n : ℕ) (ω : Ω) (j : ι) := roundedStartIndex n (η ω j)
  let v (n : ℕ) (k : ι → ℤ) (j : ι) := roundedStartValue n (k j)
  let ξ (n : ℕ) (ω : Ω) := v n (i n ω)
  have hη₀ (j : ι) : Measurable[ℱ 0] (fun ω => η ω j) :=
    (Y j).initial_stronglyMeasurable.measurable
  have hiEval (n : ℕ) (j : ι) : Measurable[ℱ 0] (fun ω => i n ω j) :=
    (measurable_roundedStartIndex n).comp (hη₀ j)
  have hi (n : ℕ) : Measurable[ℱ 0] (i n) := by
    let : MeasurableSpace Ω := ℱ 0
    exact Measurable.of_eval (hiEval n)
  have hv (n : ℕ) : Measurable (v n) := Measurable.of_eval fun j =>
    (measurable_roundedStartValue n).comp (measurable_pi_apply j)
  have hξ (n : ℕ) : Measurable (ξ n) := (hv n).comp ((hi n).mono (ℱ.le 0) le_rfl)
  have hη : Measurable η := Measurable.of_eval fun j => (hη₀ j).mono (ℱ.le 0) le_rfl
  let X (n : ℕ) (j : ι) :
      RandomInitialScalarSolution P (B j) (hB j) ℱ (hBa j) (hind j) σ hσ.continuous
        (fun ω => ξ n ω j) :=
    countableStartScalarSolution (hiEval n j) (fun k => Z j (roundedStartValue n k))
  have hDist (n : ℕ) (j : ι) (ω : Ω) : ‖ξ n ω j - η ω j‖ ≤ 1 / (n + 1 : ℝ) := by
    rw [norm_sub_rev, Real.norm_eq_abs]
    exact abs_sub_roundedStartValue_le n (η ω j)
  have hDLp (n : ℕ) (j : ι) : MemLp (fun ω => ξ n ω j - η ω j) 2 P :=
    (memLp_const (1 / (n + 1 : ℝ))).of_le
      ((((hξ n).eval (a := j)).sub (hη.eval (a := j))).aestronglyMeasurable) (by
        filter_upwards [] with ω
        exact (hDist n j ω).trans (le_abs_self _))
  have hξ2 (n : ℕ) (j : ι) : MemLp (fun ω => ξ n ω j) 2 P := by
    have he : (fun ω => ξ n ω j - η ω j) + (fun ω => η ω j) = fun ω => ξ n ω j :=
      funext fun ω => by simp only [Pi.add_apply, sub_add_cancel]
    exact he ▸ (hDLp n j).add (hη2 j)
  have hSq (n : ℕ) (j : ι) : (∫ ω, (ξ n ω j - η ω j)^2 ∂P) ≤ (1 / (n + 1 : ℝ))^2 := by
    have he : (∫ _ : Ω, (1 / (n + 1 : ℝ))^2 ∂P) = (1 / (n + 1 : ℝ))^2 := by
      simp [integral_const]
    rw [← he]
    refine integral_mono (hDLp n j).integrable_sq (integrable_const _) (fun ω => ?_)
    rw [← sq_abs (ξ n ω j - η ω j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hDist n j ω) _
  have hStart (j : ι) : Tendsto (fun n => ∫ ω, (ξ n ω j - η ω j)^2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => hSq n j) ?_
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0)).pow 2
  have hClose (p : ι × ℝ≥0) :
      TendstoInMeasure P (fun n => (X n p.1).path p.2) atTop ((Y p.1).path p.2) := by
    apply real_tendstoInMeasure_of_mean_square_tendsto
    · exact fun n => (((X n p.1).martingale_memLp_of_bounded C hσb (hξ2 n p.1)).2 p.2).sub
        (((Y p.1).martingale_memLp_of_bounded C hσb (hη2 p.1)).2 p.2)
    · refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
        (fun n => randomInitialScalarSolution_squareStability (X n p.1) (Y p.1)
          L C hσ hσb (hξ2 n p.1) (hη2 p.1) p.2) ?_
      simpa only [mul_zero, zero_mul] using
        ((hStart p.1).const_mul 2).mul_const (Real.exp (2 * (L : ℝ)^2 * (p.2 : ℝ)))
  let K (x : ι → ℝ) := Measure.map (globalScalarJointPath hσ Z x) P
  have hK : Measurable K := measurable_globalScalarJointPath_law hσ Z
  have hMix (n : ℕ) :
      Measure.map (fun ω (p : ι × ℝ≥0) => (X n p.1).path p.2 ω) (P.restrict A) =
        (Measure.map (ξ n) (P.restrict A)).bind K := by
    have h := countable_select_map_restrict_eq_bind (P := P) (ℱ.le 0) (hi n)
      (X := fun k => globalScalarJointPath hσ Z (v n k))
      (fun k => globalScalarJointPath_measurable hσ Z (v n k))
      (fun k => (globalScalarJointPath_indep hσ hσb Z (v n k) hIndependent).symm) hA
    change _ = (Measure.map (v n ∘ i n) (P.restrict A)).bind K
    rw [← Measure.map_map (hv n) ((hi n).mono (ℱ.le 0) le_rfl),
      Measure.bind_map (hv n).aemeasurable hK.aemeasurable]
    exact h
  have hξlim (ω : Ω) : Tendsto (fun n => ξ n ω) atTop (𝓝 (η ω)) :=
    tendsto_pi_nhds.mpr fun j => roundedStartValue_tendsto (η ω j)
  exact pathLaw_eq_bind_of_coordinate_limit
    (globalScalarJointPath hσ Z)
    (fun x p => (((Z p.1 (x p.1)).adapted p.2).mono (ℱ.le p.2)).measurable) hK
    (fun _ x h p => globalScalarSolutions_tendstoInMeasure_of_start hσ (Z p.1)
      (((continuous_apply p.1).tendsto x).comp h) p.2)
    ξ η hξ hη (ae_of_all _ hξlim)
    (fun n ω (p : ι × ℝ≥0) => (X n p.1).path p.2 ω)
    (fun ω p => (Y p.1).path p.2 ω)
    (fun n p => (((X n p.1).adapted p.2).mono (ℱ.le p.2)).measurable)
    (fun p => (((Y p.1).adapted p.2).mono (ℱ.le p.2)).measurable)
    (fun p ε hε => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hClose p ε hε)
      (fun _ => bot_le) (fun _ => Measure.restrict_le_self _)) hMix

end InterlacingDiffusions.Stochastic.ScalarStartLaw
