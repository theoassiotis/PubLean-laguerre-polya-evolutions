import ISDE.Probability.LevyDeterministicBracket
import ISDE.WeakSolution
import MatrixBougerol.BrownianCharacterizationAssembly
import MatrixBougerol.FiniteLinearItoAssembly

/-! Unit diagonal and zero off-diagonal brackets determine a Brownian
family in the given filtration. Finite restrictions yield independence
of all driver paths and of the full increment from the common past. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ISDE

open MatrixBougerol.BrownianCharacterizationAssembly
open MatrixBougerol.FiniteLinearItoAssembly

variable {Ω ι : Type*} [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section Finite

variable [Fintype ι]

/-- Each deterministic projection of a finite residual family with unit
diagonal and vanishing off-diagonal brackets has the exact Gaussian
increment law on each event in the given filtration past. -/
theorem map_restrict_projection_of_deterministicBrackets
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (B : ι → Time → Ω → ℝ) (hB : ∀ i, Martingale (B i) ℱ P)
    (hBc : ∀ᵐ w ∂P, ∀ i, Continuous (fun t => B i t w))
    (hProd : ∀ i j, Martingale (fun (t : Time) w =>
      B i t w * B j t w - if i = j then (t : ℝ) else 0) ℱ P)
    {s t : Time} (hst : s ≤ t) (θ : ι → ℝ) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (fun w => ∑ i, θ i * (B i t w - B i s w)) =
      P A • gaussianReal 0 ((t-s) * (∑ i, θ i ^ 2).toNNReal) := by
  classical
  let M := finiteLinearProcess θ B
  let v : ℝ≥0 := (∑ i, θ i ^ 2).toNNReal
  have hv : (v : ℝ) = ∑ i, θ i ^ 2 := Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hM : Martingale M ℱ P := finite_linear_martingale ℱ θ B hB
  have hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w) :=
    hBc.mono fun _ hw => continuous_finsetSum _ fun i _ => continuous_const.mul (hw i)
  let c (i : ι × ι) := θ i.1 * θ i.2
  let U (i : ι × ι) (r : Time) (w : Ω) :=
    B i.1 r w * B i.2 r w - if i.1 = i.2 then (r : ℝ) else 0
  have hV : Martingale (fun (r : Time) w => M r w ^ 2 - (v : ℝ) * (r : ℝ)) ℱ P := by
    convert finite_linear_martingale ℱ c U (fun i => hProd i.1 i.2) using 1
    funext r w
    simp only [M, finiteLinearProcess, c, U, hv, mul_sub, Finset.sum_sub_distrib]
    rw [pow_two, Finset.sum_mul, Finset.sum_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp [pow_two]
      · intro j _ hji
        simp [hji.symm]
      · simp
  have h := map_restrict_increment_of_deterministicBracket ℱ M hM hMc v hV hst A hA
  have he : (fun w => M t w - M s w) = fun w => ∑ i, θ i * (B i t w - B i s w) := by
    funext w
    simp only [M, finiteLinearProcess, mul_sub, Finset.sum_sub_distrib]
  simpa only [he, v, mul_comm v (t-s)] using h

/-- Jointly Gaussian independent Brownian paths and the past independence
of each finite vector increment, from its compensated product martingales. -/
theorem brownian_family_of_deterministicBrackets
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (B : ι → Time → Ω → ℝ) (hB : ∀ i, Martingale (B i) ℱ P)
    (hBc : ∀ᵐ w ∂P, ∀ i, Continuous (fun t => B i t w))
    (hB0 : ∀ᵐ w ∂P, ∀ i, B i 0 w = 0)
    (hProd : ∀ i j, Martingale (fun (t : Time) w =>
      B i t w * B j t w - if i = j then (t : ℝ) else 0) ℱ P) :
    IsGaussianProcess (fun p : Σ _ : ι, Time => B p.1 p.2) P ∧
      (∀ i, IsBrownianReal (B i) P) ∧ iIndepFun (fun i w t => B i t w) P ∧
      ∀ s t : Time, s ≤ t → Indep
        (MeasurableSpace.comap (fun w i => B i t w - B i s w) inferInstance) (ℱ s) P := by
  let Z (t : Time) (w : Ω) (i : ι) := B i t w
  have hZa : StronglyAdapted ℱ Z := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => (hB i).stronglyMeasurable t |>.measurable).stronglyMeasurable
  have hZc : ∀ᵐ w ∂P, Continuous (fun t => Z t w) :=
    hBc.mono fun _ hw => continuous_pi hw
  have hZ0 : Z 0 =ᵐ[P] 0 := hB0.mono fun _ hw => funext hw
  have hevents : ∀ s t, s ≤ t → ∀ θ : ι → ℝ, ∀ A, MeasurableSet[ℱ s] A →
      (P.restrict A).map (fun w => ∑ i, θ i * (Z t w i - Z s w i)) =
        P A • gaussianReal 0 ((t-s) * (∑ i, θ i ^ 2).toNNReal) :=
    fun _ _ hst θ A hA => map_restrict_projection_of_deterministicBrackets ℱ B hB hBc hProd hst θ A hA
  obtain ⟨hG, hBrown, hInd⟩ := brownian_family_of_projection_event_laws ℱ Z hZa hZc hZ0 hevents
  refine ⟨hG, hBrown, hInd, ?_⟩
  intro s t hst
  exact (gaussianLaw_and_indep_of_projection_event_laws (ℱ s) (ℱ.le s)
    (fun w => Z t w - Z s w) (((hZa t).mono (ℱ.le t)).sub ((hZa s).mono (ℱ.le s))).measurable
    (t-s) (hevents s t hst)).2

end Finite



theorem brownianDrivers_of_deterministicBrackets
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (B : ι → Ω → Path ℝ) (hB : ∀ i, Martingale (fun t w => B i w t) ℱ P)
    (hB0 : ∀ᵐ w ∂P, ∀ i, B i w 0 = 0)
    (hProd : ∀ i j, Martingale (fun (t : Time) w =>
      B i w t * B j w t - if i = j then (t : ℝ) else 0) ℱ P) :
    BrownianDrivers P ℱ B := by
  have hEval (i : ι) (t : Time) : Measurable[ℱ t] (fun w => B i w t) :=
    ((hB i).stronglyMeasurable t).measurable
  have hAmbient (i : ι) (t : Time) : Measurable (fun w => B i w t) :=
    (hEval i t).mono (ℱ.le t) le_rfl
  have hPath (i : ι) : Measurable (B i) := ContinuousMap.measurable_iff_eval.mpr (hAmbient i)
  have hFinite (J : Finset ι) := brownian_family_of_deterministicBrackets ℱ
    (fun (i : J) t w => B i.1 w t) (fun i => hB i.1)
    (Eventually.of_forall fun w i => (B i.1 w).continuous)
    (hB0.mono fun _ hw i => hw i.1)
    (fun i j => by simpa only [Subtype.coe_inj] using hProd i.1 j.1)
  refine ⟨hEval, hPath, hB0, ?_, ?_⟩
  · apply iIndepFun_iff_finset.mpr
    intro J
    have h := (hFinite J).2.2.1
    rw [iIndepFun_iff_iIndep] at h ⊢
    have he (i : J) : MeasurableSpace.comap (B i.1) inferInstance =
        MeasurableSpace.comap (fun w t => B i.1 w t) inferInstance := by
      rw [show (inferInstance : MeasurableSpace (Path ℝ)) =
          ⨆ t : Time, MeasurableSpace.comap (fun p : Path ℝ => p t) inferInstance from
          ContinuousMap.measurableSpace_eq_iSup_comap_eval,
        MeasurableSpace.comap_iSup, MeasurableSpace.comap_process_pi]
      simp only [MeasurableSpace.comap_comp, Function.comp_def]
    change iIndep (fun i : J => MeasurableSpace.comap (B i.1) inferInstance) P
    simpa only [he] using h
  · intro s t hst
    constructor
    · intro i
      have hSquare : Martingale (fun (u : Time) w => (B i w u)^2 - ((1 : ℝ≥0) : ℝ) * (u : ℝ)) ℱ P := by
        simpa only [pow_two, ite_true, NNReal.coe_one, one_mul] using hProd i i
      have h := map_restrict_increment_of_deterministicBracket ℱ
        (fun u w => B i w u) (hB i) (Eventually.of_forall fun w => (B i w).continuous)
        1 hSquare hst Set.univ (@MeasurableSet.univ Ω (ℱ s))
      simpa only [Measure.restrict_univ, measure_univ, one_smul, one_mul] using h
    · let X (i : ι) (w : Ω) := B i w t - B i w s
      let m (J : Finset ι) := MeasurableSpace.comap (fun w (i : J) => X i.1 w) inferInstance
      have hmJ (J : Finset ι) : m J = ⨆ i : J, MeasurableSpace.comap (X i.1) inferInstance :=
        MeasurableSpace.comap_process_pi (fun i : J => X i.1)
      have hm : Monotone m := by
        intro J K hJK
        rw [hmJ, hmJ]
        exact iSup_le fun i => le_iSup_of_le (⟨i.1, hJK i.2⟩ : K) le_rfl
      have hLe (J : Finset ι) : m J ≤ (inferInstance : MeasurableSpace Ω) :=
        measurable_iff_comap_le.mp (Measurable.of_eval fun i => (hAmbient i.1 t).sub (hAmbient i.1 s))
      have heq : (⨆ J, m J) = MeasurableSpace.comap (fun w i => X i w) inferInstance := by
        rw [MeasurableSpace.comap_process_pi]
        refine le_antisymm (iSup_le fun J => ?_) (iSup_le fun i => ?_)
        · rw [hmJ]
          exact iSup_le fun i => le_iSup_of_le i.1 le_rfl
        · apply le_iSup_of_le ({i} : Finset ι)
          rw [hmJ]
          exact le_iSup_of_le (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset ι)) le_rfl
      rw [← heq]
      exact indep_iSup_of_monotone (fun J => (hFinite J).2.2.2 s t hst)
        hLe (ℱ.le s) hm

end ISDE
