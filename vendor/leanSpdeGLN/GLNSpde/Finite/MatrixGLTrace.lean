module

public import GLNSpde.Finite.MatrixGLBrownian
public import InterlacingDiffusions.Stochastic.FullMeasureTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector

/-! Continuous-path and probability-law realization of the actual GL matrix
construction. Full-measure restriction retains the original adaptedness and
the entire future-increment independence contract. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open MatrixBougerol.FiniteBrownianFiltration
open InterlacingDiffusions.Stochastic

namespace GLNSpde

open Draft

local instance matrixSecondCountable (n : ℕ) : SecondCountableTopology (ComplexMatrix n) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))

local instance matrixPseudoMetrizable (n : ℕ) : TopologicalSpace.PseudoMetrizableSpace (ComplexMatrix n) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℂ))

/-- Convergence in measure pulls back under an actual measure-preserving
map; measurability is required only for the approximating sequence. -/
theorem matrix_tendstoInMeasure_pullback {Ω Ω' E : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    [PseudoEMetricSpace E] {P : Measure Ω} {Q : Measure Ω'}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (f : Ω' → Ω) (hf : MeasurePreserving f Q P)
    (X : ℕ → Ω → E) (Y : Ω → E) (hX : ∀ m, AEStronglyMeasurable (X m) P)
    (hXY : TendstoInMeasure P X atTop Y) :
    TendstoInMeasure Q (fun m => X m ∘ f) atTop (Y ∘ f) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun m => (hX m).comp_measurePreserving hf)).mpr
  intro ns hns
  obtain ⟨φ, hφ, hφa⟩ := (hXY.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨φ, hφ, hf.quasiMeasurePreserving.ae hφa⟩

private theorem matrix_iIndepFun_pullback {Ω Ω' ι : Type*} [Fintype ι]
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {E : ι → Type*} {mE : ∀ i, MeasurableSpace (E i)}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω' → Ω) (hf : MeasurePreserving f Q P)
    (X : ∀ i, Ω → E i) (hX : ∀ i, Measurable (X i))
    (h : iIndepFun X P) : iIndepFun (fun i => X i ∘ f) Q := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S A hA
  have hm (i : ι) (hi : i ∈ S) : MeasurableSet (X i ⁻¹' A i) :=
    (hA i hi).preimage (hX i)
  have hInter : MeasurableSet (⋂ i ∈ S, X i ⁻¹' A i) := .biInter S.countable_toSet hm
  have he : (⋂ i ∈ S, (X i ∘ f) ⁻¹' A i) = f ⁻¹' (⋂ i ∈ S, X i ⁻¹' A i) := by
    ext ω
    simp only [mem_iInter, mem_preimage, Function.comp_apply]
  rw [he, hf.measure_preimage hInter.nullMeasurableSet, h S hA]
  apply Finset.prod_congr rfl
  intro i hi
  exact (hf.measure_preimage (hm i hi).nullMeasurableSet).symm

set_option backward.isDefEq.respectTransparency false in


theorem paper_matrix_pathLaw_of_raw {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (θ : ℝ) (A : ComplexMatrix n)
    (D : MatrixDriver n → Time → Ω → ℝ) (hD : ∀ a, IsBrownianReal (D a) P)
    (F : Filtration Time mΩ) (hDa : ∀ a, StronglyAdapted F (D a))
    (hDI : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω a => D a t ω - D a s ω) inferInstance) (F s) P)
    (hDpath : iIndepFun (fun a ω t => D a t ω) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = A) (hMu : ∀ᵐ ω ∂P, ∀ t, IsUnit (M t ω))
    (hMI : ∀ i j T, TendstoInMeasure P (fun m => rawGLMatrixItoSum M D i j T m) atTop
      (fun ω => M T ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ) * M t ω i j) T)) :
    ∃ μ : PathLaw (ComplexMatrix n), startsAt μ A ∧ solvesGLMatrix θ μ := by
  have hDm (a t) : Measurable (D a t) := ((hDa a t).mono (F.le t)).measurable
  have hMm (t) : Measurable (M t) := ((hMa t).mono (F.le t)).measurable
  have hgood : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) ∧ ∀ a, Continuous (fun t => D a t ω) :=
    hMc.and (ae_all_iff.mpr fun a => (hD a).cont)
  obtain ⟨G, hG, hfull, hprops⟩ := exists_measurable_full_set hgood
  let Q : Measure G := P.comap Subtype.val
  haveI : IsProbabilityMeasure Q := fullMeasureTrace_probability G hG hfull
  have hMP : MeasurePreserving (Subtype.val : G → Ω) Q P := fullMeasureTrace_inclusion P G hG hfull
  let Y : G → Path (ComplexMatrix n) := fun ω => ⟨fun t => M t ω, (hprops ω ω.property).1⟩
  let C : MatrixDriver n → G → Path ℝ := fun a ω => ⟨fun t => D a t ω, (hprops ω ω.property).2 a⟩
  let Ft := traceFiltration F G
  have hY : Measurable Y := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (hMm t).comp measurable_subtype_coe
  have hC (a) : Measurable (C a) := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (hDm a t).comp measurable_subtype_coe
  have hYt (t) : Measurable[Ft t] (fun ω => Y ω t) :=
    (hMa t).measurable.comp (comap_measurable Subtype.val)
  have hCt (a t) : Measurable[Ft t] (fun ω => C a ω t) :=
    (hDa a t).measurable.comp (comap_measurable Subtype.val)
  have hBind : iIndepFun C Q := by
    apply iIndepFun_continuousPaths_of_raw
    exact matrix_iIndepFun_pullback _ hMP _
      (fun a => Measurable.of_eval fun t => hDm a t) hDpath
  have hBt (a) : IsBrownianReal (fun t ω => C a ω t) Q :=
    ⟨traceProcess_isPreBrownian (hD a).toIsPreBrownianReal G hG hfull,
      Eventually.of_forall fun ω => (hprops ω ω.property).2 a⟩
  have hBinc (s t) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω a => C a ω t - C a ω s) inferInstance) (Ft s) Q := by
    have hp := independence_pullback Subtype.val hMP _ _
      (Measurable.of_eval fun a => (hDm a t).sub (hDm a s)).comap_le (F.le s)
      (hDI s t hst)
    simpa only [Ft, traceFiltration_apply, MeasurableSpace.comap_comp, C, Function.comp_def, ContinuousMap.coe_mk, Pi.sub_apply] using hp
  let Qp : ProbabilityMeasure G := Q.toProbabilityMeasure
  let μ : PathLaw (ComplexMatrix n) := Qp.map Y
  refine ⟨μ, ?_, ?_⟩
  · change ∀ᵐ p ∂Q.map Y, p 0 = A
    rw [ae_map_iff hY.aemeasurable]
    · exact hMP.quasiMeasurePreserving.ae hM0
    · exact measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
  · refine ⟨G, inferInstance, Qp, Ft, Y, C, hY, rfl, hYt,
      isBrownianFamily_of_raw Ft C hC hBind hBt hCt hBinc,
      hMP.quasiMeasurePreserving.ae hMu, ?_⟩
    intro i j T
    have hp := matrix_tendstoInMeasure_pullback _ hMP
      (fun m => rawGLMatrixItoSum M D i j T m) _
      (fun m => (rawGLMatrixItoSum_measurable M D hMm hDm i j T m).aestronglyMeasurable)
      (hMI i j T)
    have hmesh (m : ℕ) (ω : G) : matrixItoSum Y C i j T m ω = rawGLMatrixItoSum M D i j T m ω := by
      rw [← rawGLMatrixItoSum_eq Y C i j T m ω]
      rfl
    change TendstoInMeasure Q (fun m => matrixItoSum Y C i j T m) atTop _
    apply hp.congr
    · intro m
      exact Eventually.of_forall fun ω => (hmesh m ω).symm
    · exact EventuallyEq.rfl

/-- Native matrix construction followed by the exact paper normalization
and the generic full-measure path-law realization. -/
theorem exists_paper_matrix_pathLaw {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ)
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (θ : ℝ) :
    ∃ μ : PathLaw (ComplexMatrix n), startsAt μ 1 ∧ solvesGLMatrix θ μ := by
  obtain ⟨M, hMa, hMc, hM0, hMu, hMI⟩ := exists_paper_matrix_raw n B hB mB hpath θ
  exact paper_matrix_pathLaw_of_raw n θ 1 _ (fun a => matrix_scaled_brownian (hB a))
    (matrixDoubleFiltration (naturalFiltration mB))
    (fun a t => stronglyMeasurable_const.mul (stronglyAdapted_coordinate mB a (2*t)))
    (matrix_scaled_vector_increment_indep B hB mB hpath) (matrix_scaled_independent hpath)
    M hMa hMc hM0 hMu hMI



theorem exists_glMatrix_identity_law (n : ℕ) (θ : ℝ) :
    ∃ μ : PathLaw (ComplexMatrix n), startsAt μ 1 ∧ solvesGLMatrix θ μ := by
  letI := constructedBrownianDriverMeasure_probability (MatrixDriver n)
  exact exists_paper_matrix_pathLaw n (constructedBrownianDriver (MatrixDriver n))
    ((constructedBrownianDrivers_contract (MatrixDriver n)).1)
    (fun a t => (((constructedBrownianDrivers_contract (MatrixDriver n)).2.1 a t).mono
      ((constructedBrownianDriverFiltration (MatrixDriver n)).le t)).measurable)
    (constructedBrownianDrivers_iIndepFun_paths (MatrixDriver n)) θ

end GLNSpde
