import ISDE.Finite.MatrixFinitePaths
import ISDE.Finite.ParticleClosedStartLimit
import ISDE.Finite.FiniteParticleLawUniqueness

/-! The common-noise simple approximants and the affine matrix paths
converge on their own probability spaces. Strict-start path-law uniqueness
identifies their laws, including at the closed start. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def strictStartAsClosed (x : strictPositiveFiniteChamber N) : WFin N :=
  ⟨x.val,x.property.1.antitone,fun i => (x.property.2 i).le⟩

/-- A continuously modified closed-chamber path, agreeing at all times
on one conull event. -/
theorem exists_closedParticlePath_version (X : Time → Ω → Fin N → ℝ)
    (hXm : ∀ t, Measurable (X t))
    (hX : ∀ᵐ w ∂P, Continuous (fun t => X t w) ∧ ∀ t, Antitone (X t w) ∧ ∀ i, 0 ≤ X t w i) :
    ∃ V : Ω → Path (WFin N), Measurable V ∧ ∀ᵐ w ∂P, ∀ t, (V w t).val = X t w := by
  classical
  let C : Set Ω := {w | Continuous (fun t => X t w) ∧ ∀ t, Antitone (X t w) ∧ ∀ i, 0 ≤ X t w i}
  obtain ⟨B,hCB,hBm,hB₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hX : P Cᶜ = 0)
  let A := Bᶜ
  have hA : MeasurableSet A := hBm.compl
  have hGood (w : Ω) (hw : w ∈ A) : w ∈ C := by
    by_contra hn
    exact hw (hCB hn)
  let z : WFin N := ⟨0,by simp [Antitone],fun _ => le_rfl⟩
  let V (w : Ω) : Path (WFin N) := if hw : w ∉ B then
    ⟨fun t => ⟨X t w,(hGood w hw).2 t⟩, (hGood w hw).1.subtype_mk _⟩
    else ContinuousMap.const _ z
  have hV (w : Ω) (t : Time) : (V w t).val = if w ∉ B then X t w else z.val := by
    by_cases hw : w ∈ B <;> simp [V,hw]
  refine ⟨V,ContinuousMap.measurable_iff_eval.mpr (fun t => ?_),?_⟩
  · have h : Measurable (fun w => (V w t).val) := by
      simpa only [hV] using (hXm t).ite hA measurable_const
    exact h.subtype_mk
  · have hAe : ∀ᵐ w ∂P, w ∉ B := by
      have hB' : {w | ¬w ∉ B} = B := by ext w; simp
      rw [ae_iff,hB']
      exact hB₀
    exact hAe.mono fun w hw t => by simp only [hV, ite_eq_left hw]

/-- The canonical matrix spectral path depends continuously on its
closed initial row in the compact-open path topology. -/
theorem continuous_finiteMatrixSpectralPath_start (η : ℝ)
    (w : FaithfulBrownianSpace (Fintype.card (MatrixDriver N))) :
    Continuous (fun x : WFin N => finiteMatrixSpectralPath η x w) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_positiveHermitianEigenvalues.comp (continuous_matrixAffineEvaluate.comp
    ((continuous_positiveHermitianDiagonal.comp continuous_fst).prodMk
      ((matrixContinuousAffineParameters η w).continuous.comp continuous_snd)))

private theorem measure_map_closedParticlePath_eq_of_observations
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    (V : Ω → Path (WFin N)) (W : Ω' → Path (WFin N)) (hV : Measurable V) (hW : Measurable W)
    (h : IdentDistrib (fun w t => (V w t).val) (fun w t => (W w t).val) P Q) :
    P.map V = Q.map W := by
  let e (p : Path (WFin N)) (t : Time) := (p t).val
  have he : Measurable e := Measurable.of_eval fun t => measurable_subtype_coe.comp (ContinuousMap.measurable_eval t)
  have hc : (inferInstance : MeasurableSpace (Path (WFin N))) = MeasurableSpace.comap e inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_process_pi]
    apply iSup_congr
    intro t
    exact MeasurableSpace.comap_comp
  apply Measure.ext
  intro A hA
  have hAe : MeasurableSet[MeasurableSpace.comap e inferInstance] A := hc ▸ hA
  obtain ⟨S,hS,rfl⟩ := hAe
  rw [← Measure.map_apply he hS, ← Measure.map_apply he hS, Measure.map_map he hV, Measure.map_map he hW]
  exact congrArg (fun Q : Measure (Time → Fin N → ℝ) => Q S) h.map_eq

variable [IsProbabilityMeasure P]

set_option maxHeartbeats 1300000 in
private theorem StrictParticleSolution.pathLaw_eq_finiteMatrixSpectralPathKernel
    {D : SourceBrownianBasis N Ω P} {η : ℝ} {x : strictPositiveFiniteChamber N}
    (X : StrictParticleSolution D η x) (hD : iIndepFun (fun i w t => D.B i t w) P)
    (V : Ω → Path (WFin N)) (hV : Measurable V) (hVX : ∀ᵐ w ∂P, ∀ t, (V w t).val = X.X t w) :
    P.map V = finiteMatrixSpectralPathKernel η N (strictStartAsClosed x) := by
  let y := strictStartAsClosed x
  let H := positiveHermitianDiagonal y
  obtain ⟨M⟩ := exists_matrixSDESolution (matrixNaturalBrownianBasis N) η H.val
  have h₀ : orderedHermitianEigenvalues H.val = x.val :=
    orderedHermitianEigenvalues_diagonal x.val x.property.1.antitone
  have hPD : (H.val : ComplexMatrix N).PosDef :=
    (posDef_iff_orderedHermitianEigenvalues_pos H.val).mpr (h₀.symm ▸ x.property.2)
  have hSimple : StrictAnti (orderedHermitianEigenvalues H.val) := h₀.symm ▸ x.property.1
  let E := M.spectralBrownianBasis hPD hSimple
  let S₀ := M.asStrictParticleSolution hPD hSimple
  let S : StrictParticleSolution E η x :=
    { X := S₀.X
      adapted := S₀.adapted
      continuous := S₀.continuous
      strict := S₀.strict
      initial := S₀.initial.mono fun _ h => h.trans h₀
      equation := S₀.equation.mono fun _ h t i => by
        rw [← h₀]
        exact h t i }
  have hE : iIndepFun (fun i w t => E.B i t w) (faithfulBrownianMeasure _) :=
    (M.spectralBrownian_family hPD hSimple).2.2
  let W := finiteMatrixSpectralPath η y
  have hW := measurable_finiteMatrixSpectralPath_apply η y
  have hVS := (X.joint_identDistrib S hD hE).comp measurable_fst
  have hVeq : (fun w t => (V w t).val) =ᵐ[P] (fun w t => X.X t w) := hVX.mono fun _ h => funext h
  have hSeq : (fun w t => S.X t w) =ᵐ[faithfulBrownianMeasure _] (fun w t => (W w t).val) :=
    (ae_finiteMatrixSpectralPath_eq_solution η y M).mono fun _ h => funext fun t => (h t).symm
  have hObs := ((IdentDistrib.of_ae_eq hVS.aemeasurable_fst hVeq.symm).symm.trans hVS).trans
    (IdentDistrib.of_ae_eq hVS.aemeasurable_snd hSeq)
  rw [finiteMatrixSpectralPathKernel_apply]
  exact measure_map_closedParticlePath_eq_of_observations V W hV hW hObs

private theorem tendsto_probabilityMap_of_ae_path_tendsto {Ω' E : Type*}
    [MeasurableSpace Ω'] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {Q : Measure Ω'} [IsProbabilityMeasure Q] (Vn : ℕ → Ω' → E) (V : Ω' → E)
    (hVn : ∀ n, Measurable (Vn n)) (hV : Measurable V)
    (h : ∀ᵐ w ∂Q, Tendsto (fun n => Vn n w) atTop (𝓝 (V w))) :
    Tendsto (fun n => ProbabilityMeasure.map (⟨Q,inferInstance⟩ : ProbabilityMeasure Ω') (Vn n))
      atTop (𝓝 (ProbabilityMeasure.map (⟨Q,inferInstance⟩ : ProbabilityMeasure Ω') V)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  change Tendsto (fun n => ∫ e, g e ∂(Q.map (Vn n))) atTop (𝓝 (∫ e, g e ∂(Q.map V)))
  simp_rw [integral_map (hVn _).aemeasurable g.continuous.measurable.aestronglyMeasurable,
    integral_map hV.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    (fun n => (g.continuous.measurable.comp (hVn n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun w => g.norm_coe_le_norm _) ?_
  exact h.mono fun _ hc => (g.continuous.tendsto _).comp hc

set_option maxHeartbeats 1700000 in
/-- The almost-sure locally uniform common-driver limit has a continuous
closed-chamber version whose complete path law is the physical spectral
kernel at the limiting row. -/
theorem particleClosedStartLimit_pathLaw_eq_finiteMatrixSpectralPathKernel
    (D : SourceBrownianBasis N Ω P) (hD : iIndepFun (fun i w t => D.B i t w) P) (η : ℝ)
    (x : WFin N) (xn : ℕ → strictPositiveFiniteChamber N)
    (hxn : Tendsto (fun n => (xn n).val) atTop (𝓝 x.val))
    (X : ∀ n, StrictParticleSolution D η (xn n)) (Y : Time → Ω → Fin N → ℝ)
    (hYa : StronglyAdapted D.filtration Y)
    (hY : ∀ᵐ w ∂P, Continuous (fun t => Y t w) ∧ ∀ t, Antitone (Y t w) ∧ ∀ i, 0 ≤ Y t w i)
    (hU : ∀ᵐ w ∂P, ∀ T, TendstoUniformlyOn (fun n t => (X n).X t w) (fun t => Y t w) atTop (Icc 0 T)) :
    ∃ V : Ω → Path (WFin N), Measurable V ∧ (∀ᵐ w ∂P, ∀ t, (V w t).val = Y t w) ∧
      P.map V = finiteMatrixSpectralPathKernel η N x := by
  obtain ⟨V,hV,hVY⟩ := exists_closedParticlePath_version Y
    (fun t => ((hYa t).mono (D.filtration.le t)).measurable) hY
  have hX (n : ℕ) : ∃ Vn : Ω → Path (WFin N), Measurable Vn ∧ ∀ᵐ w ∂P, ∀ t, (Vn w t).val = (X n).X t w :=
    exists_closedParticlePath_version (X n).X (fun t => (((X n).adapted t).mono (D.filtration.le t)).measurable)
      (((X n).continuous.and (X n).strict).mono fun _ h =>
        ⟨h.1,fun t => ⟨(h.2 t).1.antitone,fun i => ((h.2 t).2 i).le⟩⟩)
  choose Vn hVn hVX using hX
  have hVconv : ∀ᵐ w ∂P, Tendsto (fun n => Vn n w) atTop (𝓝 (V w)) := by
    filter_upwards [hVY, ae_all_iff.mpr hVX,hU] with w hVYw hVXw hUw
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro K hK
    obtain ⟨T,hT⟩ := hK.bddAbove
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hUw T) ε hε] with n hn t ht
    change dist (V w t).val (Vn n w t).val < ε
    rw [hVYw t,hVXw n t]
    exact hn t ⟨zero_le,hT ht⟩
  let y (n : ℕ) := strictStartAsClosed (xn n)
  have hy : Tendsto y atTop (𝓝 x) := tendsto_subtype_rng.mpr hxn
  let Q := faithfulBrownianMeasure (Fintype.card (MatrixDriver N))
  let W := finiteMatrixSpectralPath η x
  let Wn (n : ℕ) := finiteMatrixSpectralPath η (y n)
  have hW := measurable_finiteMatrixSpectralPath_apply η x
  have hWn (n : ℕ) := measurable_finiteMatrixSpectralPath_apply η (y n)
  have hWconv : ∀ᵐ w ∂Q, Tendsto (fun n => Wn n w) atTop (𝓝 (W w)) :=
    Eventually.of_forall fun w => ((continuous_finiteMatrixSpectralPath_start η w).tendsto x).comp hy
  have hL (n : ℕ) : P.map (Vn n) = Q.map (Wn n) := by
    rw [← finiteMatrixSpectralPathKernel_apply]
    exact (X n).pathLaw_eq_finiteMatrixSpectralPathKernel hD _ (hVn n) (hVX n)
  have h₁ := tendsto_probabilityMap_of_ae_path_tendsto Vn V hVn hV hVconv
  have h₂ := tendsto_probabilityMap_of_ae_path_tendsto Wn W hWn hW hWconv
  have hL' (n : ℕ) : ProbabilityMeasure.map (⟨Q,inferInstance⟩ : ProbabilityMeasure _) (Wn n) =
      ProbabilityMeasure.map (⟨P,inferInstance⟩ : ProbabilityMeasure Ω) (Vn n) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact (hL n).symm
  have hEq := tendsto_nhds_unique h₁ (h₂.congr hL')
  refine ⟨V,hV,hVY,?_⟩
  rw [finiteMatrixSpectralPathKernel_apply]
  exact congrArg ProbabilityMeasure.toMeasure hEq

end ISDE.Finite
