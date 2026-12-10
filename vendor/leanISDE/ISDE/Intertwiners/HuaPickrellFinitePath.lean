import HuaPickrell.AdditiveEndpoint
import HuaPickrell.SpectralLinkFeller
import ISDE.Finite.ParticlePositivePathLaw
import ISDE.Intertwiners.HuaPickrellFinite
import ISDE.Intertwiners.PhysicalPathLimit
import ISDE.Probability.PolishPath

/-! Canonical continuous paths of the finite Hua–Pickrell diffusion on descending rows. -/

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ProbabilityTheory

namespace ISDE

open HuaPickrell (BrownianBasis IsStrongHPPath)
open HuaPickrell.EndpointSemigroup (BrownianField field fieldLaw referenceBasis referenceMeasure)
open OrbitalBeta.Draft (Row)

private noncomputable def densePathEvaluation {E : Type*} [TopologicalSpace E]
    (p : Path E) (k : ℕ) : E :=
  p (denseSeq Time k)

private theorem measurableEmbedding_densePathEvaluation {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] :
    MeasurableEmbedding (densePathEvaluation (E := E)) := by
  let := polishSpace_path E
  apply Measurable.measurableEmbedding
  · exact Measurable.of_eval fun k => ContinuousMap.measurable_eval (denseSeq Time k)
  · intro p q h
    apply ContinuousMap.coe_injective
    exact (denseRange_denseSeq Time).equalizer p.continuous q.continuous h

local notation "e[" n "]" => HuaPickrell.SpectralLink.rowHomeomorph (n + 1)

/-- Reconstruct the continuous path from the jointly measurable endpoint
evaluations on a countable dense time set. On fields that do not define a
continuous path, take the constant zero row. -/
private noncomputable def huaPickrellFinitePath (s : ℂ) (n : ℕ) :
    Row (n + 1) × BrownianField (n + 1) → Path (Row (n + 1)) :=
  (Function.extend densePathEvaluation id (fun _ =>
      ContinuousMap.const _ (⟨fun _ => 0, antitone_const⟩ : Row (n + 1)))) ∘
    (fun z k => e[n].symm (HuaPickrell.hpEndpoint s (n + 1) (denseSeq Time k) (e[n] z.1, z.2)))

private theorem measurable_huaPickrellFinitePath (s : ℂ) (n : ℕ) :
    Measurable (huaPickrellFinitePath s n) := by
  unfold huaPickrellFinitePath
  apply (measurableEmbedding_densePathEvaluation.measurable_extend measurable_id measurable_const).comp
  exact Measurable.of_eval fun k =>
    e[n].symm.continuous.measurable.comp ((HuaPickrell.measurable_hpEndpoint s (n + 1)
      (denseSeq Time k)).comp ((e[n].continuous.measurable.comp measurable_fst).prodMk measurable_snd))

private theorem ae_huaPickrellFinitePath_eq_solution {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : ℂ} {n : ℕ} (D : BrownianBasis (n + 1) Ω μ)
    (x : Row (n + 1)) {X : Time → Ω → HuaPickrell.Chamber (n + 1)}
    (hX : IsStrongHPPath s D (e[n] x) X) :
    ∀ᵐ ω ∂μ, ∀ t, huaPickrellFinitePath s n (x, field D ω) t = e[n].symm (X t ω) := by
  have hAdd := HuaPickrell.isAdditiveHPSolution_arsinh D hX.1
  have hEntry := hX.2.1.mono fun _ h t ht => Real.arsinh_strictMono.comp (h t ht)
  have hEval := HuaPickrell.AdditiveEndpoint.completeEndpoint_eq_of_path
    (HuaPickrell.AdditiveEndpoint.strictEndpoint_evaluates s (n + 1)) D hAdd hEntry
  filter_upwards [hX.1.1.continuous, hEval] with ω hω hEq
  let p : Path (Row (n + 1)) := ⟨fun t => e[n].symm (X t ω), e[n].symm.continuous.comp hω⟩
  have h : (fun k => e[n].symm
      (HuaPickrell.hpEndpoint s (n + 1) (denseSeq Time k) (e[n] x, field D ω))) =
      densePathEvaluation p := by
    funext k
    change e[n].symm (HuaPickrell.hpEndpoint _ _ _ _) = e[n].symm (X (denseSeq Time k) ω)
    unfold HuaPickrell.hpEndpoint
    rw [hEq (denseSeq Time k), HuaPickrell.sinhChamber_arsinhChamber]
  intro t
  change (huaPickrellFinitePath s n (x, field D ω)) t = p t
  simp only [huaPickrellFinitePath, Function.comp_apply, h,
    measurableEmbedding_densePathEvaluation.injective.extend_apply, id_eq]

/-- The probability kernel of the canonical finite Hua–Pickrell paths. -/
noncomputable def huaPickrellFinitePathKernel (s : ℂ) (n : ℕ) :
    Kernel (Row (n + 1)) (Path (Row (n + 1))) :=
  (Kernel.id ×ₖ Kernel.const (Row (n + 1)) (fieldLaw (n + 1))).map (huaPickrellFinitePath s n)

instance (s : ℂ) (n : ℕ) : IsMarkovKernel (huaPickrellFinitePathKernel s n) :=
  Kernel.IsMarkovKernel.map _ (measurable_huaPickrellFinitePath s n)

private theorem huaPickrellFinitePathKernel_apply_basis {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (s : ℂ) (D : BrownianBasis (n + 1) Ω μ) (x : Row (n + 1)) :
    huaPickrellFinitePathKernel s n x = μ.map (fun ω => huaPickrellFinitePath s n (x, field D ω)) := by
  rw [huaPickrellFinitePathKernel, Kernel.map_apply _ (measurable_huaPickrellFinitePath s n),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_huaPickrellFinitePath s n) measurable_prodMk_left,
    ← HuaPickrell.EndpointSemigroup.map_field_eq_fieldLaw D,
    Measure.map_map ((measurable_huaPickrellFinitePath s n).comp measurable_prodMk_left)
      (HuaPickrell.EndpointSemigroup.measurable_field D)]
  rfl

/-- Every supplied strong solution of the closed-chamber SDE induces the
same canonical path law after reversing the row order. -/
theorem huaPickrellFinitePathKernel_eq_map_solution {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : ℂ} {n : ℕ} (D : BrownianBasis (n + 1) Ω μ)
    (x : Row (n + 1)) {X : Time → Ω → HuaPickrell.Chamber (n + 1)}
    (hX : IsStrongHPPath s D (e[n] x) X)
    {V : Ω → Path (Row (n + 1))} (hV : ∀ᵐ ω ∂μ, ∀ t, V ω t = e[n].symm (X t ω)) :
    huaPickrellFinitePathKernel s n x = μ.map V := by
  rw [huaPickrellFinitePathKernel_apply_basis s D x]
  exact Measure.map_congr ((ae_huaPickrellFinitePath_eq_solution D x hX).and hV |>.mono
    fun _ h => ContinuousMap.ext fun t => (h.1 t).trans (h.2 t).symm)

private theorem huaPickrellFinitePathKernel_starts (s : ℂ) {n : ℕ} (x : Row (n + 1)) :
    (huaPickrellFinitePathKernel s n x).map (fun p => p 0) = Measure.dirac x := by
  let D := referenceBasis (n + 1)
  let μ := referenceMeasure (n + 1)
  obtain ⟨X, hX, _⟩ := HuaPickrell.realizes_hpMarkovSemigroup.{0} s (n + 1) (Nat.succ_pos n) _ μ D (e[n] x)
  let Φ (ω : Fin (n + 1) → Time → ℝ) := huaPickrellFinitePath s n (x, field D ω)
  have hΦ : Measurable Φ := (measurable_huaPickrellFinitePath s n).comp
    (measurable_const.prodMk (HuaPickrell.EndpointSemigroup.measurable_field D))
  rw [huaPickrellFinitePathKernel_apply_basis s D x,
    Measure.map_map (ContinuousMap.measurable_eval 0) hΦ]
  have h₀ : (fun p : Path (Row (n + 1)) => p 0) ∘ Φ =ᵐ[μ] fun _ => x := by
    filter_upwards [ae_huaPickrellFinitePath_eq_solution D x hX, hX.1.1.initial] with ω h h₀
    change Φ ω 0 = x
    rw [show Φ ω 0 = e[n].symm (X 0 ω) from h 0, h₀, e[n].symm_apply_apply]
  rw [Measure.map_congr h₀, Measure.map_const, measure_univ, one_smul]

/-- A past event of the continuous path has a version in the supplied
Brownian filtration. The finite transition identity therefore survives the
passage from the actual solution to its continuous path law. -/
theorem huaPickrellFinitePathKernel_markovOnPathPast (s : ℂ) (n : ℕ) (x : Row (n + 1)) :
    MarkovOnPathPast (huaPickrellFiniteSemigroup s n) (huaPickrellFinitePathKernel s n x) := by
  apply (markovOnPathPast_iff_events _ _).mpr
  intro r t A hA B hB
  let P := huaPickrellFiniteSemigroup s n
  let Ω := Fin (n + 1) → Time → ℝ
  let μ := referenceMeasure (n + 1)
  let D := referenceBasis (n + 1)
  let Φ (ω : Ω) := huaPickrellFinitePath s n (x, field D ω)
  let B' := e[n].symm ⁻¹' B
  obtain ⟨X, hX, hTransition⟩ :=
    HuaPickrell.realizes_hpMarkovSemigroup.{0} s (n + 1) (Nat.succ_pos n) Ω μ D (e[n] x)
  have hΦ : Measurable Φ := (measurable_huaPickrellFinitePath s n).comp
    (measurable_const.prodMk (HuaPickrell.EndpointSemigroup.measurable_field D))
  have hAmeas : MeasurableSet A := pathFiltration.le r A hA
  have hB' : MeasurableSet B' := e[n].symm.continuous.measurable hB
  have hFuture : MeasurableSet {p : Path (Row (n + 1)) | p (r + t) ∈ B} :=
    (ContinuousMap.measurable_eval (r + t)) hB
  have hTest : Measurable (fun p : Path (Row (n + 1)) => P.kernel t (p r) B) :=
    (Kernel.measurable_coe _ hB).comp (ContinuousMap.measurable_eval r)
  have hAdapt (u : Time) : Measurable[D.filtration u] (X u) := (hX.1.1.adapted u).measurable
  have hAgree : ∀ᵐ ω ∂μ, ∀ u, Φ ω u = e[n].symm (X u ω) :=
    ae_huaPickrellFinitePath_eq_solution D x hX
  change MeasurableSet[Filtration.natural (fun u (p : Path (Row (n + 1))) => p u) _ r] A at hA
  rw [Filtration.natural_eq_comap] at hA
  obtain ⟨C, hC, hAC⟩ := hA
  let A' := (fun ω : Ω => fun j : Iic r => e[n].symm (X j ω)) ⁻¹' C
  have hA' : MeasurableSet[D.filtration r] A' := by
    have hm (j : Iic r) : Measurable[D.filtration r, inferInstance]
        (fun ω : Ω => e[n].symm (X j ω)) :=
      e[n].symm.continuous.measurable.comp ((hAdapt j).mono (D.filtration.mono j.property) le_rfl)
    let F (ω : Ω) (j : Iic r) := e[n].symm (X j ω)
    exact (@Measurable.of_eval _ _ _ (D.filtration r) _ F hm) hC
  have hPast : Φ ⁻¹' A =ᵐ[μ] A' := by
    filter_upwards [hAgree] with ω hω
    have he : (fun j : Iic r => Φ ω j) = (fun j : Iic r => e[n].symm (X j ω)) :=
      funext fun j => hω j
    simp only [← hAC, A', Set.mem_preimage, he]
  have hEvents : Φ ⁻¹' (A ∩ {p | p (r + t) ∈ B}) =ᵐ[μ] (X (r + t) ⁻¹' B') ∩ A' := by
    filter_upwards [hAgree, hPast] with ω hω hEq
    change (Φ ω ∈ A ∧ Φ ω (r + t) ∈ B) = (e[n].symm (X (r + t) ω) ∈ B ∧ ω ∈ A')
    change (Φ ω ∈ A) = (ω ∈ A') at hEq
    rw [hEq, hω (r + t), and_comm]
  have hLeft : μ.map Φ (A ∩ {p | p (r + t) ∈ B}) =
      ((μ.restrict A').map (X (r + t))) B' := by
    have hXm := (hAdapt (r + t)).mono (D.filtration.le (r + t)) le_rfl
    rw [Measure.map_apply hΦ (hAmeas.inter hFuture), Measure.map_apply hXm hB',
      Measure.restrict_apply (hXm hB'), measure_congr hEvents]
  have hCovariance (a : HuaPickrell.Chamber (n + 1)) :
      (HuaPickrell.hpMarkovSemigroup s (n + 1) (Nat.succ_pos n)).kernel t a B' =
        P.kernel t (e[n].symm a) B := by
    change _ = (huaPickrellFiniteSemigroup s n).kernel t (e[n].symm a) B
    rw [huaPickrellFiniteKernel_apply, e[n].apply_symm_apply,
      Measure.map_apply e[n].symm.continuous.measurable hB]
  rw [huaPickrellFinitePathKernel_apply_basis s D x, hLeft, hTransition r t A' hA' B' hB',
    Measure.restrict_map hΦ hAmeas, lintegral_map hTest hΦ, Measure.restrict_congr_set hPast]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (μ := μ) hAgree] with ω hω
  rw [hω r, hCovariance]

/-- Continuous strong Markov path laws on descending rows, for all closed
starts of the finite equation (140) and arbitrary initial mixtures. -/
noncomputable def huaPickrellFinitePathFamily (s : ℂ) (n : ℕ) :
    PathFamily (huaPickrellFiniteSemigroup s n) where
  kernel := huaPickrellFinitePathKernel s n
  markov := inferInstance
  starts := huaPickrellFinitePathKernel_starts s
  strongMarkov ν := by
    let : LocallyCompactSpace (Row (n + 1)) :=
      (OrbitalBeta.Foundations.isClosed_row (n + 1)).locallyCompactSpace
    exact (MarkovOnPathPast.mix _ (ν : Measure (Row (n + 1)))
      (huaPickrellFinitePathKernel_markovOnPathPast s n)).strongMarkov
        (IsFeller.continuous_integral_bounded_continuous (E := Row (n + 1))
          (huaPickrellFinite_isFeller s n))

/-- The canonical path evaluation has the actual finite semigroup law at
every physical time, including time zero. -/
theorem huaPickrellFinitePathKernel_time (s : ℂ) {n : ℕ} (x : Row (n + 1)) (t : Time) :
    (huaPickrellFinitePathKernel s n x).map (fun p => p t) =
      (huaPickrellFiniteSemigroup s n).kernel t x := by
  have h := huaPickrellFinitePathKernel_markovOnPathPast s n x 0 t univ MeasurableSet.univ
  rw [zero_add, Measure.restrict_univ, huaPickrellFinitePathKernel_starts] at h
  exact h.trans (Measure.dirac_bind (huaPickrellFiniteSemigroup s n |>.kernel t).measurable x)

/-- The path law enters the strict chamber at all positive times on one
event of full measure, even when the initial row has ties. -/
theorem ae_strictAnti_huaPickrellFinitePathKernel (s : ℂ) {n : ℕ} (x : Row (n + 1)) :
    ∀ᵐ p ∂huaPickrellFinitePathKernel s n x, ∀ t > 0, StrictAnti (p t).val := by
  let D := referenceBasis (n + 1)
  let μ := referenceMeasure (n + 1)
  obtain ⟨X, hX, _⟩ := HuaPickrell.realizes_hpMarkovSemigroup.{0} s (n + 1) (Nat.succ_pos n) _ μ D (e[n] x)
  let Φ (ω : Fin (n + 1) → Time → ℝ) := huaPickrellFinitePath s n (x, field D ω)
  have hΦ : Measurable Φ := (measurable_huaPickrellFinitePath s n).comp
    (measurable_const.prodMk (HuaPickrell.EndpointSemigroup.measurable_field D))
  have hOpen : IsOpen {y : Row (n + 1) | StrictAnti y.val} := by
    convert (HuaPickrell.isOpen_setOf_strict (n + 1)).preimage e[n].continuous using 1
    ext y
    change StrictAnti y.val ↔ StrictMono (fun i : Fin (n + 1) => y.val i.rev)
    constructor
    · exact fun hy i j hij => hy (Fin.rev_strictAnti hij)
    · intro hy i j hij
      simpa only [Fin.rev_rev] using hy (Fin.rev_strictAnti hij)
  rw [huaPickrellFinitePathKernel_apply_basis s D x]
  apply (ae_map_iff hΦ.aemeasurable (Finite.measurableSet_pathStaysIn_open_positive_times hOpen)).mpr
  filter_upwards [ae_huaPickrellFinitePath_eq_solution D x hX, hX.2.1] with ω hω hStrict
  intro t ht i j hij
  rw [hω t]
  exact hStrict t ht (Fin.rev_strictAnti hij)

end ISDE
