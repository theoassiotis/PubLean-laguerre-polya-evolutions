import ISDE.Finite.ParticleLimitPositiveEquation
import ISDE.Finite.ParticlePositivePathLaw
import ISDE.Finite.StrictParticleStrongExistence

/-! Closed-start construction for equation (4), under positive-time
simplicity of the canonical matrix spectral law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def strictApproximationOfClosed (x : WFin N) (n : ℕ) : strictPositiveFiniteChamber N := by
  have hε : 0 < (1:ℝ) / ((n:ℝ)+1) := by positivity
  refine ⟨fun i => x.val i + ((N:ℝ) - (i.val:ℝ)) * (1 / ((n:ℝ)+1)),?_,?_⟩
  · intro i j hij
    have hij' : (i.val:ℝ) < (j.val:ℝ) := by exact_mod_cast (show i.val < j.val from hij)
    exact add_lt_add_of_le_of_lt (x.property.1 hij.le)
      (mul_lt_mul_of_pos_right (sub_lt_sub_left hij' _) hε)
  · intro i
    have hi : (i.val:ℝ) < (N:ℝ) := by exact_mod_cast i.isLt
    exact add_pos_of_nonneg_of_pos (x.property.2 i) (mul_pos (sub_pos.mpr hi) hε)

private theorem tendsto_strictApproximationOfClosed (x : WFin N) :
    Tendsto (fun n => (strictApproximationOfClosed x n).val) atTop (𝓝 x.val) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [strictApproximationOfClosed, mul_zero,add_zero] using
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((N:ℝ)-(i.val:ℝ))).const_add (x.val i)

private theorem isOpen_strictClosedRows (N : ℕ) : IsOpen {y : WFin N | StrictAnti y.val} := by
  unfold StrictAnti
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt ((continuous_apply j).comp continuous_subtype_val) ((continuous_apply i).comp continuous_subtype_val)

/-- The unscaled finite particle equation starting at a closed row. The
displayed stochastic integrals use the supplied Brownian basis and filtration. -/
structure ClosedParticleSolution (D : SourceBrownianBasis N Ω P) (η : ℝ) (x : WFin N) where
  X : Time → Ω → Fin N → ℝ
  adapted : StronglyAdapted D.filtration X
  continuous : ∀ᵐ w ∂P, Continuous (fun t => X t w)
  initial : X 0 =ᵐ[P] fun _ => x.val
  strict : ∀ᵐ w ∂P, ∀ t > 0, X t w ∈ strictPositiveFiniteChamber N
  drift_integrable : AEUnscaledParticleDriftIntegrable (P := P) η X
  equation : AEUnscaledParticleEquation D η X adapted continuous

/-- Closed solutions on the same basis agree on one conull event for
all times, including at starts with simultaneous ties and zero coordinates. -/
theorem ClosedParticleSolution.indistinguishable
    {D : SourceBrownianBasis N Ω P} {η : ℝ} {x : WFin N}
    (X Y : ClosedParticleSolution D η x) : ∀ᵐ w ∂P, ∀ t, X.X t w = Y.X t w := by
  apply particle_pathwise_unique_of_strict_positive_times D X.X Y.X X.adapted Y.adapted
    X.continuous Y.continuous η X.drift_integrable Y.drift_integrable X.equation Y.equation
  · filter_upwards [X.strict,Y.strict] with w hX hY t ht
    exact ⟨(hX t ht).1,(hY t ht).1⟩
  · exact X.initial.trans Y.initial.symm

set_option maxHeartbeats 1500000 in
/-- Positive-time simplicity of the canonical spectral paths suffices
for the strong closed-start construction in the supplied filtration and
for identification of the resulting full continuous particle path law. -/
theorem exists_closedParticleSolution_onBasis_of_canonical_strict
    (D : SourceBrownianBasis N Ω P) (hD : iIndepFun (fun i w t => D.B i t w) P)
    (η : ℝ) (x : WFin N)
    (hSimple : ∀ᵐ w ∂faithfulBrownianMeasure (Fintype.card (MatrixDriver N)),
      ∀ t : Time, 0 < t → StrictAnti (finiteMatrixSpectralPath η x w t).val) :
    ∃ S : ClosedParticleSolution D η x, ∃ V : Ω → Path (WFin N), Measurable V ∧
      (∀ᵐ w ∂P, ∀ t, (V w t).val = S.X t w) ∧ P.map V = finiteMatrixSpectralPathKernel η N x := by
  let xn := strictApproximationOfClosed x
  let X (n : ℕ) := Classical.choice (exists_strictParticleSolution_onBasis D hD η (xn n))
  obtain ⟨σ,hσ,Y,hYa,hY⟩ := exists_subsequence_particleClosedStartLimit x xn
    (tendsto_strictApproximationOfClosed x) X
  have hYc := hY.mono fun _ h => h.1
  have hY0 : Y 0 =ᵐ[P] fun _ => x.val := hY.mono fun _ h => h.2.1
  have hYq := hY.mono fun _ h => h.2.2.1
  have hYcl : ∀ᵐ w ∂P, Continuous (fun t => Y t w) ∧ ∀ t, Antitone (Y t w) ∧ ∀ i, 0 ≤ Y t w i :=
    hY.mono fun _ h => ⟨h.1,h.2.2.1⟩
  have hYp : ∀ᵐ w ∂P, ∀ t i, 0 ≤ Y t w i := hYq.mono fun _ h t i => (h t).2 i
  have hU := hY.mono fun _ h => h.2.2.2
  let z (n : ℕ) := xn (σ n)
  let Z (n : ℕ) := X (σ n)
  obtain ⟨V,hV,hVY,hLaw⟩ := particleClosedStartLimit_pathLaw_eq_finiteMatrixSpectralPathKernel D hD η
    x z ((tendsto_strictApproximationOfClosed x).comp hσ.tendsto_atTop) Z Y hYa hYcl hU
  have hVs : ∀ᵐ w ∂P, ∀ t : Time, 0 < t → StrictAnti (V w t).val :=
    ae_pathStaysIn_of_pathLaw_eq_finiteMatrixSpectralPathKernel η x V hV hLaw
      (isOpen_strictClosedRows N) hSimple
  have hVp := ae_positive_of_pathLaw_eq_finiteMatrixSpectralPathKernel η x V hV hLaw
  have hStrict : ∀ᵐ w ∂P, ∀ t > 0, Y t w ∈ strictPositiveFiniteChamber N := by
    filter_upwards [hVY,hVs,hVp] with w he hs hp t ht
    rw [← he t]
    exact ⟨hs t ht,hp t ht⟩
  have hYs : ∀ᵐ w ∂P, ∀ t > 0, StrictAnti (Y t w) := hStrict.mono fun _ h t ht => (h t ht).1
  obtain ⟨hI,hE⟩ := strictParticleLimit_aeEquation_of_strict_positive_times D η z Z Y hYa hYc hYs hYp hU
  exact ⟨⟨Y,hYa,hYc,hY0,hStrict,hI,hE⟩,V,hV,hVY,hLaw⟩

set_option maxHeartbeats 1400000 in
/-- The same closed-start construction adapted to the natural filtration
of the supplied independent Brownian family, with the equation valid in
the original filtration. -/
theorem exists_closedParticleSolution_naturallyAdapted_of_canonical_strict
    (D : SourceBrownianBasis N Ω P) (hD : iIndepFun (fun i w t => D.B i t w) P)
    (η : ℝ) (x : WFin N)
    (hSimple : ∀ᵐ w ∂faithfulBrownianMeasure (Fintype.card (MatrixDriver N)),
      ∀ t : Time, 0 < t → StrictAnti (finiteMatrixSpectralPath η x w t).val) :
    let mB := fun i t => ((D.adapted i t).mono (D.filtration.le t)).measurable
    ∃ S : ClosedParticleSolution D η x,
      StronglyAdapted (MatrixBougerol.FiniteBrownianFiltration.naturalFiltration mB) S.X ∧
      ∃ V : Ω → Path (WFin N), Measurable V ∧
        (∀ᵐ w ∂P, ∀ t, (V w t).val = S.X t w) ∧ P.map V = finiteMatrixSpectralPathKernel η N x := by
  let mB := fun i t => ((D.adapted i t).mono (D.filtration.le t)).measurable
  let E := naturalFiniteSourceBrownianBasis D.B D.brownian mB hD
  obtain ⟨S,V,hV,hVS,hLaw⟩ := exists_closedParticleSolution_onBasis_of_canonical_strict E hD η x hSimple
  have hSa : StronglyAdapted D.filtration S.X :=
    MatrixBougerol.NaturalFiltrationItoTransfer.stronglyAdapted_transfer mB D.filtration D.adapted S.X S.adapted
  have hIto (i : Fin N) : ∀ᵐ w ∂P, ∀ t,
      unscaledParticleLocalIto E S.X S.adapted S.continuous i t w =
        unscaledParticleLocalIto D S.X hSa S.continuous i t w :=
    MatrixBougerol.ItoFiltrationIndependence.continuousLocalIto_filtration_independent
      (D.brownian i) E.filtration D.filtration
      (E.adapted i) (D.adapted i) (E.independent i) (D.independent i) (fun t w => S.X t w i)
      (fun t => (continuous_apply i).comp_stronglyMeasurable (S.adapted t))
      (fun t => (continuous_apply i).comp_stronglyMeasurable (hSa t))
      (S.continuous.mono fun _ h => (continuous_apply i).comp h)
  have hEq : AEUnscaledParticleEquation D η S.X hSa S.continuous := by
    filter_upwards [S.equation,ae_all_iff.mpr hIto] with w hE hI t i
    exact (hE t i).trans (congrArg (fun r => _ + r) (hI i t))
  exact ⟨⟨S.X,hSa,S.continuous,S.initial,S.strict,S.drift_integrable,hEq⟩,S.adapted,V,hV,hVS,hLaw⟩

end ISDE.Finite
