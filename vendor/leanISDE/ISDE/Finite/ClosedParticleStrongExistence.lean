import ISDE.Finite.MatrixCanonicalSpectralPersistence
import ISDE.Finite.MatrixPolynomialZeroSet
import ISDE.Finite.ParticleClosedStartConstruction

/-! Finite strong well-posedness from the closed chamber in Lemma 3.1
of arXiv:2408.00717v2. The construction uses same-noise simple starts,
identified with the canonical finite spectral law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- From every closed deterministic row, the canonical spectral path is
simple simultaneously at all positive times. Positive-time polynomial
occupation supplies a sequence of good times for the affine restart. -/
theorem ae_finiteMatrixSpectralPath_strict_positive_times (η : ℝ) (x : WFin N) :
    ∀ᵐ w ∂faithfulBrownianMeasure (Fintype.card (MatrixDriver N)),
      ∀ t : Time, 0 < t → StrictAnti (finiteMatrixSpectralPath η x w t).val := by
  let H := positiveHermitianDiagonal x
  obtain ⟨M⟩ := exists_matrixSDESolution (matrixNaturalBrownianBasis N) η H.val
  obtain ⟨s,_,h₀,hs⟩ := M.exists_strict_orderedHermitianEigenvalues_times_tendsto_zero H.property
  apply ae_finiteMatrixSpectralPath_strict_positive_of_simple_times η x s h₀
  intro k
  filter_upwards [ae_finiteMatrixSpectralPath_eq_solution η x M,hs k] with w he hw
  rw [he (s k)]
  exact hw

/-- Lemma 3.1 on a supplied independent Brownian basis, from any
nonnegative descending start. This includes ties and zero coordinates. -/
theorem exists_closedParticleSolution_onBasis
    (D : SourceBrownianBasis N Ω P) (hD : iIndepFun (fun i w t => D.B i t w) P)
    (η : ℝ) (x : WFin N) :
    ∃ S : ClosedParticleSolution D η x, ∃ V : Ω → Path (WFin N), Measurable V ∧
      (∀ᵐ w ∂P, ∀ t, (V w t).val = S.X t w) ∧ P.map V = finiteMatrixSpectralPathKernel η N x :=
  exists_closedParticleSolution_onBasis_of_canonical_strict D hD η x
    (ae_finiteMatrixSpectralPath_strict_positive_times η x)

/-- The finite solution from each closed row is adapted to the natural
filtration of the supplied independent Brownian family. The stochastic
equation also holds in the ambient Brownian filtration. -/
theorem exists_closedParticleSolution_naturallyAdapted
    (D : SourceBrownianBasis N Ω P) (hD : iIndepFun (fun i w t => D.B i t w) P)
    (η : ℝ) (x : WFin N) :
    let mB := fun i t => ((D.adapted i t).mono (D.filtration.le t)).measurable
    ∃ S : ClosedParticleSolution D η x,
      StronglyAdapted (MatrixBougerol.FiniteBrownianFiltration.naturalFiltration mB) S.X ∧
      ∃ V : Ω → Path (WFin N), Measurable V ∧
        (∀ᵐ w ∂P, ∀ t, (V w t).val = S.X t w) ∧ P.map V = finiteMatrixSpectralPathKernel η N x :=
  exists_closedParticleSolution_naturallyAdapted_of_canonical_strict D hD η x
    (ae_finiteMatrixSpectralPath_strict_positive_times η x)

/-- Equation (4) with its prescribed deterministic initial row. -/
theorem ClosedParticleSolution.ae_equation_from_closedStart
    {D : SourceBrownianBasis N Ω P} {η : ℝ} {x : WFin N}
    (S : ClosedParticleSolution D η x) :
    ∀ᵐ w ∂P, ∀ (t : Time) (i : Fin N), S.X t w i = x.val i +
      (∫ r in Ioc (0:ℝ) (t:ℝ), unscaledInteractingDrift η (S.X r.toNNReal w) i) +
      unscaledParticleLocalIto D S.X S.adapted S.continuous i t w := by
  filter_upwards [S.initial,S.equation] with w h₀ hE t i
  simpa only [h₀] using hE t i

/-- Every solution on an independent Brownian basis has the canonical
closed-chamber continuous path law. -/
theorem ClosedParticleSolution.pathLaw_eq_finiteMatrixSpectralPathKernel
    {D : SourceBrownianBasis N Ω P} {η : ℝ} {x : WFin N}
    (S : ClosedParticleSolution D η x) (hD : iIndepFun (fun i w t => D.B i t w) P) :
    ∃ V : Ω → Path (WFin N), Measurable V ∧ (∀ᵐ w ∂P, ∀ t, (V w t).val = S.X t w) ∧
      P.map V = finiteMatrixSpectralPathKernel η N x := by
  obtain ⟨T,V,hV,hVT,hLaw⟩ := exists_closedParticleSolution_onBasis D hD η x
  refine ⟨V,hV,?_,hLaw⟩
  filter_upwards [hVT,T.indistinguishable S] with w hV hTS t
  exact (hV t).trans (hTS t)

end ISDE.Finite
