import ISDE.Finite.HuaPickrellMatrixBarrier
import ISDE.Finite.HuaPickrellMatrixNoncollision
import ISDE.Intertwiners.HuaPickrellSignedRow
import HuaPickrell.SpectralLinkFeller
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Localized matrix Itô formulas glued along noncolliding paths, with the
ascending spectral coordinates used by the finite Hua–Pickrell companion. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff Matrix.Norms.L2Operator NNReal Topology

namespace ISDE.Finite

open Approximation
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousLocalItoLocality
open MatrixBougerol.Equation6CompactDynkin
open MatrixBougerol.HuaPickrellInfinitesimalInvariance
open HuaPickrell.SpectralLink (rowHomeomorph)

variable {N : ℕ}

/-- The increasing eigenvalue row, including multiplicities. -/
noncomputable def huaPickrellMatrixChamber (H : Hermitian N) : HuaPickrell.Chamber N :=
  rowHomeomorph N (huaPickrellMatrixRow H)

theorem continuous_huaPickrellMatrixChamber :
    Continuous (huaPickrellMatrixChamber : Hermitian N → HuaPickrell.Chamber N) :=
  (rowHomeomorph N).continuous.comp (continuous_huaPickrellMatrixRow N)

theorem huaPickrellMatrixChamber_apply (H : Hermitian N) (i : Fin N) :
    (huaPickrellMatrixChamber H).val i = orderedHermitianEigenvalues H i.rev := rfl

theorem huaPickrellMatrixChamber_strict (H : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) : HuaPickrell.Strict (huaPickrellMatrixChamber H) :=
  fun _ _ hij => hH (Fin.rev_strictAnti hij)

private theorem isOpenSet_simpleHermitian (N : ℕ) :
    IsOpen {H : Hermitian N | StrictAnti (orderedHermitianEigenvalues H)} := by
  rw [show {H : Hermitian N | StrictAnti (orderedHermitianEigenvalues H)} =
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : i < j,
        {H | orderedHermitianEigenvalues H j < orderedHermitianEigenvalues H i} by
    ext H
    simp [StrictAnti]]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt
      ((continuous_apply j).comp continuous_orderedHermitianEigenvalues)
      ((continuous_apply i).comp continuous_orderedHermitianEigenvalues)

theorem huaPickrellMatrixGenerator_eigenvalue (s : ℂ) (H : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i : Fin N) :
    noiseGenerator s (fun K => (huaPickrellMatrixChamber K).val i) H =
      HuaPickrell.particleDrift s N i (huaPickrellMatrixChamber H) := by
  let x := orderedHermitianEigenvalues H
  change noiseGenerator s (fun K => orderedHermitianEigenvalues K i.rev) H = _
  rw [huaPickrell_spectralGenerator s H hH i.rev]
  unfold HuaPickrell.particleDrift
  simp only [huaPickrellMatrixChamber_apply]
  congr 1
  let f (j : Fin N) := 2 * HuaPickrell.a (x i.rev) / (x i.rev - x j)
  change (∑ j ∈ univ.erase i.rev, f j) = ∑ j ∈ univ.erase i, f j.rev
  change _ = ∑ j ∈ univ.erase i, f (Fin.revPerm.toEmbedding j)
  rw [← Finset.sum_map, Finset.map_erase, Finset.map_univ_equiv]
  rfl

/-- The original matrix-driver noise of the increasing spectral coordinate. -/
noncomputable def huaPickrellMatrixEigenvalueNoise (i : Fin N) (u : MatrixDriver N) (H : Hermitian N) :
    ℝ :=
  huaPickrellMatrixTestNoise (fun K => (huaPickrellMatrixChamber K).val i) H u

theorem measurable_huaPickrellMatrixEigenvalueNoise (i : Fin N) (u : MatrixDriver N) :
    Measurable (huaPickrellMatrixEigenvalueNoise i u) := by
  change Measurable (fun H => fderiv ℝ (fun K => (huaPickrellMatrixChamber K).val i) H
    (noiseState H u))
  exact ((continuous_fst.clm_apply continuous_snd).measurable).comp
    ((measurable_fderiv ℝ _).prodMk (continuous_noiseState N u).measurable)

theorem continuousAt_huaPickrellMatrixEigenvalueNoise (H : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i : Fin N) (u : MatrixDriver N) :
    ContinuousAt (huaPickrellMatrixEigenvalueNoise i u) H :=
  ((contDiffAt_huaPickrellEigenvalue H hH i.rev).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
    (continuous_noiseState N u).continuousAt

theorem huaPickrellMatrixEigenvalueNoise_covariance (H : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i j : Fin N) :
    (∑ u : MatrixDriver N, huaPickrellMatrixEigenvalueNoise i u H *
      huaPickrellMatrixEigenvalueNoise j u H) =
      if i = j then 2 * HuaPickrell.a ((huaPickrellMatrixChamber H).val i) else 0 := by
  change (∑ u : MatrixDriver N, huaPickrellSpectralNoise H i.rev u *
    huaPickrellSpectralNoise H j.rev u) = _
  simpa only [Fin.rev_inj, HuaPickrell.a, huaPickrellMatrixChamber_apply] using
    huaPickrell_spectralNoise_covariance H hH i.rev j.rev

private theorem huaPickrellMatrixGenerator_congr {s : ℂ} {H : Hermitian N}
    {f g : Hermitian N → ℝ} (h : f =ᶠ[𝓝 H] g) :
    noiseGenerator s f H = noiseGenerator s g H := by
  have hD : fderiv ℝ f =ᶠ[𝓝 H] fderiv ℝ g :=
    h.eventuallyEq_nhds.mono fun _ h' => h'.fderiv_eq
  simp only [noiseGenerator, h.fderiv_eq, hD.fderiv_eq]

private noncomputable def compactSimpleHermitianSet (N k : ℕ) : Set (Hermitian N) :=
  Metric.closedBall 0 k ∩
    {H | 1 / ((k : ℝ) + 1) ≤ descendingVandermonde (orderedHermitianEigenvalues H)}

private theorem isCompact_compactSimpleHermitianSet (N k : ℕ) :
    IsCompact (compactSimpleHermitianSet N k) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
    (contDiff_descendingVandermonde.continuous.comp continuous_orderedHermitianEigenvalues))

private theorem compactSimpleHermitianSet_subset (N k : ℕ) :
    compactSimpleHermitianSet N k ⊆ {H | StrictAnti (orderedHermitianEigenvalues H)} := by
  intro H hH
  have hpos : 0 < descendingVandermonde (orderedHermitianEigenvalues H) :=
    (by positivity : 0 < 1 / ((k : ℝ) + 1)).trans_le hH.2
  exact (antitone_orderedHermitianEigenvalues H).strictAnti_of_injective
    (by by_contra h; exact hpos.ne' (descendingVandermonde_eq_zero_of_not_injective _ h))

private theorem compactSimpleHermitianSet_contains_prefix {Y : ℝ≥0 → Hermitian N}
    (hY : Continuous Y) (hSimple : ∀ t, StrictAnti (orderedHermitianEigenvalues (Y t))) (T : ℝ≥0) :
    ∃ k : ℕ, ∀ t ≤ T, Y t ∈ compactSimpleHermitianSet N k := by
  obtain ⟨R, hR⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hY.continuousOn
  let V (t : ℝ≥0) := descendingVandermonde (orderedHermitianEigenvalues (Y t))
  have hV : Continuous V := (contDiff_descendingVandermonde.continuous.comp
    continuous_orderedHermitianEigenvalues).comp hY
  obtain ⟨t₀, ht₀, hMin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_isMinOn
    ⟨0, le_rfl, bot_le⟩ hV.continuousOn
  have hv₀ : 0 < V t₀ := descendingVandermonde_pos (hSimple t₀)
  let k := ⌈max R (1 / V t₀)⌉₊
  have hkR : R ≤ (k : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hkV : 1 / V t₀ ≤ (k : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  refine ⟨k, fun t ht => ⟨?_, ?_⟩⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR t ⟨bot_le, ht⟩).trans hkR
  · apply le_trans (b := V t₀) _ (hMin ⟨bot_le, ht⟩)
    apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
    have h := (div_le_iff₀ hv₀).mp hkV
    linarith

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : MatrixDriver N → ℝ≥0 → Ω → ℝ} (hB : ∀ u, IsBrownianReal (B u) P)
  (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
  (hBa : ∀ u, StronglyAdapted ℱ (B u))
  (hind : ∀ u p q, p ≤ q → Indep
    (MeasurableSpace.comap (fun w => B u q w - B u p w) inferInstance) (ℱ p) P)
  (U : ℝ≥0 → Ω → Hermitian N)
  (hUa : StronglyAdapted ℱ U) (hUc : ∀ᵐ w ∂P, Continuous (fun t => U t w))
  (hSimple : ∀ᵐ w ∂P, ∀ t, StrictAnti (orderedHermitianEigenvalues (U t w)))

include hUa in
variable {ℱ U} in
theorem huaPickrellEigenvalueNoise_adapted (i : Fin N) (u : MatrixDriver N) :
    StronglyAdapted ℱ (fun t w => huaPickrellMatrixEigenvalueNoise i u (U t w)) :=
  fun t => ((measurable_huaPickrellMatrixEigenvalueNoise i u).comp (hUa t).measurable).stronglyMeasurable

include hUc hSimple in
variable {U} in
theorem huaPickrellEigenvalueNoise_continuous (i : Fin N) (u : MatrixDriver N) :
    ∀ᵐ w ∂P, Continuous (fun t => huaPickrellMatrixEigenvalueNoise i u (U t w)) := by
  filter_upwards [hUc, hSimple] with w hc hs
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ContinuousAt.comp (f := fun q => U q w) (x := t)
    (continuousAt_huaPickrellMatrixEigenvalueNoise _ (hs t) i u) hc.continuousAt

/-- One actual integral for each coordinate of the original matrix Brownian. -/
noncomputable def huaPickrellMatrixSpectralIto (i : Fin N) (u : MatrixDriver N) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (hB u) ℱ (hBa u) (hind u) (fun t w => huaPickrellMatrixEigenvalueNoise i u (U t w))
    (huaPickrellEigenvalueNoise_adapted hUa i u) (huaPickrellEigenvalueNoise_continuous hUc hSimple i u)

/-- The ordered eigenvalue equations on one event for all times and indices,
with the original matrix Brownian drivers. -/
theorem huaPickrellMatrixEigenvalue_original_drivers (s : ℂ)
    (hIto : ∀ (f : Hermitian N → ℝ) (hf : ContDiff ℝ 2 f),
      ∀ᵐ w ∂P, ∀ T : ℝ≥0, f (U T w) - f (U 0 w) =
        (∑ u, huaPickrellMatrixTestIto hB ℱ hBa hind U hUa hUc f hf u T w) +
          ∫ r in Ioc (0 : ℝ) (T : ℝ), noiseGenerator s f (U r.toNNReal w)) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0, ∀ i : Fin N,
      (huaPickrellMatrixChamber (U T w)).val i - (huaPickrellMatrixChamber (U 0 w)).val i =
        (∑ u, huaPickrellMatrixSpectralIto hB ℱ hBa hind U hUa hUc hSimple i u T w) +
          ∫ r in Ioc (0 : ℝ) (T : ℝ),
            HuaPickrell.particleDrift s N i (huaPickrellMatrixChamber (U r.toNNReal w)) := by
  let F (i : Fin N) (H : Hermitian N) := (huaPickrellMatrixChamber H).val i
  have hCut (k : ℕ) (i : Fin N) : ∃ f : Hermitian N → ℝ,
      ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ ∀ H ∈ compactSimpleHermitianSet N k, f =ᶠ[𝓝 H] F i :=
    exists_compactlySupported_contDiff_cutoff (isOpenSet_simpleHermitian N)
      (isCompact_compactSimpleHermitianSet N k) (compactSimpleHermitianSet_subset N k)
      (F i) (fun H hH => contDiffAt_huaPickrellEigenvalue H hH i.rev)
  choose f hf _ hEq using hCut
  have hLocal (k : ℕ) (i : Fin N) (u : MatrixDriver N) :=
    continuousLocalIto_prefix_locality (hB u) ℱ (hBa u) (hind u)
      (fun t w => huaPickrellMatrixTestNoise (f k i) (U t w) u)
      (fun t w => huaPickrellMatrixEigenvalueNoise i u (U t w))
      (fun t => (continuous_huaPickrellMatrixTestNoise _ (hf k i) u).comp_stronglyMeasurable (hUa t))
      (huaPickrellEigenvalueNoise_adapted hUa i u)
      (hUc.mono fun _ hU => (continuous_huaPickrellMatrixTestNoise _ (hf k i) u).comp hU)
      (huaPickrellEigenvalueNoise_continuous hUc hSimple i u)
  filter_upwards [hUc, hSimple, ae_all_iff.mpr (fun k => ae_all_iff.mpr fun i => hIto (f k i) (hf k i)),
    ae_all_iff.mpr (fun k => ae_all_iff.mpr fun i => ae_all_iff.mpr fun u => hLocal k i u)]
    with w hC hs hIto hLoc
  intro T i
  obtain ⟨k, hk⟩ := compactSimpleHermitianSet_contains_prefix hC hs T
  have he (t : ℝ≥0) (ht : t ≤ T) : f k i (U t w) = F i (U t w) :=
    (hEq k i _ (hk _ ht)).eq_of_nhds
  have ht := hIto k i T
  rw [he T le_rfl, he 0 bot_le] at ht
  have hNoise (u : MatrixDriver N) :
      huaPickrellMatrixTestIto hB ℱ hBa hind U hUa hUc (f k i) (hf k i) u T w =
        huaPickrellMatrixSpectralIto hB ℱ hBa hind U hUa hUc hSimple i u T w :=
    hLoc k i u T (fun t hT => by
      change fderiv ℝ (f k i) (U t w) (noiseState (U t w) u) =
        fderiv ℝ (F i) (U t w) (noiseState (U t w) u)
      rw [(hEq k i _ (hk _ hT)).fderiv_eq]) T le_rfl
  simp_rw [hNoise] at ht
  change F i (U T w) - F i (U 0 w) = _
  rw [ht]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  change noiseGenerator s (f k i) (U r.toNNReal w) = _
  rw [huaPickrellMatrixGenerator_congr (hEq k i _ (hk _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)))]
  exact huaPickrellMatrixGenerator_eigenvalue s _ (hs _) i

end Process

end ISDE.Finite
