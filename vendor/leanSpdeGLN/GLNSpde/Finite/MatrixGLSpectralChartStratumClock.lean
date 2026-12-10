module

public import GLNSpde.Finite.MatrixGLSpectralChartStratumOrder

/-! Literal bounded first exits for the increasing compact positive simple
spectral strata. Their confinement and compact-path cofinality are proved
from the actual continuous sensor and checked closed-exit infrastructure. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

noncomputable def spectralChartStratumExit {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time) : Ω → Time :=
  boundedClosedExitTime (fun t ω => spectralChartStratumSensor n m (glGramCoordinates M t ω)) T

theorem spectralChartStratumExit_isStoppingTime {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ ω, Continuous (fun t => M t ω)) (m : ℕ) (T : Time) :
    IsStoppingTime F (fun ω => (spectralChartStratumExit M m T ω : WithTop Time)) :=
  InterlacingDiffusions.Stochastic.boundedClosedExitTime_isStoppingTime_of_continuous F _
    (fun t => (continuous_spectralChartStratumSensor n m).comp_stronglyMeasurable
      (glGramCoordinates_adapted F M hMa t))
    (fun ω => (continuous_spectralChartStratumSensor n m).comp
      (spectralChart_continuous_gramCoordinates.comp (hMc ω))) T

theorem spectralChartStratumExit_prefix {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time) (ω : Ω)
    (hM : Continuous (fun t => M t ω))
    (hzero : glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)
    (t : Time) (ht : t ≤ spectralChartStratumExit M m T ω) :
    glGramCoordinates M t ω ∈ spectralChartCompactStratum n m :=
  boundedClosedExitTime_nonneg_through _ T ω
    ((continuous_spectralChartStratumSensor n m).comp (spectralChart_continuous_gramCoordinates.comp hM))
    hzero t ht

/-- All floors and pairwise gaps, including the exit endpoint, remain
strictly positive throughout this actual stopped compact prefix. -/
theorem spectralChartStratumExit_prefix_simple_positive {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time) (ω : Ω)
    (hM : Continuous (fun t => M t ω))
    (hzero : glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)
    (t : Time) (ht : t ≤ spectralChartStratumExit M m T ω) :
    Function.Injective (glMatrix_sortedGram (M t ω)).1 ∧
      ∀ i, 0 < (glMatrix_sortedGram (M t ω)).1 i := by
  have hh := spectralChartCompactStratum_simple_positive _
    (spectralChartStratumExit_prefix M m T ω hM hzero t ht)
  simpa only [glGramCoordinates, spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian _),
    glMatrix_sortedGram,glMatrix_hermitianGram] using hh

/-- A chart clock is nontrivial whenever its initial state is strictly
inside the compact sensor domain and its deterministic cap is positive. -/
theorem spectralChartStratumExit_pos {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time) (ω : Ω)
    (hM : Continuous (fun t => M t ω))
    (hzero : 0 < spectralChartStratumSensor n m (glGramCoordinates M 0 ω)) (hT : 0 < T) :
    0 < spectralChartStratumExit M m T ω :=
  InterlacingDiffusions.Stochastic.boundedClosedExitTime_pos_of_positive_initial _ T ω
    ((continuous_spectralChartStratumSensor n m).comp (spectralChart_continuous_gramCoordinates.comp hM)) hzero hT

/-- For fixed finite horizon, the actual compact-stratum clocks increase
with the stratum, pathwise on continuous matrix paths. -/
theorem spectralChartStratumExit_mono {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (T : Time) (ω : Ω)
    (hM : Continuous (fun t => M t ω)) : Monotone (fun m => spectralChartStratumExit M m T ω) := by
  intro m k hmk
  change spectralChartStratumExit M m T ω ≤ spectralChartStratumExit M k T ω
  by_cases hk : spectralChartStratumExit M k T ω < T
  · have ht := boundedClosedExitTime_touch
      (fun t ω => spectralChartStratumSensor n k (glGramCoordinates M t ω)) T ω
      ((continuous_spectralChartStratumSensor n k).comp (spectralChart_continuous_gramCoordinates.comp hM)) hk
    have hs := (spectralChartStratumSensor_mono n (glGramCoordinates M (spectralChartStratumExit M k T ω) ω) hmk).trans ht
    exact csInf_le ⟨0,fun _ _ => bot_le⟩ (Or.inl ⟨boundedClosedExitTime_le _ T ω,hs⟩)
  · have he : spectralChartStratumExit M k T ω = T :=
      le_antisymm (boundedClosedExitTime_le _ T ω) (le_of_not_gt hk)
    rw [he]
    exact boundedClosedExitTime_le _ T ω

/-- Any continuous matrix path whose actual Gram spectrum stays positive
and simple up to a finite horizon is exhausted by one compact stratum
strictly before its boundary. Consequently that stratum's capped clock is
the full horizon. This is a deterministic compact-path theorem, not a
noncollision assumption about the matrix law. -/
theorem spectralChartStratumExit_eq_horizon_of_simple_positive_path {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (T : Time) (ω : Ω)
    (hM : Continuous (fun t => M t ω))
    (hs : ∀ t ≤ T, Function.Injective (glMatrix_sortedGram (M t ω)).1)
    (hp : ∀ t ≤ T, ∀ i, 0 < (glMatrix_sortedGram (M t ω)).1 i) :
    ∃ m, spectralChartStratumExit M m T ω = T := by
  let X := fun t => glGramCoordinates M t ω
  have hc : Continuous X := spectralChart_continuous_gramCoordinates.comp hM
  let K := X '' Icc 0 T
  have hK : IsCompact K := isCompact_Icc.image hc
  have hsimple : ∀ z ∈ K, Function.Injective (fun i => spectralChartEigenvalue i z) := by
    rintro z ⟨t,ht,rfl⟩
    simpa only [X,glGramCoordinates,spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian _),
      glMatrix_sortedGram,glMatrix_hermitianGram] using hs t ht.2
  have hpositive : ∀ z ∈ K, ∀ i, 0 < spectralChartEigenvalue i z := by
    rintro z ⟨t,ht,rfl⟩
    simpa only [X,glGramCoordinates,spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian _),
      glMatrix_sortedGram,glMatrix_hermitianGram] using hp t ht.2
  obtain ⟨m,hm⟩ := spectralChartCompactStratum_cofinal_on_compacts K hK hsimple hpositive
  refine ⟨m,le_antisymm (boundedClosedExitTime_le _ T ω) ?_⟩
  by_contra hnot
  have hlt : spectralChartStratumExit M m T ω < T := lt_of_not_ge hnot
  have htouch := boundedClosedExitTime_touch
    (fun t ω => spectralChartStratumSensor n m (glGramCoordinates M t ω)) T ω
    ((continuous_spectralChartStratumSensor n m).comp hc) hlt
  have hinside := hm (X (spectralChartStratumExit M m T ω))
    ⟨_,⟨bot_le,boundedClosedExitTime_le _ T ω⟩,rfl⟩
  exact (not_le_of_gt hinside) htouch

end GLNSpde
