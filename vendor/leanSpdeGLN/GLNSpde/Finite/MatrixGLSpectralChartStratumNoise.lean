module

public import GLNSpde.Finite.MatrixGLSpectralChartStratumIto

/-! Actual globally continuous adapted orthonormal spectral-noise rows,
obtained by freezing the matrix at its concrete finite stratum exit. On the
whole live prefix they equal the literal normalized spectral gradients. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The literal stopped matrix at the concrete finite stratum exit. -/
noncomputable def spectralChartStratumStoppedMatrix {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time) :
    Process Ω (ComplexMatrix n) :=
  fun t ω => M (min t (spectralChartStratumExit M m T ω)) ω

theorem spectralChartStratumStoppedMatrix_adapted {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ ω, Continuous (fun t => M t ω)) (m : ℕ) (T : Time) :
    StronglyAdapted F (spectralChartStratumStoppedMatrix M m T) := by
  have hh := hMa.stoppedProcess hMc (spectralChartStratumExit_isStoppingTime F M hMa hMc m T)
  convert hh using 1
  funext t ω
  change M (min t _) ω = M (min (t : WithTop Time) _).untopA ω
  by_cases ht : t ≤ spectralChartStratumExit M m T ω
  · rw [min_eq_left ht, min_eq_left (WithTop.coe_le_coe.mpr ht)]
    rfl
  · rw [min_eq_right (le_of_not_ge ht), min_eq_right (WithTop.coe_le_coe.mpr (le_of_not_ge ht))]
    rfl

theorem spectralChartStratumStoppedMatrix_continuous {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time) (ω : Ω)
    (hM : Continuous (fun t => M t ω)) :
    Continuous (fun t => spectralChartStratumStoppedMatrix M m T t ω) :=
  hM.comp (continuous_id.min continuous_const)

/-- Freeze the globally continuous cutoff rows at the actual chart exit.
This retains continuity there and supplies globally defined rotation rows. -/
noncomputable def spectralChartStratumStoppedNoise {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time)
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (ε : Fin n → ℝ) (i : Fin n) (a : MatrixDriver n) :
    Process Ω ℝ :=
  fun t ω => spectralChartCutoffNoiseCoefficient g ε (spectralChartStratumStoppedMatrix M m T t ω) i a

theorem spectralChartStratumStoppedNoise_adapted {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ ω, Continuous (fun t => M t ω)) (m : ℕ) (T : Time)
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (ε : Fin n → ℝ) (hε : ∀ i, 0 < ε i) (i : Fin n) (a : MatrixDriver n) :
    StronglyAdapted F (spectralChartStratumStoppedNoise M m T g ε i a) :=
  fun t => (continuous_spectralChartCutoffNoiseCoefficient g hg ε hε i a).comp_stronglyMeasurable
    (spectralChartStratumStoppedMatrix_adapted F M hMa hMc m T t)

theorem spectralChartStratumStoppedNoise_continuous {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time)
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (ε : Fin n → ℝ) (hε : ∀ i, 0 < ε i) (i : Fin n) (a : MatrixDriver n) (ω : Ω)
    (hM : Continuous (fun t => M t ω)) :
    Continuous (fun t => spectralChartStratumStoppedNoise M m T g ε i a t ω) :=
  (continuous_spectralChartCutoffNoiseCoefficient g hg ε hε i a).comp
    (spectralChartStratumStoppedMatrix_continuous M m T ω hM)

/-- The actual stopped rows are orthonormal at every time, including after
the exit: their continuous freezing uses the endpoint inside the closed compact stratum. No Brownian law is assumed in this algebraic theorem. -/
theorem spectralChartStratumStoppedNoise_rowGram {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time)
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (ε : Fin n → ℝ) (hε : ∀ i, 0 < ε i)
    (hchart : ∀ w ∈ spectralChartCompactStratum n m,
      Function.Injective (fun j => spectralChartEigenvalue j w) ∧
        ∀ i, ε i ≤ spectralChartEigenvalue i w ∧ g i =ᶠ[𝓝 w] spectralChartEigenvalue i)
    (ω : Ω) (hM : Continuous (fun t => M t ω)) (hzero : glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)
    (t : Time) (i j : Fin n) :
    (∑ a, spectralChartStratumStoppedNoise M m T g ε i a t ω *
      spectralChartStratumStoppedNoise M m T g ε j a t ω) = if i=j then 1 else 0 := by
  let s := min t (spectralChartStratumExit M m T ω)
  have hc := hchart _ (spectralChartStratumExit_prefix M m T ω hM hzero s (min_le_right _ _))
  have he (k : Fin n) : spectralChartEigenvalue k (glGramCoordinates M s ω) =
      (glMatrix_sortedGram (M s ω)).1 k :=
    spectralChart_cutoff_value (M s ω) k (spectralChartEigenvalue k) Filter.EventuallyEq.rfl
  have hs : Function.Injective (glMatrix_sortedGram (M s ω)).1 := by
    simpa only [he] using hc.1
  exact spectralChartCutoffNoiseCoefficient_rowGram g ε hε (M s ω) hs
    (fun k => (hc.2 k).2) (fun k => (he k) ▸ (hc.2 k).1) i j

/-- Throughout the live prefix the stopped representative agrees exactly
with the original normalized spectral coefficient of the matrix process. -/
theorem spectralChartStratumStoppedNoise_eq_onPrefix {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time)
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (ε : Fin n → ℝ)
    (hchart : ∀ w ∈ spectralChartCompactStratum n m,
      Function.Injective (fun j => spectralChartEigenvalue j w) ∧
        ∀ i, ε i ≤ spectralChartEigenvalue i w ∧ g i =ᶠ[𝓝 w] spectralChartEigenvalue i)
    (ω : Ω) (hM : Continuous (fun t => M t ω)) (hzero : glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)
    (t : Time) (ht : t ≤ spectralChartStratumExit M m T ω) (i : Fin n) (a : MatrixDriver n) :
    spectralChartStratumStoppedNoise M m T g ε i a t ω = spectralChartNoiseCoefficient (M t ω) i a := by
  have hc := hchart _ (spectralChartStratumExit_prefix M m T ω hM hzero t ht)
  change spectralChartCutoffNoiseCoefficient g ε (M (min t _) ω) i a = _
  rw [min_eq_left ht]
  apply spectralChartCutoffNoiseCoefficient_eq g ε (M t ω) i a (hc.2 i).2
  exact (spectralChart_cutoff_value (M t ω) i (spectralChartEigenvalue i) Filter.EventuallyEq.rfl) ▸ (hc.2 i).1

end GLNSpde
