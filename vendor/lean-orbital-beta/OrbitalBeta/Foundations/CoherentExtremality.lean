module

public import OrbitalBeta.Foundations.CoherentCorrespondence



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace OrbitalBeta.Foundations
open Draft



def ExtremalMarginals (K : Links) (μ : RowMarginals) : Prop :=
  BackwardMarginals K μ ∧ ∀ (P Q : RowMarginals) (r : ℝ),
    BackwardMarginals K P → BackwardMarginals K Q → 0 < r → r < 1 →
    (∀ n, (μ n : Measure (Row (n+1))) =
      ENNReal.ofReal r • (P n : Measure (Row (n+1))) +
      ENNReal.ofReal (1-r) • (Q n : Measure (Row (n+1)))) → P = μ ∧ Q = μ

/-- Actual convex combination of probability measures, including endpoint weights. -/
def convexProbability {X : Type*} [MeasurableSpace X] (P Q : ProbabilityMeasure X)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal r • (P : Measure X) + ENNReal.ofReal (1-r) • (Q : Measure X), by
    constructor
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    simp only [measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hr0 (sub_nonneg.mpr hr1)]
    norm_num⟩

@[simp] theorem convexProbability_coe {X : Type*} [MeasurableSpace X]
    (P Q : ProbabilityMeasure X) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (convexProbability P Q r hr0 hr1 : Measure X) =
      ENNReal.ofReal r • (P : Measure X) + ENNReal.ofReal (1-r) • (Q : Measure X) := rfl



theorem coherent_convexProbability (K : Links) (P Q : Draft.Law)
    (hP : Coherent K P) (hQ : Coherent K Q) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Coherent K (convexProbability P Q r hr0 hr1) := by
  constructor
  · change ∀ᵐ a ∂ENNReal.ofReal r • (P : Measure Draft.Array) +
        ENNReal.ofReal (1-r) • (Q : Measure Draft.Array), IsInterlacing a
    exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure hP.1 _, Measure.ae_smul_measure hQ.1 _⟩
  · intro n E hE B hB
    change (ENNReal.ofReal r • (P : Measure Draft.Array) +
        ENNReal.ofReal (1-r) • (Q : Measure Draft.Array)) (E ∩ {a | a n ∈ B}) =
      ∫⁻ a in E, K n (a (n+1)) B ∂(ENNReal.ofReal r • (P : Measure Draft.Array) +
        ENNReal.ofReal (1-r) • (Q : Measure Draft.Array))
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_add, Measure.restrict_smul, lintegral_add_measure, lintegral_smul_measure]
    rw [hP.2 n E hE B hB, hQ.2 n E hE B hB]

theorem lawRowMarginals_convexProbability (P Q : Draft.Law)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    (lawRowMarginals (convexProbability P Q r hr0 hr1) n : Measure (Row (n+1))) =
      ENNReal.ofReal r • (lawRowMarginals P n : Measure (Row (n+1))) +
      ENNReal.ofReal (1-r) • (lawRowMarginals Q n : Measure (Row (n+1))) := by
  change Measure.map (fun a : Draft.Array => a n)
    (ENNReal.ofReal r • (P : Measure Draft.Array) + ENNReal.ofReal (1-r) • (Q : Measure Draft.Array)) = _
  rw [Measure.map_add _ _ (measurable_pi_apply n),
    Measure.map_smul _ (measurable_pi_apply n).aemeasurable,
    Measure.map_smul _ (measurable_pi_apply n).aemeasurable]
  rfl

def convexRowMarginals (P Q : RowMarginals) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    RowMarginals := fun n => convexProbability (P n) (Q n) r hr0 hr1

theorem lawRowMarginals_convexProbability_eq (P Q : Draft.Law)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    lawRowMarginals (convexProbability P Q r hr0 hr1) =
      convexRowMarginals (lawRowMarginals P) (lawRowMarginals Q) r hr0 hr1 := by
  funext n
  apply Subtype.ext
  exact lawRowMarginals_convexProbability P Q r hr0 hr1 n

theorem lawRowMarginals_convexExtensions (θ : Theta) (P Q : RowMarginals)
    (hP : BackwardMarginals (dixonAnderson θ) P)
    (hQ : BackwardMarginals (dixonAnderson θ) Q)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    lawRowMarginals (convexProbability (orbitalBetaExtension θ P)
      (orbitalBetaExtension θ Q) r hr0 hr1) = convexRowMarginals P Q r hr0 hr1 := by
  rw [lawRowMarginals_convexProbability_eq,
    lawRowMarginals_orbitalBetaExtension θ P hP, lawRowMarginals_orbitalBetaExtension θ Q hQ]

theorem backwardMarginals_convexRowMarginals (θ : Theta) (P Q : RowMarginals)
    (hP : BackwardMarginals (dixonAnderson θ) P)
    (hQ : BackwardMarginals (dixonAnderson θ) Q)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    BackwardMarginals (dixonAnderson θ) (convexRowMarginals P Q r hr0 hr1) := by
  have h := coherent_backwardMarginals (dixonAnderson θ) _
    (coherent_convexProbability _ _ _ (orbitalBetaExtension_coherent θ P hP)
      (orbitalBetaExtension_coherent θ Q hQ) r hr0 hr1)
  rw [lawRowMarginals_convexExtensions θ P Q hP hQ r hr0 hr1] at h
  exact h

/-- The inverse of the canonical row-law correspondence preserves actual
convex probability combinations, including both endpoint weights. -/
theorem orbitalBetaExtension_affine (θ : Theta) (P Q : RowMarginals)
    (hP : BackwardMarginals (dixonAnderson θ) P)
    (hQ : BackwardMarginals (dixonAnderson θ) Q)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    orbitalBetaExtension θ (convexRowMarginals P Q r hr0 hr1) =
      convexProbability (orbitalBetaExtension θ P) (orbitalBetaExtension θ Q) r hr0 hr1 := by
  have h := coherent_eq_orbitalBetaExtension θ _
    (coherent_convexProbability _ _ _ (orbitalBetaExtension_coherent θ P hP)
      (orbitalBetaExtension_coherent θ Q hQ) r hr0 hr1)
  rw [lawRowMarginals_convexExtensions θ P Q hP hQ r hr0 hr1] at h
  exact h.symm

theorem extremal_implies_extremalMarginals (θ : Theta) (M : Draft.Law)
    (hM : Draft.Extremal (dixonAnderson θ) M) :
    ExtremalMarginals (dixonAnderson θ) (lawRowMarginals M) := by
  refine ⟨coherent_backwardMarginals _ M hM.1, ?_⟩
  intro P Q r hP hQ hr0 hr1 hdec
  let R : Draft.Law := convexProbability (orbitalBetaExtension θ P)
    (orbitalBetaExtension θ Q) r hr0.le hr1.le
  have hR : Coherent (dixonAnderson θ) R :=
    coherent_convexProbability _ _ _ (orbitalBetaExtension_coherent θ P hP)
      (orbitalBetaExtension_coherent θ Q hQ) r hr0.le hr1.le
  have hrows : lawRowMarginals R = lawRowMarginals M := by
    rw [lawRowMarginals_convexExtensions θ P Q hP hQ r hr0.le hr1.le]
    funext n
    apply Subtype.ext
    exact (hdec n).symm
  have hRM : R = M := by
    apply coherent_law_ext θ R M hR hM.1
    intro n
    exact congrArg (fun μ : RowMarginals => (μ n : Measure (Row (n+1)))) hrows
  have hmeasure : (M : Measure Draft.Array) =
      ENNReal.ofReal r • (orbitalBetaExtension θ P : Measure Draft.Array) +
      ENNReal.ofReal (1-r) • (orbitalBetaExtension θ Q : Measure Draft.Array) := by
    rw [← hRM]
    rfl
  obtain ⟨hPM,hQM⟩ := hM.2 (orbitalBetaExtension θ P) (orbitalBetaExtension θ Q) r
    (orbitalBetaExtension_coherent θ P hP) (orbitalBetaExtension_coherent θ Q hQ) hr0 hr1 hmeasure
  constructor
  · calc
      P = lawRowMarginals (orbitalBetaExtension θ P) :=
        (lawRowMarginals_orbitalBetaExtension θ P hP).symm
      _ = lawRowMarginals M := congrArg lawRowMarginals hPM
  · calc
      Q = lawRowMarginals (orbitalBetaExtension θ Q) :=
        (lawRowMarginals_orbitalBetaExtension θ Q hQ).symm
      _ = lawRowMarginals M := congrArg lawRowMarginals hQM

theorem extremal_of_extremalMarginals (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M)
    (hμ : ExtremalMarginals (dixonAnderson θ) (lawRowMarginals M)) :
    Draft.Extremal (dixonAnderson θ) M := by
  refine ⟨hM, ?_⟩
  intro P Q r hP hQ hr0 hr1 hdec
  have hMMix : M = convexProbability P Q r hr0.le hr1.le := Subtype.ext hdec
  have hrows : ∀ n, (lawRowMarginals M n : Measure (Row (n+1))) =
      ENNReal.ofReal r • (lawRowMarginals P n : Measure (Row (n+1))) +
      ENNReal.ofReal (1-r) • (lawRowMarginals Q n : Measure (Row (n+1))) := by
    intro n
    rw [hMMix]
    exact lawRowMarginals_convexProbability P Q r hr0.le hr1.le n
  obtain ⟨hPM,hQM⟩ := hμ.2 (lawRowMarginals P) (lawRowMarginals Q) r
    (coherent_backwardMarginals _ P hP) (coherent_backwardMarginals _ Q hQ) hr0 hr1 hrows
  constructor
  · apply coherent_law_ext θ P M hP hM
    intro n
    exact congrArg (fun μ : RowMarginals => (μ n : Measure (Row (n+1)))) hPM
  · apply coherent_law_ext θ Q M hQ hM
    intro n
    exact congrArg (fun μ : RowMarginals => (μ n : Measure (Row (n+1)))) hQM

theorem extremal_iff_coherent_and_extremalMarginals (θ : Theta) (M : Draft.Law) :
    Draft.Extremal (dixonAnderson θ) M ↔
      Coherent (dixonAnderson θ) M ∧
        ExtremalMarginals (dixonAnderson θ) (lawRowMarginals M) :=
  ⟨fun h => ⟨h.1, extremal_implies_extremalMarginals θ M h⟩,
    fun h => extremal_of_extremalMarginals θ M h.1 h.2⟩

theorem extremal_iff_extremalMarginals (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) :
    Draft.Extremal (dixonAnderson θ) M ↔
      ExtremalMarginals (dixonAnderson θ) (lawRowMarginals M) :=
  ⟨extremal_implies_extremalMarginals θ M, extremal_of_extremalMarginals θ M hM⟩

theorem orbitalBetaExtension_extremal_iff (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) :
    Draft.Extremal (dixonAnderson θ) (orbitalBetaExtension θ μ) ↔
      ExtremalMarginals (dixonAnderson θ) μ := by
  rw [extremal_iff_extremalMarginals θ _ (orbitalBetaExtension_coherent θ μ hμ),
    lawRowMarginals_orbitalBetaExtension θ μ hμ]

end OrbitalBeta.Foundations
