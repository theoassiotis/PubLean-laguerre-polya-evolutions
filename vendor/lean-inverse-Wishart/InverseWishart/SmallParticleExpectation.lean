module

public import InverseWishart.LaguerreCorrelation
public import InverseWishart.UniformSmallParticles
public import InverseWishart.MatrixWeyl
public import InverseWishart.Statements

/-! The first correlation identity for the small-particle cutoffs in Sections 6 and 7. -/

@[expose] public section

open scoped BigOperators Classical
open Filter MeasureTheory Set

namespace InverseWishart

open Draft

noncomputable def finiteParticleSum {N : ℕ} (g : Positive → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i, if h : 0 < x i then g ⟨x i, h⟩ else 0

private theorem finiteParticleSum_eq_factorialTest {N : ℕ}
    (g : Positive → ℝ) (x : Fin N → ℝ) :
    finiteParticleSum g x = finiteFactorialTest (fun p : Fin 1 → Positive => g (p 0)) x := by
  unfold finiteParticleSum finiteFactorialTest
  let e := @Equiv.uniqueEmbeddingEquivResult (Fin 1) (Fin N) _
  rw [← e.sum_comp (fun i => if h : 0 < x i then g ⟨x i, h⟩ else 0)]
  apply Finset.sum_congr rfl
  intro f _
  change (if h : 0 < x (f 0) then g ⟨x (f 0), h⟩ else 0) = _
  have he : (∀ i, 0 < x (f i)) ↔ 0 < x (f 0) :=
    ⟨fun h => h 0, fun h i => by simpa only [Subsingleton.elim i (0 : Fin 1)] using h⟩
  by_cases h : 0 < x (f 0)
  · rw [dite_eq_left h, dite_eq_left (he.mpr h)]
  · rw [dite_eq_right h, dite_eq_right (fun hp => h (he.mp hp))]

theorem measurable_finiteParticleSum {N : ℕ} {g : Positive → ℝ} (hg : Measurable g) :
    Measurable (@finiteParticleSum N g) := by
  have he : finiteParticleSum (N := N) g = _ := funext (finiteParticleSum_eq_factorialTest g)
  rw [he]
  exact measurable_finiteFactorialTest (hg.comp (measurable_pi_apply 0))

/-- The (r=1) correlation identity for every bounded Borel weight on a positive particle. -/
theorem integral_finiteParticleSum (ν : ℝ) (hν : -1 < ν) {N : ℕ} (hN : 0 < N)
    (g : Positive → ℝ) (hg : Measurable g) {B : ℝ} (hB : ∀ t, ‖g t‖ ≤ B) :
    Integrable (finiteParticleSum g) (scaledFiniteEigenvalueLaw ν N) ∧
    Integrable (fun t => g t * scaledInverseLaguerreKernel ν N t t) positiveLebesgue ∧
    (∫ x, finiteParticleSum g x ∂scaledFiniteEigenvalueLaw ν N) =
      ∫ t, g t * scaledInverseLaguerreKernel ν N t t ∂positiveLebesgue := by
  let φ := fun p : Fin 1 → Positive => g (p 0)
  have H := finiteInverseLaguerreCorrelation_bounded ν hν hN φ
    (hg.comp (measurable_pi_apply 0)) (fun p => hB (p 0))
  obtain ⟨hI, hC, hE⟩ := H
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Positive)
  have hμ : MeasurePreserving e (Measure.pi fun _ : Fin 1 => positiveLebesgue) positiveLebesgue :=
    measurePreserving_piUnique (fun _ : Fin 1 => positiveLebesgue)
  let G := fun t : Positive => g t * scaledInverseLaguerreKernel ν N t t
  have he : correlationTest (scaledInverseLaguerreKernel ν N) φ = G ∘ e := by
    funext x
    unfold correlationTest
    rw [Matrix.det_fin_one]
    rfl
  have hf : (finiteParticleSum (N := N) g) = finiteFactorialTest φ :=
    funext (finiteParticleSum_eq_factorialTest g)
  rw [he] at hC hE
  rw [hf]
  exact ⟨hI, (hμ.integrable_comp_emb e.measurableEmbedding).mp hC,
    hE.trans (hμ.integral_comp' G)⟩

noncomputable def smallParticleTrace {N : ℕ} (d : ℝ) (x : Fin N → ℝ) : ℝ :=
  finiteParticleSum (fun t : Positive => if t.val < d then t.val else 0) x

theorem measurable_smallParticleTrace (N : ℕ) (d : ℝ) :
    Measurable (@smallParticleTrace N d) :=
  measurable_finiteParticleSum
    (measurable_subtype_coe.ite (measurableSet_lt measurable_subtype_coe measurable_const)
      measurable_const)

theorem smallParticleTrace_nonneg {N : ℕ} (d : ℝ) (x : Fin N → ℝ) :
    0 ≤ smallParticleTrace d x := by
  unfold smallParticleTrace finiteParticleSum
  apply Finset.sum_nonneg
  intro i _
  split
  · rename_i hp
    change 0 ≤ (if x i < d then x i else 0)
    split
    · exact hp.le
    · exact le_rfl
  · exact le_rfl

/-- The finite expected small-particle trace equals the integral in Proposition 5.1. -/
theorem integral_smallParticleTrace (ν : ℝ) (hν : -1 < ν) {N : ℕ} (hN : 0 < N)
    {d : ℝ} (hd : 0 < d) :
    Integrable (smallParticleTrace d) (scaledFiniteEigenvalueLaw ν N) ∧
    (∫ x, smallParticleTrace d x ∂scaledFiniteEigenvalueLaw ν N) =
      ∫ t in {t : Positive | t.val < d}, t.val * scaledInverseLaguerreKernel ν N t t
        ∂positiveLebesgue := by
  let g := fun t : Positive => if t.val < d then t.val else 0
  let S := {t : Positive | t.val < d}
  have hS : MeasurableSet S := measurableSet_lt measurable_subtype_coe measurable_const
  have hg : Measurable g := measurable_subtype_coe.ite hS measurable_const
  have hB (t : Positive) : ‖g t‖ ≤ d := by
    dsimp only [g]
    split
    · rename_i ht
      rw [Real.norm_of_nonneg t.property.le]
      exact ht.le
    · simpa using hd.le
  obtain ⟨hI, _, hE⟩ := integral_finiteParticleSum ν hν hN g hg hB
  refine ⟨hI, hE.trans ?_⟩
  rw [← integral_indicator hS]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    by_cases ht : t ∈ S
    · have ht' : t.val < d := ht
      simp only [g, ite_eq_left ht', indicator_of_mem ht]
    · have ht' : ¬t.val < d := ht
      simp only [g, ite_eq_right ht', indicator_of_notMem ht, zero_mul]

/-- The scaled row of a matrix corner, using the exact normalization from Section 3. -/
noncomputable def scaledCornerEigenvalues (N : ℕ) (A : InfiniteHermitian) (i : Fin N) : ℝ :=
  eigenvalues (corner N A) i / (N : ℝ)

theorem measurable_scaledCornerEigenvalues (hW : FiniteWeylFormula) (N : ℕ) :
    Measurable (scaledCornerEigenvalues N) :=
  measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp ((hW N).1.comp (continuous_corner N).measurable)).div_const _

/-- Equation (4.1) applies to the actual scaled matrix corner under the Weyl identification. -/
theorem map_scaledCornerEigenvalues_of_weyl (hW : FiniteWeylFormula)
    {ν : ℝ} (hν : -1 < ν) {M : ProbabilityMeasure InfiniteHermitian}
    (hM : IsInverseWishart ν M) (n : ℕ) :
    (M : Measure InfiniteHermitian).map (scaledCornerEigenvalues (n + 1)) =
      scaledFiniteEigenvalueLaw ν (n + 1) := by
  let N := n + 1
  let f : (Fin N → ℝ) → (Fin N → ℝ) := fun x i => x i / (N : ℝ)
  have hf : Measurable f := measurable_pi_iff.mpr fun i => (measurable_pi_apply i).div_const _
  have he : Measurable (@eigenvalues N) := (hW N).1
  have hmeas : Measurable (corner N) := (continuous_corner N).measurable
  change (M : Measure InfiniteHermitian).map (f ∘ eigenvalues ∘ corner N) = _
  rw [← Measure.map_map hf (he.comp hmeas), ← Measure.map_map he hmeas, hM n,
    finiteEigenvalueIdentification_of_weyl hW ν hν N (Nat.succ_pos n)]
  rfl

end InverseWishart
