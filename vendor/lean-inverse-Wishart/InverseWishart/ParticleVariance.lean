module

public import InverseWishart.FactorialMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-! The standard determinantal variance bound used to rule out finitely many particles. -/

@[expose] public section

open scoped BigOperators Classical
open Filter MeasureTheory Set

namespace InverseWishart

noncomputable def particleWeight (f : Positive → ℝ) (ω : Omega) (i : ℕ) : ℝ :=
  if h : 0 < alphaPlus ω i then f ⟨alphaPlus ω i, h⟩ else 0

noncomputable def weightedParticleSum (f : Positive → ℝ) (ω : Omega) : ℝ :=
  ∑' i, particleWeight f ω i

private theorem particleWeight_finite {f : Positive → ℝ} (hs : HasCompactSupport f) (ω : Omega) :
    ∃ n : ℕ, ∀ i, n ≤ i → particleWeight f ω i = 0 := by
  by_cases hS : (tsupport f).Nonempty
  · obtain ⟨x, _, hx⟩ := hs.exists_isMinOn hS continuous_subtype_val.continuousOn
    have ht := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
      ω.property.2.2.2.2.1.tendsto_atTop_zero
    rw [Real.sqrt_zero] at ht
    have ha : Tendsto (alphaPlus ω) atTop (nhds 0) :=
      ht.congr fun i => Real.sqrt_sq (ω.property.2.2.1 i)
    obtain ⟨n, hn⟩ := eventually_atTop.mp ((tendsto_order.mp ha).2 x.val x.property)
    refine ⟨n, fun i hi => ?_⟩
    unfold particleWeight
    split
    · rename_i hp
      by_contra h
      exact (not_le_of_gt (hn i hi)) (hx (subset_tsupport _ h))
    · rfl
  · refine ⟨0, fun i _ => ?_⟩
    unfold particleWeight
    split
    · rename_i h
      by_contra hn
      exact hS ⟨_, subset_tsupport _ hn⟩
    · rfl

private theorem weightedParticleSum_eq_factorial (f : Positive → ℝ) (ω : Omega) :
    weightedParticleSum f ω = factorialTest (fun x : Fin 1 → Positive => f (x 0)) ω := by
  unfold weightedParticleSum factorialTest
  rw [← (Equiv.uniqueEmbeddingEquivResult (α := Fin 1) (β := ℕ)).tsum_eq]
  apply tsum_congr
  intro e
  change particleWeight f ω (e 0) = _
  unfold particleWeight
  have he : (∀ j, 0 < alphaPlus ω (e j)) ↔ 0 < alphaPlus ω (e 0) :=
    ⟨fun h => h 0, fun h j => by simpa only [Subsingleton.elim j (0 : Fin 1)] using h⟩
  by_cases h : 0 < alphaPlus ω (e 0)
  · rw [dite_eq_left h, dite_eq_left (he.mpr h)]
  · rw [dite_eq_right h, dite_eq_right (fun hp => h (he.mp hp))]

private def distinctPairs : Set (ℕ × ℕ) := {ij | ij.1 ≠ ij.2}

private def pairEmbedding : (Fin 2 ↪ ℕ) ≃ distinctPairs where
  toFun e := ⟨(e 0, e 1), fun h => zero_ne_one (e.injective h)⟩
  invFun ij := ⟨Fin.cases ij.val.1 (fun _ => ij.val.2), by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (ij.property h).elim
    · exact (ij.property h.symm).elim
    · rfl⟩
  left_inv e := Function.Embedding.ext fun i => by fin_cases i <;> rfl
  right_inv ij := Subtype.ext rfl

private theorem weightedParticleSum_sq {f : Positive → ℝ} (hs : HasCompactSupport f) (ω : Omega) :
    weightedParticleSum f ω ^ 2 = weightedParticleSum (fun z => f z ^ 2) ω +
      factorialTest (fun x : Fin 2 → Positive => f (x 0) * f (x 1)) ω := by
  let u := particleWeight f ω
  let g := fun ij : ℕ × ℕ => u ij.1 * u ij.2
  obtain ⟨n, hn⟩ := particleWeight_finite hs ω
  let S := Finset.range n
  have hu : Summable u :=
    summable_of_ne_finset_zero (s := S) (fun i hi => hn i (Nat.le_of_not_gt fun h => hi (Finset.mem_range.mpr h)))
  have hg (ij : ℕ × ℕ) (hi : ij ∉ S ×ˢ S) : g ij = 0 := by
    simp only [Finset.mem_product, not_and_or] at hi
    obtain h | h := hi
    · exact mul_eq_zero_of_left (hn _ (Nat.le_of_not_gt fun hh => h (Finset.mem_range.mpr hh))) _
    · exact mul_eq_zero_of_right _ (hn _ (Nat.le_of_not_gt fun hh => h (Finset.mem_range.mpr hh)))
  have hsplit : (∑' ij, g ij) = (∑' ij, distinctPairsᶜ.indicator g ij) +
      ∑' ij, distinctPairs.indicator g ij := by
    have h₁ : Summable (distinctPairsᶜ.indicator g) :=
      summable_of_ne_finset_zero (s := S ×ˢ S) fun i hi => by simp [indicator_apply, hg i hi]
    have h₂ : Summable (distinctPairs.indicator g) :=
      summable_of_ne_finset_zero (s := S ×ˢ S) fun i hi => by simp [indicator_apply, hg i hi]
    rw [← h₁.tsum_add h₂]
    apply tsum_congr
    intro ij
    by_cases h : ij ∈ distinctPairs
    · simp [h]
    · simp [h]
  have hd : (∑' ij, distinctPairsᶜ.indicator g ij) = weightedParticleSum (fun z => f z ^ 2) ω := by
    let e : ℕ ≃ (distinctPairsᶜ : Set (ℕ × ℕ)) :=
      ⟨fun i => ⟨(i,i), by simp [distinctPairs]⟩, fun ij => ij.val.1,
        fun _ => rfl, fun ij => Subtype.ext (Prod.ext rfl (by simpa [distinctPairs] using ij.property))⟩
    rw [← tsum_subtype, ← e.tsum_eq (fun ij => g ij.val)]
    apply tsum_congr
    intro i
    change u i * u i = particleWeight (fun z => f z ^ 2) ω i
    dsimp only [u, particleWeight]
    split
    · exact (pow_two _).symm
    · exact zero_mul _
  have ho : (∑' ij, distinctPairs.indicator g ij) =
      factorialTest (fun x : Fin 2 → Positive => f (x 0) * f (x 1)) ω := by
    rw [← tsum_subtype, ← pairEmbedding.tsum_eq (fun ij => g ij.val)]
    apply tsum_congr
    intro e
    change particleWeight f ω (e 0) * particleWeight f ω (e 1) = _
    unfold particleWeight
    have hp (h₀ : 0 < alphaPlus ω (e 0)) (h₁ : 0 < alphaPlus ω (e 1)) :
        ∀ j, 0 < alphaPlus ω (e j) := fun j => by fin_cases j; exacts [h₀, h₁]
    by_cases h₀ : 0 < alphaPlus ω (e 0) <;> by_cases h₁ : 0 < alphaPlus ω (e 1)
    · rw [dite_eq_left h₀, dite_eq_left h₁, dite_eq_left (hp h₀ h₁)]
    · rw [dite_eq_left h₀, dite_eq_right h₁, dite_eq_right (fun h => h₁ (h 1)), mul_zero]
    · have hn : ¬∀ j, 0 < alphaPlus ω (e j) := fun h => h₀ (h 0)
      rw [dite_eq_right h₀, dite_eq_right hn, zero_mul]
    · have hn : ¬∀ j, 0 < alphaPlus ω (e j) := fun h => h₀ (h 0)
      rw [dite_eq_right h₀, dite_eq_right hn, zero_mul]
  rw [weightedParticleSum, pow_two, hu.tsum_mul_tsum hu (summable_of_ne_finset_zero hg), hsplit, hd, ho]

theorem weightedParticleSum_integral {m : ProbabilityMeasure Omega} {K : Positive → Positive → ℝ}
    (h : HasDeterminantalPositiveSpectrum m K) {f : Positive → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) :
    Integrable (weightedParticleSum f) (m : Measure Omega) ∧
    Integrable (fun x => f x * K x x) positiveLebesgue ∧
    (∫ ω, weightedParticleSum f ω ∂(m : Measure Omega)) = ∫ x, f x * K x x ∂positiveLebesgue := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Positive)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin 1 => positiveLebesgue) positiveLebesgue :=
    measurePreserving_piUnique _
  let φ := fun x : Fin 1 → Positive => f (x 0)
  have hφc : Continuous φ := hf.comp (continuous_apply 0)
  have hφs : HasCompactSupport φ :=
    hs.comp_homeomorph (Homeomorph.piUnique (fun _ : Fin 1 => Positive))
  obtain ⟨hi, hJ, hE⟩ := h.2 0 φ hφc hφs
  have hself : weightedParticleSum f = factorialTest φ := funext (weightedParticleSum_eq_factorial f)
  let G := fun x => f x * K x x
  have heq : correlationTest K φ = G ∘ e := by
    funext x
    unfold correlationTest
    rw [Matrix.det_fin_one]
    rfl
  rw [heq] at hJ hE
  rw [hself]
  exact ⟨hi, (he.integrable_comp_emb e.measurableEmbedding).mp hJ, hE.trans (he.integral_comp' G)⟩

set_option maxHeartbeats 1000000 in
/-- A compact weight in [0,1] has variance bounded by its mean. -/
theorem weightedParticleSum_variance_le {m : ProbabilityMeasure Omega} {K : Positive → Positive → ℝ}
    (h : HasDeterminantalPositiveSpectrum m K) (hK : ∀ x y, K x y = K y x)
    (hdiag : ∀ x, 0 ≤ K x x) {f : Positive → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) :
    let X := weightedParticleSum f
    let E := ∫ ω, X ω ∂(m : Measure Omega)
    Integrable (fun ω => (X ω - E)^2) (m : Measure Omega) ∧
      (∫ ω, (X ω - E)^2 ∂(m : Measure Omega)) ≤ E := by
  dsimp only
  let μ : Measure Omega := m
  let X := weightedParticleSum f
  let E := ∫ ω, X ω ∂μ
  let q := fun x => f x * K x x
  let φ := fun x : Fin 2 → Positive => f (x 0) * f (x 1)
  have hφc : Continuous φ := (hf.comp (continuous_apply 0)).mul (hf.comp (continuous_apply 1))
  have hφs : HasCompactSupport φ := by
    let S := tsupport f ×ˢ tsupport f
    let T := (Homeomorph.piFinTwo (fun _ : Fin 2 => Positive)) ⁻¹' S
    have hT : IsCompact T := (Homeomorph.piFinTwo _).isCompact_preimage.mpr (hs.prod hs)
    apply hT.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hT.isClosed
    intro x hx
    change f (x 0) * f (x 1) ≠ 0 at hx
    exact ⟨subset_tsupport _ (fun h => hx (mul_eq_zero_of_left h _)),
      subset_tsupport _ (fun h => hx (mul_eq_zero_of_right _ h))⟩
  obtain ⟨hi, hq, hE⟩ := weightedParticleSum_integral h hf hs
  have hf₂ : Continuous (fun x => f x ^ 2) := hf.pow 2
  have hs₂ : HasCompactSupport (fun x => f x ^ 2) :=
    hs.comp_left (g := fun x : ℝ => x^2) (by simp)
  obtain ⟨hi₂, hq₂, hE₂⟩ := weightedParticleSum_integral h hf₂ hs₂
  obtain ⟨hP, hJ, hPq⟩ := h.2 1 φ hφc hφs
  have hX₂ : (fun ω => X ω ^ 2) =
      fun ω => weightedParticleSum (fun x => f x ^ 2) ω + factorialTest φ ω :=
    funext (weightedParticleSum_sq hs)
  have hXi : Integrable (fun ω => X ω ^ 2) μ := by
    rw [hX₂]
    exact hi₂.add hP
  have hE₂le : (∫ ω, weightedParticleSum (fun x => f x ^ 2) ω ∂μ) ≤ E := by
    change (∫ ω, weightedParticleSum (fun x => f x ^ 2) ω ∂(m : Measure Omega)) ≤
      ∫ ω, weightedParticleSum f ω ∂(m : Measure Omega)
    rw [hE₂, hE]
    apply integral_mono hq₂ hq
    intro x
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (h₀ x) (sub_nonneg.mpr (h₁ x))]) (hdiag x)
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Positive)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin 2 => positiveLebesgue)
      (positiveLebesgue.prod positiveLebesgue) := measurePreserving_piFinTwo _
  let q₂ := fun xy : Positive × Positive => q xy.1 * q xy.2
  have hqq : Integrable (q₂ ∘ e) (Measure.pi fun _ : Fin 2 => positiveLebesgue) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr (hq.mul_prod hq)
  have hPle : (∫ ω, factorialTest φ ω ∂μ) ≤ E^2 := by
    have hE' : E = ∫ x, q x ∂positiveLebesgue := hE
    rw [show (∫ ω, factorialTest φ ω ∂μ) = _ from hPq, hE', pow_two,
      ← integral_prod_mul q q, ← he.integral_comp' q₂]
    apply integral_mono hJ hqq
    intro x
    unfold correlationTest
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    rw [hK (x 1) (x 0)]
    change (f (x 0) * f (x 1)) * (K (x 0) (x 0) * K (x 1) (x 1) - K (x 0) (x 1) * K (x 0) (x 1))
      ≤ (f (x 0) * K (x 0) (x 0)) * (f (x 1) * K (x 1) (x 1))
    have hn := mul_nonneg (mul_nonneg (h₀ (x 0)) (h₀ (x 1))) (sq_nonneg (K (x 0) (x 1)))
    nlinarith
  have hmoment : (∫ ω, X ω ^ 2 ∂μ) ≤ E + E^2 := by
    rw [hX₂]
    exact (integral_add hi₂ hP).le.trans (add_le_add hE₂le hPle)
  have heq : (fun ω => (X ω - E)^2) = fun ω => X ω ^ 2 - (2 * E) * X ω + E^2 :=
    funext fun ω => by ring
  have hiE : Integrable (fun ω => (2 * E) * X ω) μ := hi.const_mul (2 * E)
  rw [heq]
  refine ⟨(hXi.sub hiE).add (integrable_const _), ?_⟩
  change (∫ ω, ((fun ω => X ω ^ 2) - (fun ω => (2 * E) * X ω)) ω + (fun _ => E^2) ω ∂μ) ≤ E
  rw [integral_add (hXi.sub hiE) (integrable_const (E^2))]
  simp only [Pi.sub_apply]
  rw [integral_sub hXi hiE, integral_const_mul]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  change (∫ ω, X ω ^ 2 ∂μ) - (2 * E) * E + E^2 ≤ E
  linarith [hmoment]

private theorem weightedParticleSum_le_of_alphaPlus_eq_zero {f : Positive → ℝ}
    (h₁ : ∀ x, f x ≤ 1) {ω : Omega} {i : ℕ} (hi : alphaPlus ω i = 0) :
    weightedParticleSum f ω ≤ (i : ℝ) := by
  unfold weightedParticleSum
  rw [tsum_eq_sum (s := Finset.range i) (fun j hj => by
    have hij : i ≤ j := Nat.le_of_not_gt fun h => hj (Finset.mem_range.mpr h)
    have hα : alphaPlus ω j ≤ 0 := (ω.property.1 hij).trans_eq hi
    exact dite_eq_right (not_lt_of_ge hα))]
  calc
    _ ≤ ∑ _ ∈ Finset.range i, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      unfold particleWeight
      split
      · exact h₁ _
      · norm_num
    _ = (i : ℝ) := by simp

/-- Unbounded expected mass of compact weights forces infinitely many positive labels. -/
theorem ae_alphaPlus_pos_of_unbounded_mean {m : ProbabilityMeasure Omega}
    {K : Positive → Positive → ℝ} (h : HasDeterminantalPositiveSpectrum m K)
    (hK : ∀ x y, K x y = K y x) (hdiag : ∀ x, 0 ≤ K x x)
    (hLarge : ∀ B : ℝ, ∃ f : ContinuousMap Positive ℝ, HasCompactSupport f ∧
      (∀ x, f x ∈ Icc 0 1) ∧ B ≤ ∫ ω, weightedParticleSum f ω ∂(m : Measure Omega)) :
    ∀ᵐ ω ∂(m : Measure Omega), ∀ i, 0 < alphaPlus ω i := by
  rw [ae_all_iff]
  intro i
  let μ : Measure Omega := m
  let A : Set Omega := {ω | alphaPlus ω i ≤ 0}
  have hAm : MeasurableSet A := measurableSet_le
    ((measurable_pi_apply i).comp <| measurable_fst.comp <| measurable_fst.comp measurable_subtype_coe)
    measurable_const
  apply ae_iff.mpr
  simp only [not_lt]
  change μ A = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! hA
  obtain ⟨f, hfs, hf, hE⟩ := hLarge (max (2 * (i : ℝ) + 1) (8 / μ.real A))
  let X := weightedParticleSum f
  let E := ∫ ω, X ω ∂μ
  change max (2 * (i : ℝ) + 1) (8 / μ.real A) ≤ E at hE
  have hEi : 2 * (i : ℝ) + 1 ≤ E := (le_max_left ..).trans hE
  have hEA : 8 ≤ E * μ.real A := by
    rw [← div_le_iff₀ hA]
    exact (le_max_right ..).trans hE
  have hE₀ : 0 < E := by linarith [Nat.cast_nonneg (α := ℝ) i]
  obtain ⟨hI, hV⟩ := weightedParticleSum_variance_le h hK hdiag f.continuous hfs
    (fun x => (hf x).1) (fun x => (hf x).2)
  have hLower : μ.real A * (E / 2)^2 ≤ ∫ ω, (X ω - E)^2 ∂μ := by
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator hAm]
    apply integral_mono ((integrable_const _).indicator hAm) hI
    intro ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have hω' : alphaPlus ω i = 0 := le_antisymm hω (ω.property.2.2.1 i)
      have hX := weightedParticleSum_le_of_alphaPlus_eq_zero (fun x => (hf x).2) hω'
      have hb : E / 2 ≤ E - X ω := by change X ω ≤ (i : ℝ) at hX; linarith
      calc
        _ ≤ (E - X ω)^2 := pow_le_pow_left₀ (show 0 ≤ E / 2 by positivity) hb 2
        _ = _ := by ring
    · rw [indicator_of_notMem hω]
      exact sq_nonneg _
  have hUpper : μ.real A * (E / 2)^2 ≤ E := hLower.trans hV
  have hmul := mul_le_mul_of_nonneg_right hEA hE₀.le
  nlinarith

end InverseWishart
