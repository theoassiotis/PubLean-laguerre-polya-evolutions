module

public import LaguerreEvolution.Internal.ExponentialPolynomialMomentDeterminacy
public import LaguerreEvolution.Internal.NonnegativeOrderedChamber
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! Exponential moment determinacy on the actual unbounded ordered chamber. -/

@[expose] public section
open Set MeasureTheory MvPolynomial
open scoped BigOperators
namespace LaguerreGeneral.Internal

noncomputable def permutationMeasure (n : ℕ) (μ : Measure (Fin n → ℝ)) :
    Measure (Fin n → ℝ) :=
  ∑ σ : Equiv.Perm (Fin n), μ.map (fun x => x ∘ σ)

instance permutationMeasure_finite (n : ℕ) (μ : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ] : IsFiniteMeasure (permutationMeasure n μ) := by
  unfold permutationMeasure
  infer_instance

lemma measurable_permute_tuple (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Measurable (fun x : Fin n → ℝ => x ∘ σ) := by fun_prop

noncomputable def permutationPolynomial (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ := ∑ σ : Equiv.Perm (Fin n), rename σ p

lemma permutationPolynomial_symmetric (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (permutationPolynomial n p).IsSymmetric := by
  classical
  intro τ
  simp only [permutationPolynomial, map_sum, rename_rename]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => by rfl)

lemma integral_permutationMeasure (n : ℕ) (μ : Measure (Fin n → ℝ))
    (p : MvPolynomial (Fin n) ℝ)
    (hi : ∀ q : MvPolynomial (Fin n) ℝ, Integrable (fun x => eval x q) μ) :
    (∫ x, eval x p ∂permutationMeasure n μ) =
      ∫ x, eval x (permutationPolynomial n p) ∂μ := by
  classical
  have hmap (σ : Equiv.Perm (Fin n)) : Integrable (fun x => eval x p)
      (μ.map (fun x => x ∘ σ)) := by
    rw [integrable_map_measure p.continuous_eval.aestronglyMeasurable
      (measurable_permute_tuple n σ).aemeasurable]
    simpa only [eval_rename, Function.comp_def] using hi (rename σ p)
  rw [permutationMeasure, integral_finsetSum_measure (fun σ _ => hmap σ)]
  simp only [permutationPolynomial, map_sum]
  rw [integral_finsetSum Finset.univ (f := fun (σ : Equiv.Perm (Fin n)) x => eval x (rename σ p))
    (fun σ _ => hi (rename σ p))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_map (measurable_permute_tuple n σ).aemeasurable
    p.continuous_eval.aestronglyMeasurable]
  simp only [eval_rename, Function.comp_def]

lemma norm_permute_tuple_le_trace (n : ℕ) (x : Fin n → ℝ)
    (hx : 0 ≤ x) (σ : Equiv.Perm (Fin n)) : ‖x ∘ σ‖ ≤ ∑ i, x i := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => hx i))).mpr
  intro i
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hx (σ i))]
  exact Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ _)

lemma integrable_exp_norm_permutationMeasure (n : ℕ)
    (μ : Measure (Fin n → ℝ)) (ε : ℝ) (hε : 0 ≤ ε)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ x)
    (hexp : Integrable (fun x => Real.exp (ε * ∑ i, x i)) μ) :
    Integrable (fun x => Real.exp (ε * ‖x‖)) (permutationMeasure n μ) := by
  classical
  apply integrable_finsetSum_measure.mpr
  intro σ _
  rw [integrable_map_measure (by fun_prop : AEStronglyMeasurable
    (fun x : Fin n → ℝ => Real.exp (ε * ‖x‖))
      (μ.map (fun x => x ∘ σ))) (measurable_permute_tuple n σ).aemeasurable]
  apply hexp.mono' ((show Continuous (fun x : Fin n → ℝ =>
    Real.exp (ε * ‖x ∘ σ‖)) by fun_prop).aestronglyMeasurable)
  filter_upwards [hpos] with x hx
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (norm_permute_tuple_le_trace n x hx σ) hε)

def permutationSaturation (n : ℕ) (s : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ∃ σ : Equiv.Perm (Fin n), x ∘ σ ∈ s}

lemma measurableSet_permutationSaturation (n : ℕ) {s : Set (Fin n → ℝ)}
    (hs : MeasurableSet s) : MeasurableSet (permutationSaturation n s) := by
  classical
  unfold permutationSaturation
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun σ => hs.preimage (measurable_permute_tuple n σ)

lemma permute_mem_permutationSaturation (n : ℕ) (s : Set (Fin n → ℝ))
    (x : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    x ∘ τ ∈ permutationSaturation n s ↔ x ∈ permutationSaturation n s := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨τ * σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨τ⁻¹ * σ, ?_⟩
    simpa only [Function.comp_def, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv,
      Equiv.apply_symm_apply] using hσ

lemma monotone_mem_permutationSaturation (n : ℕ) (s : Set (Fin n → ℝ))
    (hs : s ⊆ {x | Monotone x}) (x : Fin n → ℝ) (hx : Monotone x) :
    x ∈ permutationSaturation n s ↔ x ∈ s := by
  constructor
  · rintro ⟨σ, hσ⟩
    have he : x ∘ σ = x := by
      simpa only [Function.comp_id, Equiv.coe_refl] using
        (Tuple.unique_monotone (σ := σ) (τ := Equiv.refl _) (hs hσ) hx)
    rwa [he] at hσ
  · intro h
    exact ⟨Equiv.refl _, by simpa using h⟩

lemma permutationMeasure_injective_on_monotone (n : ℕ)
    (μ ν : Measure (Fin n → ℝ))
    (hμ : ∀ᵐ x ∂μ, Monotone x) (hν : ∀ᵐ x ∂ν, Monotone x)
    (he : permutationMeasure n μ = permutationMeasure n ν) : μ = ν := by
  classical
  have hs (ρ : Measure (Fin n → ℝ)) (hρ : ∀ᵐ x ∂ρ, Monotone x)
      (s : Set (Fin n → ℝ)) (hsm : MeasurableSet s) (hso : s ⊆ {x | Monotone x}) :
      permutationMeasure n ρ (permutationSaturation n s) =
        Fintype.card (Equiv.Perm (Fin n)) • ρ s := by
    have hsat := measurableSet_permutationSaturation n hsm
    simp only [permutationMeasure, Measure.finsetSum_apply]
    have hh (σ : Equiv.Perm (Fin n)) :
        ρ.map (fun x => x ∘ σ) (permutationSaturation n s) = ρ s := by
      rw [Measure.map_apply (measurable_permute_tuple n σ) hsat]
      apply measure_congr
      filter_upwards [hρ] with x hx
      exact propext ((permute_mem_permutationSaturation n s x σ).trans
        (monotone_mem_permutationSaturation n s hso x hx))
    simp only [hh, Finset.sum_const, Finset.card_univ]
  apply Measure.ext
  intro s hsm
  let t := s ∩ {x | Monotone x}
  have htm : MeasurableSet t := hsm.inter isClosed_monotone.measurableSet
  have htμ : μ t = μ s := measure_congr (by filter_upwards [hμ] with x hx; simp [t, hx])
  have htν : ν t = ν s := measure_congr (by filter_upwards [hν] with x hx; simp [t, hx])
  have h := congrArg (fun ρ : Measure (Fin n → ℝ) => ρ (permutationSaturation n t)) he
  rw [hs μ hμ t htm (fun _ hx => hx.2), hs ν hν t htm (fun _ hx => hx.2), htμ, htν] at h
  simp only [nsmul_eq_mul] at h
  exact (ENNReal.mul_right_inj (by positivity) (by simp)).mp h

lemma measure_eq_of_ae_orderedNonnegative_symmetric_moments (n : ℕ)
    (μ ν : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ orderedNonnegativeChamber n)
    (hν : ∀ᵐ x ∂ν, x ∈ orderedNonnegativeChamber n)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hμexp : Integrable (fun x => Real.exp (ε * ∑ i, x i)) μ)
    (hνexp : Integrable (fun x => Real.exp (δ * ∑ i, x i)) ν)
    (hμint : ∀ p : MvPolynomial (Fin n) ℝ, Integrable (fun x => eval x p) μ)
    (hνint : ∀ p : MvPolynomial (Fin n) ℝ, Integrable (fun x => eval x p) ν)
    (hm : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      (∫ x, eval x p ∂μ) = ∫ x, eval x p ∂ν) : μ = ν := by
  apply permutationMeasure_injective_on_monotone n μ ν
    (hμ.mono fun _ h => h.1) (hν.mono fun _ h => h.1)
  apply realPi_measure_eq_of_polynomial_moments_exp_norm n _ _ ε δ hε hδ
    (integrable_exp_norm_permutationMeasure n μ ε hε.le (hμ.mono fun _ h => h.2) hμexp)
    (integrable_exp_norm_permutationMeasure n ν δ hδ.le (hν.mono fun _ h => h.2) hνexp)
  intro p
  rw [integral_permutationMeasure n μ p hμint, integral_permutationMeasure n ν p hνint]
  exact hm _ (permutationPolynomial_symmetric n p)

lemma polynomial_bound_by_one_add_trace (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ x : Fin n → ℝ, 0 ≤ x →
      ‖eval x p‖ ≤ C * (1 + ∑ i, x i) ^ k := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨‖a‖, norm_nonneg _, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨C, hC, k, hk⟩ := hp
    obtain ⟨D, hD, l, hl⟩ := hq
    refine ⟨C + D, add_nonneg hC hD, k + l, ?_⟩
    intro x hx
    have hbase : 1 ≤ 1 + ∑ i, x i := by
      have ht : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx i)
      linarith only [ht]
    calc
      ‖eval x (p + q)‖ ≤ ‖eval x p‖ + ‖eval x q‖ := by
        rw [map_add]; exact norm_add_le _ _
      _ ≤ C * (1 + ∑ i, x i) ^ k + D * (1 + ∑ i, x i) ^ l :=
        add_le_add (hk x hx) (hl x hx)
      _ ≤ C * (1 + ∑ i, x i) ^ (k + l) + D * (1 + ∑ i, x i) ^ (k + l) :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (Nat.le_add_right _ _)) hC)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (Nat.le_add_left _ _)) hD)
      _ = (C + D) * (1 + ∑ i, x i) ^ (k + l) := by ring
  | mul_X p j hp =>
    obtain ⟨C, hC, k, hk⟩ := hp
    refine ⟨C, hC, k + 1, ?_⟩
    intro x hx
    have ht : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx i)
    have hj : x j ≤ 1 + ∑ i, x i := by
      have h := Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ j)
      linarith only [h]
    simp only [map_mul, eval_X, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hx j)]
    calc
      |eval x p| * x j ≤ (C * (1 + ∑ i, x i) ^ k) * (1 + ∑ i, x i) :=
        mul_le_mul (hk x hx) hj (hx j) (mul_nonneg hC (pow_nonneg (by linarith) _))
      _ = C * (1 + ∑ i, x i) ^ (k + 1) := by rw [pow_succ]; ring

lemma integrable_polynomial_of_exp_trace (n : ℕ)
    (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 ≤ x) (ε : ℝ) (hε : 0 < ε)
    (hexp : Integrable (fun x => Real.exp (ε * ∑ i, x i)) μ)
    (p : MvPolynomial (Fin n) ℝ) : Integrable (fun x => eval x p) μ := by
  have hplus : Integrable (fun x => Real.exp (ε * (1 + ∑ i, x i))) μ := by
    convert hexp.const_mul (Real.exp ε) using 1
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  have hminus : Integrable (fun x : Fin n → ℝ => Real.exp (-ε * (1 + ∑ i, x i))) μ := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards [hpos] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have ht : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx i)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (by linarith)
  obtain ⟨C, hC, k, hk⟩ := polynomial_bound_by_one_add_trace n p
  apply ((ProbabilityTheory.integrable_pow_of_integrable_exp_mul hε.ne' hplus hminus k).const_mul C).mono'
    p.continuous_eval.aestronglyMeasurable
  filter_upwards [hpos] with x hx
  exact hk x hx

lemma measure_eq_of_ae_orderedNonnegative_symmetric_moments_exp (n : ℕ)
    (μ ν : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ orderedNonnegativeChamber n)
    (hν : ∀ᵐ x ∂ν, x ∈ orderedNonnegativeChamber n)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hμexp : Integrable (fun x => Real.exp (ε * ∑ i, x i)) μ)
    (hνexp : Integrable (fun x => Real.exp (δ * ∑ i, x i)) ν)
    (hm : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      (∫ x, eval x p ∂μ) = ∫ x, eval x p ∂ν) : μ = ν :=
  measure_eq_of_ae_orderedNonnegative_symmetric_moments n μ ν hμ hν ε δ hε hδ hμexp hνexp
    (integrable_polynomial_of_exp_trace n μ (hμ.mono fun _ h => h.2) ε hε hμexp)
    (integrable_polynomial_of_exp_trace n ν (hν.mono fun _ h => h.2) δ hδ hνexp) hm

lemma map_eq_of_ae_orderedNonnegative_symmetric_moments_exp
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (n : ℕ) (X : Ω → Fin n → ℝ) (Y : Ξ → Fin n → ℝ)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (hXch : ∀ᵐ ω ∂P, X ω ∈ orderedNonnegativeChamber n)
    (hYch : ∀ᵐ ω ∂Q, Y ω ∈ orderedNonnegativeChamber n)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hXexp : Integrable (fun ω => Real.exp (ε * ∑ i, X ω i)) P)
    (hYexp : Integrable (fun ω => Real.exp (δ * ∑ i, Y ω i)) Q)
    (hm : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      (∫ ω, eval (X ω) p ∂P) = ∫ ω, eval (Y ω) p ∂Q) : P.map X = Q.map Y := by
  apply measure_eq_of_ae_orderedNonnegative_symmetric_moments_exp n (P.map X) (Q.map Y)
    ((ae_map_iff hX (isClosed_orderedNonnegativeChamber n).measurableSet).mpr hXch)
    ((ae_map_iff hY (isClosed_orderedNonnegativeChamber n).measurableSet).mpr hYch)
    ε δ hε hδ
  · exact (integrable_map_measure (by fun_prop) hX).mpr hXexp
  · exact (integrable_map_measure (by fun_prop) hY).mpr hYexp
  · intro p hp
    rw [integral_map hX p.continuous_eval.aestronglyMeasurable,
      integral_map hY p.continuous_eval.aestronglyMeasurable]
    exact hm p hp

lemma orderedNonnegativeChamber_measure_eq_of_symmetric_moments_exp (n : ℕ)
    (μ ν : Measure (orderedNonnegativeChamber n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hμexp : Integrable (fun x => Real.exp (ε * ∑ i, x.val i)) μ)
    (hνexp : Integrable (fun x => Real.exp (δ * ∑ i, x.val i)) ν)
    (hm : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      (∫ x, eval x.val p ∂μ) = ∫ x, eval x.val p ∂ν) : μ = ν := by
  have hmap := map_eq_of_ae_orderedNonnegative_symmetric_moments_exp μ ν n
    Subtype.val Subtype.val measurable_subtype_coe.aemeasurable measurable_subtype_coe.aemeasurable
    (Filter.Eventually.of_forall fun x => x.property)
    (Filter.Eventually.of_forall fun x => x.property) ε δ hε hδ hμexp hνexp hm
  exact (MeasurableEmbedding.subtype_coe (isClosed_orderedNonnegativeChamber n).measurableSet).map_injective hmap

end LaguerreGeneral.Internal
