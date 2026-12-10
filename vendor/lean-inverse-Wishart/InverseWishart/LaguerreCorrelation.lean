module

public import InverseWishart.FiniteKernelTransport
public import InverseWishart.LaguerreJointDensity
public import InverseWishart.ProjectionIntegration
public import InverseWishart.SymmetricChamber
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Ordinary Laguerre correlation identities and the resulting proof of equation (4.1). -/

@[expose] public section

open scoped BigOperators Classical ENNReal
open Equiv Filter MeasureTheory Set

namespace InverseWishart

open Draft

private noncomputable abbrev positiveProductMeasure (n : ℕ) : Measure (Fin n → Positive) :=
  Measure.pi fun _ : Fin n => positiveLebesgue

private theorem laguerreKernel_eq_gram (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    laguerreKernel ν N = gramKernel (fun i : Fin N => laguerreWavefunction ν i) :=
  funext fun x => funext fun y => laguerreKernel_eq_projection ν hν N x y

private theorem integrable_laguerreKernelDet (ν : ℝ) (hν : -1 < ν) (N n : ℕ) :
    Integrable (kernelDet (n := n) (laguerreKernel ν N)) (positiveProductMeasure n) := by
  rw [laguerreKernel_eq_gram ν hν N]
  exact integrable_kernelDet_gram (fun i : Fin N => laguerreWavefunction ν i)
    (fun i j => (laguerreWavefunction_orthonormal ν hν i j).1) n

private theorem laguerreKernelDet_nonneg (ν : ℝ) (hν : -1 < ν) (N : ℕ) {n : ℕ}
    (x : Fin n → Positive) : 0 ≤ kernelDet (laguerreKernel ν N) x := by
  rw [laguerreKernel_eq_gram ν hν N]
  exact kernelDet_gram_nonneg _ x

private theorem measurable_laguerreKernelDet (ν : ℝ) (hν : -1 < ν) (N n : ℕ) :
    Measurable (kernelDet (n := n) (laguerreKernel ν N)) := by
  unfold kernelDet
  simp only [Matrix.det_apply', Matrix.of_apply, laguerreKernel_eq_projection ν hν]
  refine Finset.measurable_sum _ fun σ _ => measurable_const.mul
    (Finset.measurable_prod _ fun j _ => Finset.measurable_sum _ fun i _ => ?_)
  exact ((continuous_laguerreWavefunction ν hν i).measurable.comp (measurable_pi_apply (σ j))).mul
    ((continuous_laguerreWavefunction ν hν i).measurable.comp (measurable_pi_apply j))

private theorem integral_laguerreKernelDet_full (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    (∫ x, kernelDet (laguerreKernel ν N) x ∂positiveProductMeasure N) = (N.factorial : ℝ) := by
  have h := integral_kernelDet_addNat_of_projection positiveLebesgue (laguerreKernel ν N) N
    (integrable_laguerreKernelDet ν hν N)
    (fun x => (laguerreKernel_integral_cons ν hν N x).2)
    (r := 0) (s := N) (by omega) (φ := fun _ => (1 : ℝ)) measurable_const (B := 1) (by simp)
  have h0 (x : Fin 0 → Positive) : kernelDet (laguerreKernel ν N) x = 1 :=
    Matrix.det_isEmpty
  let J (n : ℕ) := ∫ x, kernelDet (laguerreKernel ν N) x ∂positiveProductMeasure n
  have hJ : J (0 + N) = (N.factorial : ℝ) := by
    simpa only [one_mul, Nat.sub_zero, Nat.descFactorial_self, h0, integral_const, measureReal_def,
      Measure.pi_empty_univ, ENNReal.toReal_one, smul_eq_mul, mul_one, J] using h
  exact (congrArg J (Nat.zero_add N)).symm.trans hJ

private theorem integral_laguerreKernelDet_chamber (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    (∫ x in {x : Fin N → Positive | Antitone x}, kernelDet (laguerreKernel ν N) x
      ∂positiveProductMeasure N) = 1 := by
  have h := integral_eq_factorial_mul_integral_antitone (kernelDet (laguerreKernel ν N))
    (integrable_laguerreKernelDet ν hν N N)
    (fun σ x => kernelDet_permute _ x σ) (kernelDet_eq_zero_of_not_injective _)
  rw [integral_laguerreKernelDet_full ν hν N] at h
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero N) (h.symm.trans (mul_one _).symm)

private theorem map_restrict_positiveCoordinates (N : ℕ) :
    ((positiveProductMeasure N).restrict {x : Fin N → Positive | Antitone x}).map
      positiveCoordinates = volume.restrict (positiveChamber N) := by
  have hm := measurableEmbedding_positiveCoordinates N
  have hc : positiveCoordinates ⁻¹' positiveChamber N = {x : Fin N → Positive | Antitone x} := by
    ext x
    refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun i => (x i).property⟩⟩
  have hsub : positiveChamber N ⊆ positiveOrthant N := fun _ hx => hx.2
  rw [← hc, ← hm.restrict_map, map_positiveCoordinates, Measure.restrict_restrict
    (measurableSet_positiveChamber N), inter_eq_left.mpr hsub]

@[no_expose] noncomputable def laguerreProjectionChamberLaw (ν : ℝ) (N : ℕ) :
    Measure (Fin N → Positive) :=
  ((positiveProductMeasure N).restrict {x : Fin N → Positive | Antitone x}).withDensity
    (fun x => ENNReal.ofReal (kernelDet (laguerreKernel ν N) x))

private theorem laguerreProjectionChamberLaw_univ (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    laguerreProjectionChamberLaw ν N univ = 1 := by
  unfold laguerreProjectionChamberLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_laguerreKernelDet ν hν N N).integrableOn
      (Eventually.of_forall (laguerreKernelDet_nonneg ν hν N)),
    integral_laguerreKernelDet_chamber ν hν N, ENNReal.ofReal_one]

/-- The given ordered Laguerre law has the full projection determinant as its positive density. -/
theorem laguerreEigenvalueLaw_eq_projectionChamber (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    laguerreEigenvalueLaw ν N =
      (laguerreProjectionChamberLaw ν N).map positiveCoordinates := by
  let w (x : Fin N → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (vandermonde x ^ 2 * ∏ i, laguerreWeight ν (x i))
  let μ := (positiveProductMeasure N).restrict {x : Fin N → Positive | Antitone x}
  have hw : Measurable w := by
    apply Measurable.ennreal_ofReal
    refine (show Measurable (fun x : Fin N → ℝ => vandermonde x ^ 2) from by
      unfold vandermonde
      fun_prop).mul (Finset.measurable_prod _ fun i _ => ?_)
    change Measurable (fun x : Fin N → ℝ => (x i) ^ ν * Real.exp (-x i))
    exact ((measurable_pi_apply i).pow_const ν).mul (by fun_prop)
  have hm := measurableEmbedding_positiveCoordinates N
  have hmap : (μ.withDensity (w ∘ positiveCoordinates)).map positiveCoordinates =
      (volume.restrict (positiveChamber N)).withDensity w := by
    rw [← map_restrict_positiveCoordinates N]
    apply Measure.ext
    intro s hs
    rw [hm.map_apply, withDensity_apply _ (hm.measurable hs), withDensity_apply _ hs]
    exact (setLIntegral_map hs hw hm.measurable).symm
  have hd (x : Fin N → Positive) : w (positiveCoordinates x) =
      ENNReal.ofReal (laguerreNormProduct ν N) * ENNReal.ofReal (kernelDet (laguerreKernel ν N) x) := by
    change ENNReal.ofReal (vandermonde (fun i => (x i).val) ^ 2 *
      ∏ i, laguerreWeight ν (x i).val) = _
    rw [laguerre_density_eq_norm_mul_kernelDet ν hν x,
      ENNReal.ofReal_mul (laguerreNormProduct_pos hν N).le]
  have hf : (w ∘ positiveCoordinates) =
      ENNReal.ofReal (laguerreNormProduct ν N) •
        (fun x : Fin N → Positive => ENNReal.ofReal (kernelDet (laguerreKernel ν N) x)) :=
    funext hd
  change normalize ((volume.restrict (positiveChamber N)).withDensity w) = _
  rw [← hmap, ← normalize_map _ hm.measurable, hf,
    withDensity_smul _ (measurable_laguerreKernelDet ν hν N N).ennreal_ofReal,
    normalize_smul _ (ENNReal.ofReal_pos.mpr (laguerreNormProduct_pos hν N)).ne' ENNReal.ofReal_ne_top]
  congr 1
  change normalize (laguerreProjectionChamberLaw ν N) = laguerreProjectionChamberLaw ν N
  rw [normalize, laguerreProjectionChamberLaw_univ ν hν N, inv_one, one_smul]

theorem exists_norm_bound_of_compactSupport {X : Type*} [TopologicalSpace X] {φ : X → ℝ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) : ∃ B : ℝ, ∀ x, ‖φ x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hs.bddAbove_image hφ.norm.continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left ..)
  · have hz : φ x = 0 := by
      by_contra hc
      exact hx (subset_tsupport _ hc)
    simp [hz]

private theorem finiteFactorialTest_positiveCoordinates {r N : ℕ} (φ : (Fin r → Positive) → ℝ)
    (x : Fin N → Positive) :
    finiteFactorialTest φ (positiveCoordinates x) = ∑ labels : Fin r ↪ Fin N, φ (x ∘ labels) := by
  unfold finiteFactorialTest
  apply Finset.sum_congr rfl
  intro labels _
  exact dite_eq_left (fun _ => (x _).property)

private theorem sum_labels_permute {r N : ℕ} (φ : (Fin r → Positive) → ℝ)
    (x : Fin N → Positive) (σ : Perm (Fin N)) :
    (∑ labels : Fin r ↪ Fin N, φ ((x ∘ σ) ∘ labels)) =
      ∑ labels : Fin r ↪ Fin N, φ (x ∘ labels) := by
  let e := Equiv.embeddingCongr (Equiv.refl (Fin r)) σ
  rw [← e.sum_comp (fun labels => φ (x ∘ labels))]
  rfl

private theorem exists_perm_comp_embedding {r N : ℕ} (a b : Fin r ↪ Fin N) :
    ∃ σ : Perm (Fin N), ∀ j, σ (a j) = b j := by
  let ea := Equiv.ofInjective a a.injective
  let eb := Equiv.ofInjective b b.injective
  have hc : Fintype.card ((Set.range a)ᶜ : Set (Fin N)) =
      Fintype.card ((Set.range b)ᶜ : Set (Fin N)) := by
    change Fintype.card {x : Fin N // ¬x ∈ Set.range a} =
      Fintype.card {x : Fin N // ¬x ∈ Set.range b}
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      ← Fintype.card_congr ea, ← Fintype.card_congr eb]
  let e := Equiv.sumCongr (ea.symm.trans eb) (Fintype.equivOfCardEq hc)
  let σ := ((Equiv.Set.sumCompl (Set.range a)).symm.trans e).trans
    (Equiv.Set.sumCompl (Set.range b))
  refine ⟨σ, fun j => ?_⟩
  have hj : (Equiv.Set.sumCompl (Set.range a)).symm (a j) = Sum.inl (ea j) :=
    (Equiv.Set.sumCompl (Set.range a)).injective (by simp [ea])
  simp [σ, hj, e, eb]

private theorem integral_weighted_kernel_embedding {r N : ℕ} (ν : ℝ)
    {φ : (Fin r → Positive) → ℝ} (a b : Fin r ↪ Fin N) :
    (∫ x, φ (x ∘ a) * kernelDet (laguerreKernel ν N) x ∂positiveProductMeasure N) =
      ∫ x, φ (x ∘ b) * kernelDet (laguerreKernel ν N) x ∂positiveProductMeasure N := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp_embedding a b
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N => Positive) σ.symm
  have hm : MeasurePreserving e (positiveProductMeasure N) (positiveProductMeasure N) :=
    measurePreserving_piCongrLeft (fun _ : Fin N => positiveLebesgue) σ.symm
  have he (x : Fin N → Positive) : e x = x ∘ σ := by
    funext i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  calc
    _ = ∫ x, φ ((e x) ∘ a) * kernelDet (laguerreKernel ν N) (e x)
        ∂positiveProductMeasure N := (hm.integral_comp' _).symm
    _ = _ := by
      congr 1
      funext x
      have hab : (x ∘ σ) ∘ a = x ∘ b := funext fun i => congrArg x (hσ i)
      rw [he, hab, kernelDet_permute]

private theorem integral_phi_laguerreKernelDet_addNat (ν : ℝ) (hν : -1 < ν)
    {r s : ℕ} {φ : (Fin r → Positive) → ℝ} (hφ : Measurable φ) {B : ℝ}
    (hB : ∀ x, ‖φ x‖ ≤ B) :
    (∫ x, φ (x ∘ Fin.addNatEmb s) * kernelDet (laguerreKernel ν (r + s)) x
      ∂positiveProductMeasure (r + s)) =
      (s.factorial : ℝ) *
        ∫ x, correlationTest (laguerreKernel ν (r + s)) φ x ∂positiveProductMeasure r := by
  have h := integral_kernelDet_addNat_of_projection positiveLebesgue (laguerreKernel ν (r + s))
    (r + s) (integrable_laguerreKernelDet ν hν (r + s))
    (fun x => (laguerreKernel_integral_cons ν hν (r + s) x).2)
    (r := r) (s := s) le_rfl hφ hB
  rw [show r + s - r = s by omega, Nat.descFactorial_self] at h
  exact h

/-- Section 4's ordinary Laguerre law satisfies the identity for each bounded measurable test. -/
theorem finiteLaguerreCorrelation_bounded (ν : ℝ) (hν : -1 < ν) (N r : ℕ)
    (φ : (Fin r → Positive) → ℝ) (hφ : Measurable φ) {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) :
    FiniteCorrelationIdentity (laguerreEigenvalueLaw ν N) (laguerreKernel ν N) φ := by
  let K := laguerreKernel ν N
  let F (x : Fin N → Positive) := ∑ labels : Fin r ↪ Fin N, φ (x ∘ labels)
  have hmeas (labels : Fin r ↪ Fin N) :
      Measurable (fun x : Fin N → Positive => φ (x ∘ labels)) :=
    hφ.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (labels i))
  have hI (labels : Fin r ↪ Fin N) :
      Integrable (fun x : Fin N → Positive => φ (x ∘ labels) * kernelDet K x)
        (positiveProductMeasure N) :=
    integrable_bounded_mul (integrable_laguerreKernelDet ν hν N N) (hmeas labels) (fun x => hB _)
  have hF : Integrable (fun x => F x * kernelDet K x) (positiveProductMeasure N) := by
    simp only [F, Finset.sum_mul]
    exact integrable_finsetSum _ fun labels _ => hI labels
  have hDensity := (measurable_laguerreKernelDet ν hν N N).ennreal_ofReal
  have hFinite : ∀ᵐ x ∂(positiveProductMeasure N).restrict {x : Fin N → Positive | Antitone x},
      ENNReal.ofReal (kernelDet K x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hKnonneg := laguerreKernelDet_nonneg ν hν N (n := N)
  have hmap := measurableEmbedding_positiveCoordinates N
  have htest : (finiteFactorialTest φ ∘ positiveCoordinates) = F :=
    funext (finiteFactorialTest_positiveCoordinates φ)
  have hChamber :
      (∫ x, finiteFactorialTest φ x ∂laguerreEigenvalueLaw ν N) =
        ∫ x in {x : Fin N → Positive | Antitone x}, F x * kernelDet K x
          ∂positiveProductMeasure N := by
    rw [laguerreEigenvalueLaw_eq_projectionChamber ν hν N, hmap.integral_map]
    change (∫ x, (finiteFactorialTest φ ∘ positiveCoordinates) x
      ∂laguerreProjectionChamberLaw ν N) = _
    rw [htest, laguerreProjectionChamberLaw, integral_withDensity_eq_integral_toReal_smul
      hDensity hFinite]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (ENNReal.ofReal (kernelDet (laguerreKernel ν N) x)).toReal * F x =
        F x * kernelDet K x
      rw [ENNReal.toReal_ofReal (hKnonneg x)]
      exact mul_comm _ _
  refine ⟨?_, integrable_bounded_mul (integrable_laguerreKernelDet ν hν N r) hφ hB, ?_⟩
  · rw [laguerreEigenvalueLaw_eq_projectionChamber ν hν N, hmap.integrable_map_iff, htest,
      laguerreProjectionChamberLaw, integrable_withDensity_iff_integrable_smul' hDensity hFinite]
    apply hF.integrableOn.congr
    exact Eventually.of_forall fun x => by
      change F x * kernelDet K x =
        (ENNReal.ofReal (kernelDet (laguerreKernel ν N) x)).toReal * F x
      rw [ENNReal.toReal_ofReal (hKnonneg x)]
      exact mul_comm _ _
  · rw [hChamber]
    have hm := integral_eq_factorial_mul_integral_antitone _ hF
      (fun σ x => by
        change (∑ e : Fin r ↪ Fin N, φ ((x ∘ σ) ∘ e)) * kernelDet K (x ∘ σ) = _
        rw [sum_labels_permute, kernelDet_permute])
      (fun x hx => by rw [kernelDet_eq_zero_of_not_injective K x hx, mul_zero])
    have hfac : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
    apply mul_left_cancel₀ hfac
    rw [← hm]
    by_cases hr : r ≤ N
    · obtain ⟨s, hNs⟩ := Nat.exists_eq_add_of_le hr
      subst N
      let a : Fin r ↪ Fin (r + s) := Fin.addNatEmb s
      change (∫ x, (∑ labels : Fin r ↪ Fin (r + s), φ (x ∘ labels)) *
        kernelDet (laguerreKernel ν (r + s)) x ∂positiveProductMeasure (r + s)) = _
      simp only [Finset.sum_mul]
      rw [integral_finsetSum _ (fun i _ => hI i)]
      have he (labels : Fin r ↪ Fin (r + s)) :
          (∫ x, φ (x ∘ labels) * kernelDet (laguerreKernel ν (r + s)) x
            ∂positiveProductMeasure (r + s)) =
          (s.factorial : ℝ) * ∫ x, correlationTest (laguerreKernel ν (r + s)) φ x
            ∂positiveProductMeasure r :=
        (integral_weighted_kernel_embedding ν labels a).trans
          (integral_phi_laguerreKernelDet_addNat ν hν hφ hB)
      calc
        _ = ∑ _ : Fin r ↪ Fin (r + s), (s.factorial : ℝ) *
            ∫ x, correlationTest (laguerreKernel ν (r + s)) φ x ∂positiveProductMeasure r :=
          Finset.sum_congr rfl (fun labels _ => he labels)
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
            Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
          have h := Nat.factorial_mul_descFactorial (by omega : r ≤ r + s)
          rw [show r + s - r = s by omega] at h
          rw [Nat.mul_comm, h]
    · have hEmpty : IsEmpty (Fin r ↪ Fin N) := ⟨fun i =>
        hr (by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding i)⟩
      have hzero (x : Fin r → Positive) : kernelDet K x = 0 := by
        rw [show K = _ from laguerreKernel_eq_gram ν hν N]
        exact kernelDet_gram_eq_zero_of_card_lt _ x (by simpa using Nat.lt_of_not_ge hr)
      have hz (x : Fin r → Positive) : correlationTest K φ x = 0 := by
        change φ x * kernelDet K x = 0
        rw [hzero, mul_zero]
      change _ = (N.factorial : ℝ) *
        ∫ x, correlationTest K φ x ∂positiveProductMeasure r
      have hz' : correlationTest K φ = fun _ => 0 := funext hz
      simp only [F, Finset.univ_eq_empty, Finset.sum_empty, zero_mul, integral_zero, hz', mul_zero]

/-- Section 4's ordinary Laguerre law in the compact continuous test convention. -/
theorem finiteLaguerreCorrelation : FiniteLaguerreCorrelation := by
  intro ν hν N _ r φ hφ hs
  obtain ⟨B, hB⟩ := exists_norm_bound_of_compactSupport hφ hs
  exact finiteLaguerreCorrelation_bounded ν hν N (r + 1) φ hφ.measurable hB

/-- Equation (4.1), including the checked identity for the normalized ordered eigenvalue law. -/
theorem finiteInverseLaguerreCorrelation : FiniteInverseLaguerreCorrelation :=
  finiteInverseLaguerreCorrelation_of_laguerre finiteLaguerreCorrelation

/-- The same identity for bounded Borel tests, including the cutoffs in Sections 6 and 7. -/
theorem finiteInverseLaguerreCorrelation_bounded (ν : ℝ) (hν : -1 < ν) {N r : ℕ}
    (hN : 0 < N) (φ : (Fin r → Positive) → ℝ) (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) :
    FiniteCorrelationIdentity (scaledFiniteEigenvalueLaw ν N) (scaledInverseLaguerreKernel ν N) φ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < 2 / (N : ℝ) := div_pos (by norm_num) hn
  let T := reciprocalPositivePi r hc
  exact finiteCorrelationIdentity_reciprocal ν hN hc rfl φ hφ
    (finiteLaguerreCorrelation_bounded ν hν N r (φ ∘ T)
      (hφ.comp T.continuous.measurable) (fun x => hB _))

end InverseWishart
