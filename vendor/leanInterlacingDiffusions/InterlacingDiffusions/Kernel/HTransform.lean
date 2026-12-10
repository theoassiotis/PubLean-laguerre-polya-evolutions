module

public import InterlacingDiffusions.Kernel.Doob
public import InterlacingDiffusions.Kernel.Normalization

/-! Conditional kernel-level normalization and h-transforms.
The original intertwining and eigenrelation are explicit hypotheses. This file
does not identify a kernel with a diffusion or a reflected stochastic equation. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InterlacingDiffusions

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- The actual link integral inherits the eigenrelation through the original
kernel intertwining. This is an identity of nonnegative integrals, without
positivity or finiteness assumptions on the weight or its integral. -/
theorem kernelNormalizer_eigen_of_intertwining
    (P : Kernel A A) (Q : Kernel B B) (Λ : Kernel A B)
    {h : B → ℝ≥0∞} (hh : Measurable h) (c : ℝ≥0∞)
    (heigen : ∀ b, ∫⁻ b', h b' ∂Q b = c * h b)
    (hintertwine : Λ ∘ₖ P = Q ∘ₖ Λ) (a : A) :
    ∫⁻ a', kernelNormalizer Λ h a' ∂P a = c * kernelNormalizer Λ h a := by
  calc
    ∫⁻ a', kernelNormalizer Λ h a' ∂P a = ∫⁻ b, h b ∂(Λ ∘ₖ P) a :=
      (Kernel.lintegral_comp Λ P a hh).symm
    _ = ∫⁻ b, h b ∂(Q ∘ₖ Λ) a := by rw [hintertwine]
    _ = ∫⁻ b, ∫⁻ b', h b' ∂Q b ∂Λ a := Kernel.lintegral_comp Q Λ a hh
    _ = ∫⁻ b, c * h b ∂Λ a := lintegral_congr heigen
    _ = c * kernelNormalizer Λ h a := lintegral_const_mul c hh

/-- The eigenvalue-normalized transform of a kernel. -/
def hTransform (κ : Kernel A A) [IsSFiniteKernel κ]
    (c : ℝ≥0∞) (h : A → ℝ≥0∞) : Kernel A A :=
  weightedKernel κ c⁻¹ h h

theorem normalizedLink_eq_weightedKernel (Λ : Kernel A B) [IsSFiniteKernel Λ]
    (h : B → ℝ≥0∞) :
    normalizedLink Λ h = weightedKernel Λ 1 (kernelNormalizer Λ h) h := by
  simp [normalizedLink, weightedKernel]

/-- An actual eigenintegral gives unit mass after the h-transform. -/
theorem isMarkovKernel_hTransform_of_eigen (κ : Kernel A A) [IsSFiniteKernel κ]
    {h : A → ℝ≥0∞} (hh : Measurable h)
    (hposfin : ∀ a, 0 < h a ∧ h a < ∞)
    {c : ℝ≥0∞} (hc : 0 < c ∧ c < ∞)
    (heigen : ∀ a, ∫⁻ a', h a' ∂κ a = c * h a) :
    IsMarkovKernel (hTransform κ c h) := by
  apply weightedKernel_isMarkov κ c⁻¹ hh hh
    (fun a => (hposfin a).1.ne') (fun a => (hposfin a).2.ne)
  intro a
  rw [heigen a, ← mul_assoc,
    ENNReal.inv_mul_cancel hc.1.ne' hc.2.ne, one_mul]

/-- The normalized actual link intertwines the compatible transforms.
The finite-positive actual normalizer is retained explicitly. -/
theorem normalizedLink_hTransform_intertwining
    (P : Kernel A A) (Q : Kernel B B) (Λ : Kernel A B)
    [IsSFiniteKernel P] [IsSFiniteKernel Q] [IsSFiniteKernel Λ]
    {h : B → ℝ≥0∞} (hh : Measurable h)
    (hposfin : ∀ b, 0 < h b ∧ h b < ∞)
    (hH : ∀ a, 0 < kernelNormalizer Λ h a ∧ kernelNormalizer Λ h a < ∞)
    (c : ℝ≥0∞) (hintertwine : Λ ∘ₖ P = Q ∘ₖ Λ) :
    normalizedLink Λ h ∘ₖ hTransform P c (kernelNormalizer Λ h) =
      hTransform Q c h ∘ₖ normalizedLink Λ h := by
  rw [normalizedLink_eq_weightedKernel]
  exact weightedKernel_intertwining P Q Λ c⁻¹ (measurable_kernelNormalizer Λ hh) hh
    (fun a => (hH a).1.ne') (fun a => (hH a).2.ne)
    (fun b => (hposfin b).1.ne') (fun b => (hposfin b).2.ne) hintertwine

/-- Abstract conditional h-transform theorem with the actual link normalizer.
The original kernel intertwining and Q eigenrelation remain hypotheses;
positivity and finiteness of the actual H integral are not inferred from them. -/
theorem normalizedLink_hTransform
    (P : Kernel A A) (Q : Kernel B B) (Λ : Kernel A B)
    [IsSFiniteKernel P] [IsSFiniteKernel Q] [IsSFiniteKernel Λ]
    {h : B → ℝ≥0∞} (hh : Measurable h)
    (hposfin : ∀ b, 0 < h b ∧ h b < ∞)
    (hH : ∀ a, 0 < kernelNormalizer Λ h a ∧ kernelNormalizer Λ h a < ∞)
    {c : ℝ≥0∞} (hc : 0 < c ∧ c < ∞)
    (heigen : ∀ b, ∫⁻ b', h b' ∂Q b = c * h b)
    (hintertwine : Λ ∘ₖ P = Q ∘ₖ Λ) :
    IsMarkovKernel (normalizedLink Λ h) ∧
      IsMarkovKernel (hTransform P c (kernelNormalizer Λ h)) ∧
      IsMarkovKernel (hTransform Q c h) ∧
      normalizedLink Λ h ∘ₖ hTransform P c (kernelNormalizer Λ h) =
        hTransform Q c h ∘ₖ normalizedLink Λ h := by
  refine ⟨isMarkovKernel_normalizedLink Λ hh hH, ?_,
    isMarkovKernel_hTransform_of_eigen Q hh hposfin hc heigen,
    normalizedLink_hTransform_intertwining P Q Λ hh hposfin hH c hintertwine⟩
  exact isMarkovKernel_hTransform_of_eigen P (measurable_kernelNormalizer Λ hh) hH hc
    (kernelNormalizer_eigen_of_intertwining P Q Λ hh c heigen hintertwine)

/-- h-transforms preserve composition when the eigenvalue scalars multiply. -/
theorem hTransform_comp (κ η : Kernel A A)
    [IsSFiniteKernel κ] [IsSFiniteKernel η]
    {h : A → ℝ≥0∞} (hh : Measurable h)
    (hposfin : ∀ a, 0 < h a ∧ h a < ∞)
    (c d : ℝ≥0∞) (hd : 0 < d ∧ d < ∞) :
    hTransform (η ∘ₖ κ) (d * c) h = hTransform η d h ∘ₖ hTransform κ c h := by
  unfold hTransform
  rw [ENNReal.mul_inv (Or.inl hd.1.ne') (Or.inl hd.2.ne)]
  exact weightedKernel_comp κ η c⁻¹ d⁻¹ hh hh hh
    (fun a => (hposfin a).1.ne') (fun a => (hposfin a).2.ne)

/-- The unit-eigenvalue h-transform of the identity kernel is the identity. -/
theorem hTransform_id {h : A → ℝ≥0∞} (hh : Measurable h)
    (hposfin : ∀ a, 0 < h a ∧ h a < ∞) :
    hTransform (Kernel.id : Kernel A A) 1 h = Kernel.id := by
  apply Kernel.ext_fun
  intro a f hf
  change ∫⁻ b, f b ∂weightedKernel Kernel.id 1⁻¹ h h a = _
  rw [lintegral_weightedKernel _ _ hh hh a hf,
    Kernel.lintegral_id' (show Measurable (fun b => (1⁻¹ * h b / h a) * f b) by fun_prop),
    Kernel.lintegral_id' hf]
  simp [ENNReal.div_self (hposfin a).1.ne' (hposfin a).2.ne]

/-- A family of s-finite kernels with a common positive finite eigenfunction
and multiplicative positive finite eigenvalues becomes a Markov semigroup.
Time may be any additive monoid, including nonnegative real time. -/
theorem hTransform_semigroup {T : Type*} [AddMonoid T]
    (K : T → Kernel A A) [∀ t, IsSFiniteKernel (K t)]
    (c : T → ℝ≥0∞) {h : A → ℝ≥0∞} (hh : Measurable h)
    (hposfin : ∀ a, 0 < h a ∧ h a < ∞)
    (hc : ∀ t, 0 < c t ∧ c t < ∞)
    (hc_zero : c 0 = 1) (hc_add : ∀ s t, c (s + t) = c t * c s)
    (hK_zero : K 0 = Kernel.id) (hK_add : ∀ s t, K (s + t) = K t ∘ₖ K s)
    (heigen : ∀ t a, ∫⁻ a', h a' ∂K t a = c t * h a) :
    hTransform (K 0) (c 0) h = Kernel.id ∧
      (∀ t, IsMarkovKernel (hTransform (K t) (c t) h)) ∧
      ∀ s t, hTransform (K (s + t)) (c (s + t)) h =
        hTransform (K t) (c t) h ∘ₖ hTransform (K s) (c s) h := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hK_zero, hc_zero] using hTransform_id hh hposfin
  · intro t
    exact isMarkovKernel_hTransform_of_eigen (K t) hh hposfin (hc t) (heigen t)
  · intro s t
    simpa only [hK_add s t, hc_add s t] using
      hTransform_comp (K s) (K t) hh hposfin (c s) (c t) (hc t)

end InterlacingDiffusions
