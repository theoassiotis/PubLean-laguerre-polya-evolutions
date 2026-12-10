import ISDE.Approximation.SymmetrizedRows
import ISDE.Intertwiners.HuaPickrellSignedRow
import CauchyMoments.GeneralizedCauchyEnsemble
import InterlacingDiffusions.Analysis.Andreief
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Finite Hua–Pickrell correlations at real parameter `s > -1/2`.
The labeled pseudo-Jacobi ensemble of Borodin–Olshanski,
arXiv:math-ph/0010015v1, is the symmetrization of the actual signed
equilibrium row law. We keep the original finite eigenvalue scale here. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ISDE

noncomputable section

open Approximation CauchyMoments OrbitalBeta.Draft OrbitalBeta.Foundations
open MatrixBougerol MatrixBougerol.ChamberDensity MatrixBougerol.HuaPickrellOrdered

theorem generalizedCauchyDensity_eq_realWeight_div
    (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) (x : Fin N → ℝ) :
    generalizedCauchyEigenvalueDensity s N hs x =
      eigenvalueWeight (s : ℂ) N x / generalizedCauchyEigenvalueNormalizer s N hs := by
  unfold generalizedCauchyEigenvalueDensity eigenvalueWeight
  congr 2
  apply prod_congr rfl
  intro i _
  simp only [scalarWeight, cauchyWeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_mul, Real.exp_zero, mul_one, neg_add_rev, add_comm, sub_eq_add_neg]

private theorem realOrderedNormalizer_eq_generalizedCauchy
    (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) :
    orderedNormalizer (s : ℂ) N (by simpa only [Complex.ofReal_re] using hs) =
      generalizedCauchyEigenvalueNormalizer s N hs / (N.factorial : ℝ) := by
  rw [orderedNormalizer_eq_div]
  congr 1
  let Z := generalizedCauchyEigenvalueNormalizer s N hs
  have hZ : 0 < Z := generalizedCauchyEigenvalueNormalizer_pos s N hs
  have hW (x : Fin N → ℝ) :
      eigenvalueWeight (s : ℂ) N x = Z * generalizedCauchyEigenvalueDensity s N hs x := by
    rw [generalizedCauchyDensity_eq_realWeight_div]
    change _ = Z * (_ / Z)
    field_simp
  simp_rw [hW, integral_const_mul, integral_generalizedCauchyEigenvalueDensity, mul_one]
  rfl

/-- Label averaging of the receiving row measure is the corresponding
actual normalized pseudo-Jacobi law on all real labeled tuples. -/
theorem symmetrize_huaPickrellSignedRowMeasure (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) :
    symmetrizeRowMeasure
      (huaPickrellSignedRowMeasure (s : ℂ) N (by simpa only [Complex.ofReal_re] using hs)) =
        generalizedCauchyEigenvalueMeasure s N hs := by
  let hsc : (-1 / 2 : ℝ) < (s : ℂ).re := by simpa only [Complex.ofReal_re] using hs
  let Z := orderedNormalizer (s : ℂ) N hsc
  let p := fun x => ENNReal.ofReal (eigenvalueWeight (s : ℂ) N x / Z)
  have hm : (huaPickrellSignedRowMeasure (s : ℂ) N hsc).map Subtype.val =
      (volume.restrict (descendingChamber N)).withDensity p :=
    map_val_huaPickrellSignedRowMeasure (s : ℂ) N hsc
  have hp (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : p (x ∘ σ) = p x := by
    simp only [p, eigenvalueWeight_comp_perm]
  rw [symmetrizeRowMeasure_eq_smul_withDensity _ p hp hm, ← withDensity_smul _]
  · unfold generalizedCauchyEigenvalueMeasure
    congr 1
    funext x
    have hF : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    have hG := generalizedCauchyEigenvalueNormalizer_pos s N hs
    simp only [Pi.smul_apply, smul_eq_mul, p]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hF,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hF.le), generalizedCauchyDensity_eq_realWeight_div]
    congr 1
    rw [show Z = generalizedCauchyEigenvalueNormalizer s N hs / (N.factorial : ℝ) from
      realOrderedNormalizer_eq_generalizedCauchy s N hs]
    field_simp
  · exact ((continuous_eigenvalueWeight (s : ℂ) N).div_const Z).measurable.ennreal_ofReal

theorem integrate_symmetric_real_statistic {N : ℕ} (μ : Measure (Row N))
    (f : (Fin N → ℝ) → ℝ) (hf : Measurable f)
    (hperm : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x) :
    (∫ x : Row N, f x.val ∂μ) = ∫ x, f x ∂symmetrizeRowMeasure μ := by
  nth_rw 1 [← map_sortedRow_symmetrizeRowMeasure μ]
  have hfm : Measurable (fun x : Row N => f x.val) := hf.comp measurable_subtype_coe
  rw [integral_map measurable_sortedRow.aemeasurable hfm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  exact hperm (Fin.revPerm.trans (Tuple.sort x)) x

private theorem integral_generalizedCauchyMeasure (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    (f : (Fin N → ℝ) → ℝ) :
    (∫ x, f x ∂generalizedCauchyEigenvalueMeasure s N hs) =
      ∫ x, f x * generalizedCauchyEigenvalueDensity s N hs x := by
  unfold generalizedCauchyEigenvalueMeasure
  have hd : Measurable (generalizedCauchyEigenvalueDensity s N hs) := by
    convert ((continuous_eigenvalueWeight (s : ℂ) N).div_const
      (generalizedCauchyEigenvalueNormalizer s N hs)).measurable using 1
    funext x
    exact generalizedCauchyDensity_eq_realWeight_div s N hs x
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  filter_upwards with x
  simp only [ENNReal.toReal_ofReal (generalizedCauchyEigenvalueDensity_nonneg s N hs x),
    smul_eq_mul, mul_comm]

/-- The exact one-point intensity of the finite signed equilibrium row
law, tested against every bounded measurable real statistic. -/
theorem integral_huaPickrellSignedRow_onePoint
    (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (∫ x : Row N, (∑ i : Fin N, g (x.val i))
      ∂huaPickrellSignedRowMeasure (s : ℂ) N (by simpa only [Complex.ofReal_re] using hs)) =
      ∫ y : ℝ, g y * generalizedCauchyOnePointDensity s N hs y := by
  let f := fun x : Fin N → ℝ => ∑ i : Fin N, g (x i)
  have hf : Measurable f :=
    Finset.measurable_fun_sum _ fun i _ => hg.comp (measurable_pi_apply i)
  have hperm (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : f (x ∘ σ) = f x :=
    Equiv.sum_comp σ (fun i => g (x i))
  calc
    _ = ∫ x, f x ∂symmetrizeRowMeasure
        (huaPickrellSignedRowMeasure (s : ℂ) N (by simpa only [Complex.ofReal_re] using hs)) :=
      integrate_symmetric_real_statistic _ f hf hperm
    _ = _ := by
      rw [symmetrize_huaPickrellSignedRowMeasure, integral_generalizedCauchyMeasure]
      exact integral_statistic_generalizedCauchyEigenvalueDensity_of_bounded s N hs g
        hg.aestronglyMeasurable C (Eventually.of_forall hC)

theorem integral_weighted_feature_det_sq {k : ℕ} (f : Fin k → ℝ → ℝ) (g : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => g x * (f i x * f j x))) :
    (∫ x : Fin k → ℝ, (∏ i, g (x i)) * (Matrix.of (fun i j => f i (x j))).det ^ 2) =
      (k.factorial : ℝ) * (Matrix.of (fun i j => ∫ x, g x * (f i x * f j x))).det := by
  have hprod (i j : Fin k) : Integrable (fun x => f i x * (g x * f j x)) := by
    convert hint i j using 1
    funext x
    ring
  have h := InterlacingDiffusions.integral_andreief volume f (fun i x => g x * f i x) hprod
  change (∫ x : Fin k → ℝ, (Matrix.of (fun i j => f i (x j))).det *
    (Matrix.of (fun i j => g (x j) * f i (x j))).det) = _ at h
  have hdet (x : Fin k → ℝ) :
      (Matrix.of (fun i j => g (x j) * f i (x j))).det =
        (∏ j, g (x j)) * (Matrix.of (fun i j => f i (x j))).det :=
    Matrix.det_mul_row (fun j => g (x j)) (Matrix.of (fun i j => f i (x j)))
  simp_rw [hdet] at h
  have hpoint (x : Fin k → ℝ) :
      (Matrix.of (fun i j => f i (x j))).det *
        ((∏ j, g (x j)) * (Matrix.of (fun i j => f i (x j))).det) =
      (∏ j, g (x j)) * (Matrix.of (fun i j => f i (x j))).det ^ 2 := by ring
  simp_rw [hpoint, mul_left_comm (f _ _) (g _) (f _ _)] at h
  exact h

private theorem integrable_weighted_feature_det_sq {k : ℕ} (f : Fin k → ℝ → ℝ) (g : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => g x * (f i x * f j x))) :
    Integrable (fun x : Fin k → ℝ =>
      (∏ i, g (x i)) * (Matrix.of (fun i j => f i (x j))).det ^ 2) := by
  have hprod (i j : Fin k) : Integrable (fun x => f i x * (g x * f j x)) := by
    convert hint i j using 1
    funext x
    ring
  have h := InterlacingDiffusions.integrable_andreief volume f (fun i x => g x * f i x) hprod
  refine h.congr (Eventually.of_forall fun x => ?_)
  change (Matrix.of (fun i j => f i (x j))).det *
    (Matrix.of (fun i j => g (x j) * f i (x j))).det = _
  rw [show (Matrix.of (fun i j => g (x j) * f i (x j))).det = _ from
    Matrix.det_mul_row (fun j => g (x j)) (Matrix.of (fun i j => f i (x j)))]
  ring

private theorem det_gram_eq_sum_minors {k N : ℕ} (A : Matrix (Fin k) (Fin N) ℝ) :
    (A * A.transpose).det = ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      ((A.transpose * A).submatrix (Subtype.val : t → Fin N) Subtype.val).det := by
  have h := Matrix.det_one_add_mul_comm ((Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)
    (A.transpose.map Polynomial.C)
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul] at h
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff k) h
  have htop : Polynomial.coeff (Matrix.det ((1 : Matrix (Fin k) (Fin k) (Polynomial ℝ)) +
      (Polynomial.X : Polynomial ℝ) • (A * A.transpose).map Polynomial.C)) k =
      (A * A.transpose).det := by
    simpa only [add_comm, Fintype.card_fin, Matrix.map_one _ (map_zero _) (map_one _)] using
      Polynomial.coeff_det_X_add_C_card (A * A.transpose) (1 : Matrix (Fin k) (Fin k) ℝ)
  exact htop.symm.trans (hc.trans (Matrix.coeff_det_one_add_X_smul_eq_sum_minors _ k))

private theorem integrable_finset_prod_bounded {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (t : Finset ι) (f : ι → α → ℝ) (C : ℝ)
    (hf : ∀ i ∈ t, Measurable (f i)) (hC : ∀ i ∈ t, ∀ x, ‖f i x‖ ≤ C) :
    Integrable (fun x => ∏ i ∈ t, f i x) μ := by
  apply Integrable.of_bound (Finset.measurable_fun_prod t hf).aestronglyMeasurable (C ^ t.card)
  refine Eventually.of_forall fun x => ?_
  simp only [Real.norm_eq_abs, Finset.abs_prod]
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => hC i hi x)

theorem eval_det_one_add_X_smul {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) :
    Polynomial.eval t (Matrix.det ((1 : Matrix (Fin k) (Fin k) (Polynomial ℝ)) +
      (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)) = (1 + t • A).det := by
  change Polynomial.evalRingHom t (Matrix.det _) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j
  · simp [h, Matrix.map_apply, Polynomial.evalRingHom]; ring
  · simp [h, Matrix.map_apply, Polynomial.evalRingHom]; ring

private theorem sum_permutation_products {k : ℕ} (a : Fin k → Fin k → ℝ) :
    (∑ σ : Equiv.Perm (Fin k), ∏ i, a i (σ i)) =
      ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((-1 : ℤ) ^ t.card) • (∏ i, ∑ j ∈ (Finset.univ : Finset (Fin k)) \ t, a i j) := by
  classical
  let missing (j : Fin k) := (Finset.univ : Finset (Fin k → Fin k)).filter
    (fun q => j ∉ Set.range q)
  let good := (Finset.univ : Finset (Fin k)).inf (fun j => (missing j)ᶜ)
  have hgood (q : Fin k → Fin k) : q ∈ good ↔ Function.Surjective q := by
    simp [good, missing, Finset.mem_inf, Function.Surjective]
  have hmissing (t : Finset (Fin k)) : t.inf missing =
      Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Fin k)) \ t) := by
    ext q
    simp [missing, Finset.mem_inf, Fintype.mem_piFinset, Set.mem_range]
    aesop
  calc
    _ = ∑ q ∈ good, ∏ i, a i (q i) := by
      apply Finset.sum_bij (fun (σ : Equiv.Perm (Fin k)) _ => (σ : Fin k → Fin k))
      · intro σ _
        exact (hgood _).mpr σ.surjective
      · intro σ _ τ _ h
        exact Equiv.ext fun i => congrFun h i
      · intro q hq
        have hsurj := (hgood q).mp hq
        exact ⟨Equiv.ofBijective q ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩,
          Finset.mem_univ _, rfl⟩
      · intros; rfl
    _ = ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((-1 : ℤ) ^ t.card) • (∑ q ∈ t.inf missing, ∏ i, a i (q i)) :=
      Finset.inclusion_exclusion_sum_inf_compl _ missing _
    _ = _ := by simp_rw [hmissing, Finset.sum_prod_piFinset]

private theorem measurable_tuple_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Measurable (fun x : Fin k → ℝ => x ∘ σ) :=
  Measurable.of_eval (fun i => measurable_pi_apply (σ i))

private theorem integral_prod_by_inclusion_exclusion {k : ℕ} (μ : Measure (Fin k → ℝ))
    [IsFiniteMeasure μ]
    (hμ : ∀ σ : Equiv.Perm (Fin k), μ.map (fun x => x ∘ σ) = μ)
    (f : Fin k → ℝ → ℝ) (hf : ∀ i, Measurable (f i)) (C : ℝ)
    (hC : ∀ i x, ‖f i x‖ ≤ C) :
    (k.factorial : ℝ) * (∫ x : Fin k → ℝ, (∏ i, f i (x i)) ∂μ) =
      ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((-1 : ℤ) ^ t.card) • (∫ x : Fin k → ℝ,
          (∏ i, ∑ j ∈ (Finset.univ : Finset (Fin k)) \ t, f j (x i)) ∂μ) := by
  let permProduct (σ : Equiv.Perm (Fin k)) (x : Fin k → ℝ) := ∏ i, f (σ i) (x i)
  let sumTest (t : Finset (Fin k)) (x : ℝ) := ∑ j ∈ (Finset.univ : Finset (Fin k)) \ t, f j x
  have hPerm (σ : Equiv.Perm (Fin k)) :
      (∫ x, permProduct σ x ∂μ) = ∫ x : Fin k → ℝ, (∏ i, f i (x i)) ∂μ := by
    have hf' : Measurable (fun x : Fin k → ℝ => ∏ i, f i (x i)) :=
      Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    calc
      _ = ∫ x : Fin k → ℝ, (∏ i, f i ((x ∘ σ.symm) i)) ∂μ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        simpa only [permProduct, Function.comp_apply, Equiv.symm_apply_apply] using
          Equiv.prod_comp σ (fun i => f i (x (σ.symm i)))
      _ = _ := by
        rw [← integral_map (measurable_tuple_perm σ.symm).aemeasurable hf'.aestronglyMeasurable,
          hμ σ.symm]
  have hIntPerm (σ : Equiv.Perm (Fin k)) : Integrable (permProduct σ) μ :=
    integrable_finset_prod_bounded μ _ _ C
      (fun i _ => (hf (σ i)).comp (measurable_pi_apply i)) (fun i _ x => hC (σ i) (x i))
  have hsumMeas (t : Finset (Fin k)) : Measurable (sumTest t) :=
    Finset.measurable_fun_sum _ fun j _ => hf j
  have hsumBound (t : Finset (Fin k)) (x : ℝ) :
      ‖sumTest t x‖ ≤ (((Finset.univ : Finset (Fin k)) \ t).card : ℝ) * C := by
    unfold sumTest
    have h : ∑ j ∈ (Finset.univ : Finset (Fin k)) \ t, ‖f j x‖ ≤
        ∑ _j ∈ (Finset.univ : Finset (Fin k)) \ t, C :=
      Finset.sum_le_sum (fun j _ => hC j x)
    exact (norm_sum_le _ _).trans (by simpa only [Finset.sum_const, nsmul_eq_mul] using h)
  have hIntT (t : Finset (Fin k)) : Integrable (fun x : Fin k → ℝ =>
      (((-1 : ℤ) ^ t.card : ℤ) : ℝ) * (∏ i, sumTest t (x i))) μ :=
    (integrable_finset_prod_bounded μ _ _ _
      (fun i _ => (hsumMeas t).comp (measurable_pi_apply i)) (fun i _ x => hsumBound t (x i))).const_mul _
  rw [show (k.factorial : ℝ) * (∫ x : Fin k → ℝ, (∏ i, f i (x i)) ∂μ) =
      ∑ σ : Equiv.Perm (Fin k), ∫ x, permProduct σ x ∂μ from by
      simp [hPerm, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]]
  rw [← integral_finsetSum _ (fun σ _ => hIntPerm σ)]
  change (∫ x : Fin k → ℝ, (∑ σ : Equiv.Perm (Fin k), ∏ i, f (σ i) (x i)) ∂μ) = _
  have hpol (x : Fin k → ℝ) := sum_permutation_products (fun i j => f j (x i))
  simp_rw [hpol, zsmul_eq_mul]
  rw [integral_finsetSum _ (fun t _ => hIntT t)]
  simp_rw [integral_const_mul]
  rfl

private theorem sum_embedding_prod {k N : ℕ} (f : Fin N → ℝ) :
    (∑ e : Fin k ↪ Fin N, ∏ i, f (e i)) =
      (k.factorial : ℝ) * ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ i ∈ t, f i := by
  classical
  let image (e : Fin k ↪ Fin N) := (Finset.univ : Finset (Fin k)).map e
  let T := (Finset.univ : Finset (Fin N)).powersetCard k
  have hMaps : ∀ e ∈ (Finset.univ : Finset (Fin k ↪ Fin N)), image e ∈ T := by
    intro e _
    simp [image, T, Finset.mem_powersetCard]
  rw [← Finset.sum_fiberwise_of_maps_to hMaps, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hprod (e : Fin k ↪ Fin N) (he : e ∈ Finset.univ.filter (fun e => image e = t)) :
      (∏ i, f (e i)) = ∏ i ∈ t, f i := by
    rw [← Finset.prod_map]
    change (∏ i ∈ image e, f i) = _
    rw [(Finset.mem_filter.mp he).2]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hmem (e : Fin k ↪ Fin N) (x : Fin N) : x ∈ image e ↔ ∃ i, e i = x := by
    simp [image, Finset.mem_map]
  let e₀ : Fin k ≃ t :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans (mem_powersetCard.mp ht).2)).symm
  let embed (σ : Equiv.Perm (Fin k)) : Fin k ↪ Fin N := (σ.trans e₀).asEmbedding
  have hval (σ : Equiv.Perm (Fin k)) (i : Fin k) : embed σ i = (e₀ (σ i)).val := rfl
  have hcard : (Finset.univ.filter fun e => image e = t).card = k.factorial := by
    have hPerm : (Finset.univ : Finset (Equiv.Perm (Fin k))).card = k.factorial := by
      simp [Fintype.card_perm]
    rw [← hPerm]
    symm
    apply Finset.card_bij (fun (σ : Equiv.Perm (Fin k)) _ => embed σ)
    · intro σ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext x
      rw [hmem]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e₀ (σ i)).property
      · intro hx
        obtain ⟨i, hi⟩ := (σ.trans e₀).surjective ⟨x, hx⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    · intro σ _ τ _ h
      apply Equiv.ext
      intro i
      exact e₀.injective (Subtype.ext (congrArg (fun e : Fin k ↪ Fin N => e i) h))
    · intro e he
      have hit : image e = t := (Finset.mem_filter.mp he).2
      let into (i : Fin k) : t := ⟨e i, hit ▸ (hmem e (e i)).mpr ⟨i, rfl⟩⟩
      have hinto : Function.Bijective into := by
        constructor
        · intro i j hij
          exact e.injective (congrArg Subtype.val hij)
        · intro x
          obtain ⟨i, hi⟩ := (hmem e x.val).mp (hit.symm ▸ x.property)
          exact ⟨i, Subtype.ext hi⟩
      let σ := (Equiv.ofBijective into hinto).trans e₀.symm
      refine ⟨σ, Finset.mem_univ _, ?_⟩
      apply Function.Embedding.ext
      intro i
      change (e₀ (e₀.symm (into i))).val = e i
      rw [e₀.apply_symm_apply]
  exact_mod_cast hcard

section Projection

variable (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)

/-- The orthonormal pseudo-Jacobi functions in the original eigenvalue scale. -/
def huaPickrellFiniteFeature (i : Fin N) (x : ℝ) : ℝ :=
  (Real.sqrt (generalizedCauchyFiniteNorm s N hs i))⁻¹ *
    (Real.sqrt (cauchyWeight (s + (N : ℝ)) x) *
      (generalizedCauchyFinitePolynomial s N hs i).eval x)

/-- The rank `N` real Hua–Pickrell projection kernel of Borodin–Olshanski. -/
def huaPickrellFiniteKernel (x y : ℝ) : ℝ :=
  ∑ i : Fin N, huaPickrellFiniteFeature s N hs i x * huaPickrellFiniteFeature s N hs i y

private theorem huaPickrellFiniteFeature_mul (i j : Fin N) (x : ℝ) :
    huaPickrellFiniteFeature s N hs i x * huaPickrellFiniteFeature s N hs j x =
      ((Real.sqrt (generalizedCauchyFiniteNorm s N hs i))⁻¹ *
        (Real.sqrt (generalizedCauchyFiniteNorm s N hs j))⁻¹) *
      ((generalizedCauchyFinitePolynomial s N hs i).eval x *
        (generalizedCauchyFinitePolynomial s N hs j).eval x * cauchyWeight (s + (N : ℝ)) x) := by
  calc
    _ = ((Real.sqrt (generalizedCauchyFiniteNorm s N hs i))⁻¹ *
        (Real.sqrt (generalizedCauchyFiniteNorm s N hs j))⁻¹) *
      ((generalizedCauchyFinitePolynomial s N hs i).eval x *
        (generalizedCauchyFinitePolynomial s N hs j).eval x *
          Real.sqrt (cauchyWeight (s + (N : ℝ)) x) ^ 2) := by
        unfold huaPickrellFiniteFeature
        ring
    _ = _ := by rw [Real.sq_sqrt (cauchyWeight_pos _ _).le]

theorem integrable_huaPickrellFiniteFeature_mul (i j : Fin N) :
    Integrable (fun x =>
      huaPickrellFiniteFeature s N hs i x * huaPickrellFiniteFeature s N hs j x) := by
  simp_rw [huaPickrellFiniteFeature_mul]
  exact (integrable_generalizedCauchyFinite_pair s N hs i j).const_mul _

theorem integral_huaPickrellFiniteFeature_mul (i j : Fin N) :
    (∫ x, huaPickrellFiniteFeature s N hs i x * huaPickrellFiniteFeature s N hs j x) =
      if i = j then 1 else 0 := by
  simp_rw [huaPickrellFiniteFeature_mul, integral_const_mul,
    integral_generalizedCauchyFinite_pair s N hs i j]
  split_ifs with h
  · subst j
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (generalizedCauchyFiniteNorm_pos s N hs i).le,
      inv_mul_cancel₀ (generalizedCauchyFiniteNorm_pos s N hs i).ne']
  · exact mul_zero _

theorem huaPickrellFiniteKernel_diagonal (x : ℝ) :
    huaPickrellFiniteKernel s N hs x x = generalizedCauchyOnePointDensity s N hs x := by
  simp only [huaPickrellFiniteKernel, generalizedCauchyOnePointDensity,
    generalizedCauchyKernelPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [huaPickrellFiniteFeature_mul, ← mul_inv, ← pow_two,
    Real.sq_sqrt (generalizedCauchyFiniteNorm_pos s N hs i).le]
  ring

private theorem continuous_huaPickrellFiniteFeature (i : Fin N) :
    Continuous (huaPickrellFiniteFeature s N hs i) := by
  have hw : Continuous (fun x : ℝ => cauchyWeight (s + (N : ℝ)) x) :=
    ((continuous_const.add (continuous_id.pow 2) : Continuous (fun x : ℝ => 1 + x ^ 2))).rpow_const
      (fun x => Or.inl (show 1 + x ^ 2 ≠ 0 by positivity))
  exact continuous_const.mul
    (hw.sqrt.mul (generalizedCauchyFinitePolynomial s N hs i).continuous)

theorem continuous_huaPickrellFiniteKernel :
    Continuous (fun p : ℝ × ℝ => huaPickrellFiniteKernel s N hs p.1 p.2) := by
  unfold huaPickrellFiniteKernel
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_huaPickrellFiniteFeature s N hs i).comp continuous_fst).mul
      ((continuous_huaPickrellFiniteFeature s N hs i).comp continuous_snd)

/-- The real projection kernel is symmetric. -/
theorem huaPickrellFiniteKernel_comm (x y : ℝ) :
    huaPickrellFiniteKernel s N hs x y = huaPickrellFiniteKernel s N hs y x := by
  unfold huaPickrellFiniteKernel
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem huaPickrellFiniteKernel_comp_expansion (a b x : ℝ) :
    huaPickrellFiniteKernel s N hs a x * huaPickrellFiniteKernel s N hs x b =
      ∑ i : Fin N, ∑ j : Fin N,
        (huaPickrellFiniteFeature s N hs i a * huaPickrellFiniteFeature s N hs j b) *
        (huaPickrellFiniteFeature s N hs i x * huaPickrellFiniteFeature s N hs j x) := by
  unfold huaPickrellFiniteKernel
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem integrable_huaPickrellFiniteKernel_comp (a b : ℝ) :
    Integrable (fun x => huaPickrellFiniteKernel s N hs a x *
      huaPickrellFiniteKernel s N hs x b) := by
  simp_rw [huaPickrellFiniteKernel_comp_expansion s N hs a b]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (integrable_huaPickrellFiniteFeature_mul s N hs i j).const_mul _

/-- The kernel reproduces itself under composition against Lebesgue measure. -/
theorem integral_huaPickrellFiniteKernel_comp (a b : ℝ) :
    (∫ x, huaPickrellFiniteKernel s N hs a x * huaPickrellFiniteKernel s N hs x b) =
      huaPickrellFiniteKernel s N hs a b := by
  simp_rw [huaPickrellFiniteKernel_comp_expansion s N hs a b]
  have hint (i j : Fin N) : Integrable (fun x =>
      (huaPickrellFiniteFeature s N hs i a * huaPickrellFiniteFeature s N hs j b) *
      (huaPickrellFiniteFeature s N hs i x * huaPickrellFiniteFeature s N hs j x)) :=
    (integrable_huaPickrellFiniteFeature_mul s N hs i j).const_mul _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hint _ j), integral_const_mul,
    integral_huaPickrellFiniteFeature_mul, mul_ite, mul_zero, mul_one]
  unfold huaPickrellFiniteKernel
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem integrable_huaPickrellFiniteKernel_sq (x : ℝ) :
    Integrable (fun y => huaPickrellFiniteKernel s N hs x y ^ 2) := by
  convert integrable_huaPickrellFiniteKernel_comp s N hs x x using 1
  funext y
  rw [pow_two, huaPickrellFiniteKernel_comm s N hs y x]

theorem integral_huaPickrellFiniteKernel_sq (x : ℝ) :
    (∫ y, huaPickrellFiniteKernel s N hs x y ^ 2) = huaPickrellFiniteKernel s N hs x x := by
  simp_rw [pow_two]
  convert integral_huaPickrellFiniteKernel_comp s N hs x x using 2
  funext y
  rw [huaPickrellFiniteKernel_comm s N hs y x]

theorem generalizedCauchyEigenvalueDensity_eq_feature_det (x : Fin N → ℝ) :
    generalizedCauchyEigenvalueDensity s N hs x =
      (Matrix.of (fun i j => huaPickrellFiniteFeature s N hs i (x j))).det ^ 2 /
        (N.factorial : ℝ) := by
  let P : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of (fun i j => (generalizedCauchyFinitePolynomial s N hs i).eval (x j))
  let w := fun j : Fin N => Real.sqrt (cauchyWeight (s + (N : ℝ)) (x j))
  let h := fun i : Fin N => (Real.sqrt (generalizedCauchyFiniteNorm s N hs i))⁻¹
  have hdet : (Matrix.of (fun i j => huaPickrellFiniteFeature s N hs i (x j))).det =
      (∏ i, h i) * ((∏ j, w j) * P.det) := by
    change (Matrix.of (fun i j => h i *
      (Matrix.of (fun k l => w l * P k l)) i j)).det = _
    rw [Matrix.det_mul_column, Matrix.det_mul_row]
  rw [generalizedCauchyEigenvalueDensity_eq_det, hdet]
  change P.det ^ 2 * (∏ i, cauchyWeight (s + (N : ℝ)) (x i)) /
    ((N.factorial : ℝ) * ∏ i, generalizedCauchyFiniteNorm s N hs i) = _
  rw [mul_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  simp only [w, h, inv_pow, Real.sq_sqrt (cauchyWeight_pos _ _).le,
    Real.sq_sqrt (generalizedCauchyFiniteNorm_pos s N hs _).le, Finset.prod_inv_distrib]
  rw [div_mul_eq_div_div_swap, div_eq_inv_mul (P.det ^ 2 * ∏ i, cauchyWeight (s + ↑N) (x i))]
  ring

def huaPickrellFeatureGram (g : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun i j => ∫ x, g x *
    (huaPickrellFiniteFeature s N hs i x * huaPickrellFiniteFeature s N hs j x))

theorem integral_prod_generalizedCauchyEigenvalueMeasure (g : ℝ → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (∫ x : Fin N → ℝ, (∏ i, g (x i)) ∂generalizedCauchyEigenvalueMeasure s N hs) =
      (huaPickrellFeatureGram s N hs g).det := by
  rw [integral_generalizedCauchyMeasure]
  simp_rw [generalizedCauchyEigenvalueDensity_eq_feature_det, ← mul_div_assoc]
  rw [integral_div, integral_weighted_feature_det_sq]
  · exact mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.factorial_pos N).ne')
  · intro i j
    exact (integrable_huaPickrellFiniteFeature_mul s N hs i j).bdd_mul
      hg.aestronglyMeasurable (Eventually.of_forall hC)

private theorem huaPickrellFeatureGram_one_add_mul (g : ℝ → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (t : ℝ) :
    huaPickrellFeatureGram s N hs (fun x => 1 + t * g x) =
      1 + t • huaPickrellFeatureGram s N hs g := by
  ext i j
  have hbase := integrable_huaPickrellFiniteFeature_mul s N hs i j
  have hmarked := hbase.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hC)
  have hpoint (x : ℝ) : (1 + t * g x) *
      (huaPickrellFiniteFeature s N hs i x * huaPickrellFiniteFeature s N hs j x) =
      huaPickrellFiniteFeature s N hs i x * huaPickrellFiniteFeature s N hs j x +
        t * (g x * (huaPickrellFiniteFeature s N hs i x * huaPickrellFiniteFeature s N hs j x)) := by
    ring
  simp only [huaPickrellFeatureGram, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp_rw [hpoint]
  rw [integral_add hbase (hmarked.const_mul t), integral_const_mul,
    integral_huaPickrellFiniteFeature_mul]

private theorem integral_prod_one_add_generalizedCauchyEigenvalueMeasure (g : ℝ → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (t : ℝ) :
    (∫ x : Fin N → ℝ, (∏ i, (1 + t * g (x i))) ∂generalizedCauchyEigenvalueMeasure s N hs) =
      (1 + t • huaPickrellFeatureGram s N hs g).det := by
  calc
    _ = (huaPickrellFeatureGram s N hs (fun x => 1 + t * g x)).det :=
      integral_prod_generalizedCauchyEigenvalueMeasure s N hs (fun x => 1 + t * g x)
        (by fun_prop) (1 + ‖t‖ * C) (fun x => by
          calc
            _ ≤ ‖(1 : ℝ)‖ + ‖t * g x‖ := norm_add_le _ _
            _ ≤ _ := by rw [norm_one, norm_mul]; gcongr; exact hC x)
    _ = _ := by rw [huaPickrellFeatureGram_one_add_mul s N hs g hg C hC t]

private theorem integral_subset_products_generalizedCauchyEigenvalueMeasure
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (k : ℕ) :
    (∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      ∫ x : Fin N → ℝ, (∏ i ∈ t, g (x i)) ∂generalizedCauchyEigenvalueMeasure s N hs) =
      ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        ((huaPickrellFeatureGram s N hs g).submatrix (Subtype.val : t → Fin N) Subtype.val).det := by
  let μ := generalizedCauchyEigenvalueMeasure s N hs
  let p : Polynomial ℝ := ∑ t ∈ (Finset.univ : Finset (Fin N)).powerset,
    Polynomial.monomial t.card (∫ x : Fin N → ℝ, (∏ i ∈ t, g (x i)) ∂μ)
  have hp : p = Matrix.det ((1 : Matrix (Fin N) (Fin N) (Polynomial ℝ)) +
      (Polynomial.X : Polynomial ℝ) • (huaPickrellFeatureGram s N hs g).map Polynomial.C) := by
    apply Polynomial.funext
    intro z
    rw [eval_det_one_add_X_smul, ← integral_prod_one_add_generalizedCauchyEigenvalueMeasure s N hs g hg C hC]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    have hprod (x : Fin N → ℝ) : (∏ i, (1 + z * g (x i))) =
        ∑ t ∈ (Finset.univ : Finset (Fin N)).powerset, (∏ i ∈ t, g (x i)) * z ^ t.card := by
      calc
        _ = ∏ i : Fin N, (z * g (x i) + 1) := by
          apply Finset.prod_congr rfl
          intro i _
          exact add_comm _ _
        _ = _ := by
          rw [Finset.prod_add]
          simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
          apply Finset.sum_congr rfl
          intro t _
          exact mul_comm _ _
    have hi (t : Finset (Fin N)) :
        Integrable (fun x : Fin N → ℝ => ∏ i ∈ t, g (x i)) μ :=
      integrable_finset_prod_bounded μ t _ C (fun i _ => hg.comp (measurable_pi_apply i))
        (fun i _ x => hC (x i))
    simp_rw [hprod]
    rw [integral_finsetSum _ (fun t _ => (hi t).mul_const _)]
    simp_rw [integral_mul_const]
  have hc := congrArg (fun r : Polynomial ℝ => r.coeff k) hp
  change p.coeff k = _ at hc
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors] at hc
  rw [← hc]
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [← Finset.sum_filter]
  congr 1
  ext t
  simp [Finset.mem_powersetCard]

private def huaPickrellFeatureMatrix {k : ℕ} (y : Fin k → ℝ) : Matrix (Fin k) (Fin N) ℝ :=
  Matrix.of (fun i j => huaPickrellFiniteFeature s N hs j (y i))

/-- The factorial correlation density at rank `k`, with coordinates in the original scale. -/
def huaPickrellFiniteCorrelationDensity {k : ℕ} (y : Fin k → ℝ) : ℝ :=
  (Matrix.of (fun i j => huaPickrellFiniteKernel s N hs (y i) (y j))).det

private theorem huaPickrellFiniteCorrelationDensity_eq_sum_minors {k : ℕ} (y : Fin k → ℝ) :
    huaPickrellFiniteCorrelationDensity s N hs y =
      ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        (Matrix.submatrix
          ((huaPickrellFeatureMatrix s N hs y).transpose * huaPickrellFeatureMatrix s N hs y)
          (Subtype.val : t → Fin N) Subtype.val).det :=
  det_gram_eq_sum_minors (huaPickrellFeatureMatrix s N hs y)

private theorem huaPickrellFeatureMatrix_minor_eq_sq {k : ℕ} {t : Finset (Fin N)}
    (e : Fin k ≃ t) (y : Fin k → ℝ) :
    (Matrix.submatrix
      ((huaPickrellFeatureMatrix s N hs y).transpose * huaPickrellFeatureMatrix s N hs y)
      (Subtype.val : t → Fin N) Subtype.val).det =
      (Matrix.of (fun i j => huaPickrellFiniteFeature s N hs (e i).val (y j))).det ^ 2 := by
  let A := huaPickrellFeatureMatrix s N hs y
  let F : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of (fun i j => huaPickrellFiniteFeature s N hs (e i).val (y j))
  calc
    _ = (((A.transpose * A).submatrix Subtype.val Subtype.val).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e _).symm
    _ = (F * F.transpose).det := rfl
    _ = _ := by rw [Matrix.det_mul, Matrix.det_transpose, pow_two]

theorem continuous_huaPickrellFiniteCorrelationDensity (k : ℕ) :
    Continuous (huaPickrellFiniteCorrelationDensity s N hs : (Fin k → ℝ) → ℝ) := by
  have h : Continuous (fun y : Fin k → ℝ =>
      Matrix.of (fun i j : Fin k => huaPickrellFiniteKernel s N hs (y i) (y j))) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun y : Fin k → ℝ => huaPickrellFiniteKernel s N hs (y i) (y j))
    have hi : Continuous (fun y : Fin k → ℝ => y i) := continuous_apply i
    have hj : Continuous (fun y : Fin k → ℝ => y j) := continuous_apply j
    have hij : Continuous (fun y : Fin k → ℝ => (y i, y j)) := hi.prodMk hj
    change Continuous ((fun p : ℝ × ℝ => huaPickrellFiniteKernel s N hs p.1 p.2) ∘
      (fun y : Fin k → ℝ => (y i, y j)))
    exact (continuous_huaPickrellFiniteKernel s N hs).comp hij
  exact h.matrix_det

/-- The factorial density is nonnegative, since its determinant is a sum of squared minors. -/
theorem huaPickrellFiniteCorrelationDensity_nonneg {k : ℕ} (y : Fin k → ℝ) :
    0 ≤ huaPickrellFiniteCorrelationDensity s N hs y := by
  rw [huaPickrellFiniteCorrelationDensity_eq_sum_minors]
  apply Finset.sum_nonneg
  intro t ht
  let e : Fin k ≃ t :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans (mem_powersetCard.mp ht).2)).symm
  rw [huaPickrellFeatureMatrix_minor_eq_sq s N hs e]
  exact sq_nonneg _

private theorem integral_huaPickrellFiniteCorrelationDensity_mul_prod {k : ℕ}
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (∫ y : Fin k → ℝ, (∏ i, g (y i)) * huaPickrellFiniteCorrelationDensity s N hs y) =
      (k.factorial : ℝ) * ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        ((huaPickrellFeatureGram s N hs g).submatrix (Subtype.val : t → Fin N) Subtype.val).det := by
  let T := (Finset.univ : Finset (Fin N)).powersetCard k
  let e (t : Finset (Fin N)) (ht : t ∈ T) : Fin k ≃ t :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans (mem_powersetCard.mp ht).2)).symm
  have hInt (t : Finset (Fin N)) (ht : t ∈ T) : Integrable (fun y : Fin k → ℝ =>
      (∏ i, g (y i)) *
        (Matrix.submatrix
          ((huaPickrellFeatureMatrix s N hs y).transpose * huaPickrellFeatureMatrix s N hs y)
          (Subtype.val : t → Fin N) Subtype.val).det) := by
    simp_rw [huaPickrellFeatureMatrix_minor_eq_sq s N hs (e t ht)]
    apply integrable_weighted_feature_det_sq
    intro i j
    exact (integrable_huaPickrellFiniteFeature_mul s N hs (e t ht i).val (e t ht j).val).bdd_mul
      hg.aestronglyMeasurable (Eventually.of_forall hC)
  simp_rw [huaPickrellFiniteCorrelationDensity_eq_sum_minors, Finset.mul_sum]
  rw [integral_finsetSum _ hInt]
  apply Finset.sum_congr rfl
  intro t ht
  simp_rw [huaPickrellFeatureMatrix_minor_eq_sq s N hs (e t ht)]
  rw [integral_weighted_feature_det_sq]
  · congr 1
    exact Matrix.det_submatrix_equiv_self (e t ht)
      ((huaPickrellFeatureGram s N hs g).submatrix Subtype.val Subtype.val)
  · intro i j
    exact (integrable_huaPickrellFiniteFeature_mul s N hs (e t ht i).val (e t ht j).val).bdd_mul
      hg.aestronglyMeasurable (Eventually.of_forall hC)

/-- The finite factorial correlation identity, tested against every bounded measurable product
of one real function. The left sum runs over unordered subsets, so the factor `k!` gives
ordered factorial intensity. The statement includes ranks above the particle count. -/
theorem integral_huaPickrellSignedRow_factorial
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (k : ℕ) :
    ((k.factorial : ℝ) * ∫ x : Row N,
      (∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ i ∈ t, g (x.val i))
      ∂huaPickrellSignedRowMeasure (s : ℂ) N (by simpa only [Complex.ofReal_re] using hs)) =
      ∫ y : Fin k → ℝ, (∏ i, g (y i)) * huaPickrellFiniteCorrelationDensity s N hs y := by
  let T := (Finset.univ : Finset (Fin N)).powersetCard k
  let μ := huaPickrellSignedRowMeasure (s : ℂ) N (by simpa only [Complex.ofReal_re] using hs)
  let f := fun x : Fin N → ℝ => ∑ t ∈ T, ∏ i ∈ t, g (x i)
  have hf : Measurable f :=
    Finset.measurable_fun_sum _ fun t _ =>
      Finset.measurable_fun_prod _ fun i _ => hg.comp (measurable_pi_apply i)
  have hperm (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : f (x ∘ σ) = f x := by
    have hmap : T.map (Finset.mapEmbedding σ.toEmbedding).toEmbedding = T := by
      unfold T
      rw [← Finset.powersetCard_map, Finset.map_univ_equiv]
    calc
      _ = ∑ t ∈ T.map (Finset.mapEmbedding σ.toEmbedding).toEmbedding, ∏ i ∈ t, g (x i) := by
        rw [Finset.sum_map]
        unfold f
        apply Finset.sum_congr rfl
        intro t _
        exact (Finset.prod_map t σ.toEmbedding (fun i => g (x i))).symm
      _ = _ := by rw [hmap]
  have hInt (t : Finset (Fin N)) : Integrable (fun x : Fin N → ℝ => ∏ i ∈ t, g (x i))
      (generalizedCauchyEigenvalueMeasure s N hs) :=
    integrable_finset_prod_bounded _ t _ C (fun i _ => hg.comp (measurable_pi_apply i))
      (fun i _ x => hC (x i))
  change (k.factorial : ℝ) * (∫ x : Row N, f x.val ∂μ) = _
  rw [integrate_symmetric_real_statistic μ f hf hperm,
    show symmetrizeRowMeasure μ = generalizedCauchyEigenvalueMeasure s N hs from
      symmetrize_huaPickrellSignedRowMeasure s N hs, integral_huaPickrellFiniteCorrelationDensity_mul_prod s N hs g hg C hC]
  unfold f T
  rw [integral_finsetSum _ (fun t _ => hInt t),
    integral_subset_products_generalizedCauchyEigenvalueMeasure s N hs g hg C hC]

theorem integrable_huaPickrellFiniteCorrelationDensity (k : ℕ) :
    Integrable (huaPickrellFiniteCorrelationDensity s N hs : (Fin k → ℝ) → ℝ) := by
  change Integrable (fun y : Fin k → ℝ => huaPickrellFiniteCorrelationDensity s N hs y)
  simp_rw [huaPickrellFiniteCorrelationDensity_eq_sum_minors]
  apply integrable_finsetSum
  intro t ht
  let e : Fin k ≃ t :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans (mem_powersetCard.mp ht).2)).symm
  simp_rw [huaPickrellFeatureMatrix_minor_eq_sq s N hs e]
  simpa only [Finset.prod_const_one, one_mul] using
    integrable_weighted_feature_det_sq
      (fun i => huaPickrellFiniteFeature s N hs (e i).val) (fun _ => 1)
      (fun i j => by simpa only [one_mul] using
        integrable_huaPickrellFiniteFeature_mul s N hs (e i).val (e j).val)

private theorem huaPickrellFiniteCorrelationDensity_perm {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (x : Fin k → ℝ) :
    huaPickrellFiniteCorrelationDensity s N hs (x ∘ σ) =
      huaPickrellFiniteCorrelationDensity s N hs x :=
  Matrix.det_submatrix_equiv_self σ
    (Matrix.of (fun i j => huaPickrellFiniteKernel s N hs (x i) (x j)))

/-- The ordered factorial measure of the finite signed equilibrium row. The sum ranges over
injective labelings, which use each coordinate label at most once. -/
def huaPickrellFiniteFactorialMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  ∑ e : Fin k ↪ Fin N,
    (huaPickrellSignedRowMeasure (s : ℂ) N (by simpa only [Complex.ofReal_re] using hs)).map
      (fun x : Row N => fun i => x.val (e i))

private theorem measurable_row_tuple {k : ℕ} (e : Fin k ↪ Fin N) :
    Measurable (fun x : Row N => fun i => x.val (e i)) :=
  Measurable.of_eval (fun i => (measurable_pi_apply (e i)).comp measurable_subtype_coe)

instance huaPickrellFiniteFactorialMeasure_isFinite (k : ℕ) :
    IsFiniteMeasure (huaPickrellFiniteFactorialMeasure s N hs k) where
  measure_univ_lt_top := by
    rw [huaPickrellFiniteFactorialMeasure, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top _ _

private def huaPickrellFiniteDeterminantMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  volume.withDensity (fun y => ENNReal.ofReal (huaPickrellFiniteCorrelationDensity s N hs y))

private instance huaPickrellFiniteDeterminantMeasure_isFinite (k : ℕ) :
    IsFiniteMeasure (huaPickrellFiniteDeterminantMeasure s N hs k) where
  measure_univ_lt_top := by
    rw [huaPickrellFiniteDeterminantMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_huaPickrellFiniteCorrelationDensity s N hs k)
        (Eventually.of_forall (huaPickrellFiniteCorrelationDensity_nonneg s N hs))]
    exact ENNReal.ofReal_lt_top

private theorem map_huaPickrellFiniteFactorialMeasure_perm (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (huaPickrellFiniteFactorialMeasure s N hs k).map (fun x => x ∘ σ) =
      huaPickrellFiniteFactorialMeasure s N hs k := by
  rw [huaPickrellFiniteFactorialMeasure, Measure.map_finset_sum
    (measurable_tuple_perm σ).aemeasurable]
  let e : (Fin k ↪ Fin N) ≃ (Fin k ↪ Fin N) :=
    Equiv.embeddingCongr σ.symm (Equiv.refl (Fin N))
  apply Fintype.sum_equiv e
  intro f
  rw [Measure.map_map (measurable_tuple_perm σ) (measurable_row_tuple N f)]
  rfl

private theorem map_huaPickrellFiniteDeterminantMeasure_perm (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (huaPickrellFiniteDeterminantMeasure s N hs k).map (fun x => x ∘ σ) =
      huaPickrellFiniteDeterminantMeasure s N hs k := by
  let d (x : Fin k → ℝ) := ENNReal.ofReal (huaPickrellFiniteCorrelationDensity s N hs x)
  have hd : Measurable d := (continuous_huaPickrellFiniteCorrelationDensity s N hs k).measurable.ennreal_ofReal
  have hVol : MeasurePreserving (fun x : Fin k → ℝ => x ∘ σ) volume volume := by
    convert volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) σ.symm using 1
    funext x i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  ext t ht
  rw [Measure.map_apply (measurable_tuple_perm σ) ht, huaPickrellFiniteDeterminantMeasure,
    withDensity_apply _ ht, withDensity_apply _ (ht.preimage (measurable_tuple_perm σ))]
  change (∫⁻ x in (fun x : Fin k → ℝ => x ∘ σ) ⁻¹' t, d x) = ∫⁻ x in t, d x
  rw [← lintegral_indicator (ht.preimage (measurable_tuple_perm σ)), ← lintegral_indicator ht]
  calc
    _ = ∫⁻ x : Fin k → ℝ, t.indicator d (x ∘ σ) := by
      apply lintegral_congr
      intro x
      by_cases hx : x ∘ σ ∈ t
      · simp [hx, d, huaPickrellFiniteCorrelationDensity_perm s N hs σ]
      · simp [hx]
    _ = _ := hVol.lintegral_comp (hd.indicator ht)

private theorem integral_huaPickrellFiniteDeterminantMeasure (k : ℕ) (F : (Fin k → ℝ) → ℝ) :
    (∫ y, F y ∂huaPickrellFiniteDeterminantMeasure s N hs k) =
      ∫ y, F y * huaPickrellFiniteCorrelationDensity s N hs y := by
  rw [huaPickrellFiniteDeterminantMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_huaPickrellFiniteCorrelationDensity s N hs k).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change (ENNReal.ofReal (huaPickrellFiniteCorrelationDensity s N hs y)).toReal • F y = _
  rw [ENNReal.toReal_ofReal (huaPickrellFiniteCorrelationDensity_nonneg s N hs y),
    smul_eq_mul, mul_comm]

private theorem integral_huaPickrellFiniteFactorialMeasure_product (k : ℕ)
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (∫ y : Fin k → ℝ, (∏ i, g (y i)) ∂huaPickrellFiniteFactorialMeasure s N hs k) =
      ∫ y : Fin k → ℝ, (∏ i, g (y i)) ∂huaPickrellFiniteDeterminantMeasure s N hs k := by
  let μ := huaPickrellSignedRowMeasure (s : ℂ) N (by simpa only [Complex.ofReal_re] using hs)
  let f := fun y : Fin k → ℝ => ∏ i, g (y i)
  have hf : Measurable f := Finset.measurable_fun_prod _ fun i _ => hg.comp (measurable_pi_apply i)
  have hInt (e : Fin k ↪ Fin N) : Integrable f (μ.map (fun x : Row N => fun i => x.val (e i))) :=
    integrable_finset_prod_bounded _ _ _ C (fun i _ => hg.comp (measurable_pi_apply i))
      (fun i _ y => hC (y i))
  have hInt' (e : Fin k ↪ Fin N) : Integrable (fun x : Row N => ∏ i, g (x.val (e i))) μ :=
    integrable_finset_prod_bounded _ _ _ C
      (fun i _ => hg.comp ((measurable_pi_apply (e i)).comp measurable_subtype_coe))
      (fun i _ x => hC (x.val (e i)))
  change (∫ y, f y ∂huaPickrellFiniteFactorialMeasure s N hs k) = _
  rw [huaPickrellFiniteFactorialMeasure, integral_finsetSum_measure (fun e _ => hInt e)]
  simp_rw [integral_map (measurable_row_tuple N _).aemeasurable hf.aestronglyMeasurable]
  unfold f
  rw [← integral_finsetSum _ (fun e _ => hInt' e)]
  have hprod (x : Row N) : (∑ e : Fin k ↪ Fin N, ∏ i, g (x.val (e i))) =
      (k.factorial : ℝ) * ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        ∏ i ∈ t, g (x.val i) := sum_embedding_prod (fun i => g (x.val i))
  simp_rw [hprod, integral_const_mul]
  rw [integral_huaPickrellFiniteDeterminantMeasure]
  exact integral_huaPickrellSignedRow_factorial s N hs g hg C hC k

/-- The finite real Hua–Pickrell row has the determinantal factorial measures of
Borodin–Olshanski. This is a measure identity on the full labeled tuple space. -/
theorem huaPickrellFiniteFactorialMeasure_eq_withDensity (k : ℕ) :
    huaPickrellFiniteFactorialMeasure s N hs k =
      volume.withDensity (fun y => ENNReal.ofReal (huaPickrellFiniteCorrelationDensity s N hs y)) := by
  let μ := huaPickrellFiniteFactorialMeasure s N hs k
  let ν := huaPickrellFiniteDeterminantMeasure s N hs k
  change μ = ν
  have hFactorial : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hprod (f : Fin k → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
      (C : ℝ) (hC : ∀ i x, ‖f i x‖ ≤ C) :
      (∫ y : Fin k → ℝ, (∏ i, f i (y i)) ∂μ) = ∫ y : Fin k → ℝ, (∏ i, f i (y i)) ∂ν := by
    apply mul_left_cancel₀ hFactorial
    rw [integral_prod_by_inclusion_exclusion μ (map_huaPickrellFiniteFactorialMeasure_perm s N hs k)
        f hf C hC,
      integral_prod_by_inclusion_exclusion ν (map_huaPickrellFiniteDeterminantMeasure_perm s N hs k)
        f hf C hC]
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    let g (x : ℝ) := ∑ j ∈ (Finset.univ : Finset (Fin k)) \ t, f j x
    have hg : Measurable g := Finset.measurable_fun_sum _ fun i _ => hf i
    have hBound (x : ℝ) : ‖g x‖ ≤ (((Finset.univ : Finset (Fin k)) \ t).card : ℝ) * C := by
      unfold g
      have h : ∑ j ∈ (Finset.univ : Finset (Fin k)) \ t, ‖f j x‖ ≤
          ∑ _j ∈ (Finset.univ : Finset (Fin k)) \ t, C :=
        Finset.sum_le_sum (fun j _ => hC j x)
      exact (norm_sum_le _ _).trans (by simpa only [Finset.sum_const, nsmul_eq_mul] using h)
    exact integral_huaPickrellFiniteFactorialMeasure_product s N hs k g hg _ hBound
  have hRect (t : Fin k → Set ℝ) (ht : ∀ i, MeasurableSet (t i)) :
      μ (Set.univ.pi t) = ν (Set.univ.pi t) := by
    let f (i : Fin k) : ℝ → ℝ := (t i).indicator 1
    have hf (i : Fin k) : Measurable (f i) := measurable_const.indicator (ht i)
    have hb (i : Fin k) (x : ℝ) : ‖f i x‖ ≤ 1 := by
      by_cases hx : x ∈ t i <;> simp [f, hx]
    have h := hprod f hf 1 hb
    have hPoint (x : Fin k → ℝ) : (∏ i, f i (x i)) = (Set.univ.pi t).indicator 1 x := by
      simpa only [Finset.coe_univ] using
        (Set.indicator_pi_one_apply (Finset.univ : Finset (Fin k)) t x).symm
    have hMeas : MeasurableSet (Set.univ.pi t) :=
      (measurableSet_pi Set.countable_univ).mpr (Or.inl fun i _ => ht i)
    simp_rw [hPoint, integral_indicator_one hMeas] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp h
  let rectangles := Set.univ.pi '' Set.univ.pi (fun _ : Fin k => { t : Set ℝ | MeasurableSet t })
  refine ext_of_generate_finite rectangles generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact hRect t fun i => ht i (Set.mem_univ i)
  · simpa only [Set.pi_univ] using hRect (fun _ => Set.univ) (fun _ => MeasurableSet.univ)

/-- The exact factorial moment identity for every nonnegative measurable tuple test. -/
theorem lintegral_huaPickrellSignedRow_factorial_tuple (k : ℕ)
    (F : (Fin k → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : Row N, (∑ e : Fin k ↪ Fin N, F (fun i => x.val (e i)))
      ∂huaPickrellSignedRowMeasure (s : ℂ) N (by simpa only [Complex.ofReal_re] using hs)) =
      ∫⁻ y : Fin k → ℝ, F y * ENNReal.ofReal (huaPickrellFiniteCorrelationDensity s N hs y) := by
  let μ := huaPickrellSignedRowMeasure (s : ℂ) N (by simpa only [Complex.ofReal_re] using hs)
  let f (e : Fin k ↪ Fin N) (x : Row N) := F (fun i => x.val (e i))
  have hf (e : Fin k ↪ Fin N) : Measurable (f e) := hF.comp (measurable_row_tuple N e)
  change (∫⁻ x : Row N, (∑ e, f e x) ∂μ) = _
  calc
    _ = ∫⁻ y, F y ∂huaPickrellFiniteFactorialMeasure s N hs k := by
      rw [huaPickrellFiniteFactorialMeasure, lintegral_finsetSum_measure,
        lintegral_finsetSum _ (fun e _ => hf e)]
      apply Finset.sum_congr rfl
      intro e _
      symm
      exact lintegral_map hF (measurable_row_tuple N e)
    _ = _ := by
      rw [huaPickrellFiniteFactorialMeasure_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _
        (continuous_huaPickrellFiniteCorrelationDensity s N hs k).measurable.ennreal_ofReal hF]
      apply lintegral_congr
      intro y
      exact mul_comm _ _

/-- The same factorial identity for bounded measurable signed tuple tests. -/
theorem integral_huaPickrellSignedRow_factorial_tuple (k : ℕ)
    (F : (Fin k → ℝ) → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    (∫ x : Row N, (∑ e : Fin k ↪ Fin N, F (fun i => x.val (e i)))
      ∂huaPickrellSignedRowMeasure (s : ℂ) N (by simpa only [Complex.ofReal_re] using hs)) =
      ∫ y : Fin k → ℝ, F y * huaPickrellFiniteCorrelationDensity s N hs y := by
  let μ := huaPickrellSignedRowMeasure (s : ℂ) N (by simpa only [Complex.ofReal_re] using hs)
  let f (e : Fin k ↪ Fin N) (x : Row N) := F (fun i => x.val (e i))
  have hf (e : Fin k ↪ Fin N) : Measurable (f e) := hF.comp (measurable_row_tuple N e)
  have hInt (e : Fin k ↪ Fin N) : Integrable (f e) μ :=
    Integrable.of_bound (hf e).aestronglyMeasurable C (Eventually.of_forall fun _ => hC _)
  change (∫ x : Row N, (∑ e, f e x) ∂μ) = _
  calc
    _ = ∫ y, F y ∂huaPickrellFiniteFactorialMeasure s N hs k := by
      rw [huaPickrellFiniteFactorialMeasure, integral_finsetSum_measure (fun _ _ =>
        Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hC))]
      rw [integral_finsetSum _ (fun e _ => hInt e)]
      apply Finset.sum_congr rfl
      intro e _
      symm
      exact integral_map (μ := μ) (measurable_row_tuple N e).aemeasurable hF.aestronglyMeasurable
    _ = _ := by
      rw [huaPickrellFiniteFactorialMeasure_eq_withDensity]
      exact integral_huaPickrellFiniteDeterminantMeasure s N hs k F

end Projection

end

end ISDE
