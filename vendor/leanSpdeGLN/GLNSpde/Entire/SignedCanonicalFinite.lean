module

public import GLNSpde.Entire.SignedCanonical
public import GLNSpde.Finite.PolynomialPath
public import OV.Proposition25
public import OV.Factorisation

/-! The literal finite signed embedding and its OV normalization. Trace
and uncentered square mass are kept at the source scale x/N and x²/N². -/

@[expose] public section

open Set Filter
open scoped BigOperators Topology

namespace GLNSpde

open Draft

/-- Regard the raw receiving chamber as the checked OV tuple. -/
def signedRawOVTuple {n : ℕ} (x : W n) : OV.Tuple n := ⟨x.1, x.2⟩

/-- Apply the source rank normalization before using the OV theorem. -/
noncomputable def signedOVTuple {n : ℕ} (x : W n) : OV.Tuple n := (signedRawOVTuple x).normalize

theorem signedEmbedding_eq_OV {n : ℕ} (x : W n) :
    signedEmbedding x.1 = ((signedOVTuple x).pos, (signedOVTuple x).neg,
      (signedOVTuple x).sum, (signedOVTuple x).sumSq) := by
  apply Prod.ext
  · ext i
    rfl
  · apply Prod.ext
    · ext i
      by_cases hi : i < n
      · simp only [signedEmbedding, zeroPad, dite_eq_left hi]
        change max (-(scaledRow x.1 (⟨i, hi⟩ : Fin n).rev)) 0 = (signedOVTuple x).neg i
        exact (OV.Tuple.neg_fin (signedOVTuple x) ⟨i, hi⟩).symm
      · simp [signedEmbedding, zeroPad, OV.Tuple.neg, hi]
    · rfl

theorem finite_signedOV_square_sum {n : ℕ} (x : OV.Tuple n) :
    (∑' i, (x.pos i) ^ 2) + (∑' i, (x.neg i) ^ 2) = x.sumSq := by
  have hp : (∑' i, (x.pos i) ^ 2) = ∑ i : Fin n, (x.pos i) ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range n), ← Fin.sum_univ_eq_sum_range]
    intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    simp [x.pos_of_ge hi]
  have hn : (∑' i, (x.neg i) ^ 2) = ∑ i : Fin n, (x.neg i) ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range n), ← Fin.sum_univ_eq_sum_range]
    intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    simp [x.neg_of_ge hi]
  rw [hp, hn]
  exact x.sumSq_split

/-- The finite OV tuple has no Gaussian excess. -/
noncomputable def finiteSignedOVParameters {n : ℕ} (x : OV.Tuple n) : OV.Parameters where
  pos := x.pos
  neg := x.neg
  pos_nonneg := x.pos_nonneg
  neg_nonneg := x.neg_nonneg
  pos_ordered := x.pos_ordered
  neg_ordered := x.neg_ordered
  gamma1 := x.sum
  delta := x.sumSq
  pos_sq_summable := summable_of_ne_finset_zero (s := Finset.range n) (by
    intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    simp [x.pos_of_ge hi])
  neg_sq_summable := summable_of_ne_finset_zero (s := Finset.range n) (by
    intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    simp [x.neg_of_ge hi])
  square_sum_le := (finite_signedOV_square_sum x).le

/-- The exact receiving finite signed state, including ties, zero entries
and the empty row. -/
noncomputable def finiteSignedState {n : ℕ} (x : W n) : Upsilon :=
  signedStateOfOVParameters (finiteSignedOVParameters (signedOVTuple x))

theorem finiteSignedState_data {n : ℕ} (x : W n) :
    (finiteSignedState x).1 = signedEmbedding x.1 := (signedEmbedding_eq_OV x).symm

theorem finiteSignedOVParameters_gamma2 {n : ℕ} (x : OV.Tuple n) :
    (finiteSignedOVParameters x).gamma2 = 0 := by
  unfold OV.Parameters.gamma2 finiteSignedOVParameters
  have he := finite_signedOV_square_sum x
  linarith

theorem finiteSignedState_gaussian_excess {n : ℕ} (x : W n) :
    (finiteSignedState x).1.2.2.2 - sumSquares (finiteSignedState x).1 = 0 := by
  rw [← signedOVParameters_gamma2]
  change (signedOVParameters (signedStateOfOVParameters _)).gamma2 = 0
  have h := signedOVHomeomorph.apply_symm_apply (finiteSignedOVParameters (signedOVTuple x))
  change signedOVParameters (signedStateOfOVParameters _) = _ at h
  rw [h]
  exact finiteSignedOVParameters_gamma2 _

theorem E_finiteSignedOVParameters {n : ℕ} (x : OV.Tuple n) (z : ℂ) :
    OV.E (finiteSignedOVParameters x) z = x.polynomial z := by
  rw [OV.E_eq_quadraticProduct, x.polynomial_eq_quadraticProduct]
  rfl

theorem signedProduct_finiteSignedState {n : ℕ} (x : W n) (z : ℂ) :
    signedProduct (1 / 2) (finiteSignedState x) z = reversePolynomial (scaledRow x.1) z := by
  rw [← E_signedOVParameters]
  change OV.E (signedOVParameters (signedStateOfOVParameters _)) z = _
  have h := signedOVHomeomorph.apply_symm_apply (finiteSignedOVParameters (signedOVTuple x))
  change signedOVParameters (signedStateOfOVParameters _) = _ at h
  rw [h, E_finiteSignedOVParameters]
  rfl

/-- The literal enhanced convergence criterion is precisely the checked
OV criterion, with the reversed negative coordinates and both moments. -/
theorem signedEmbedding_tendsto_iff_compact_polynomial (a : (n : ℕ) → W n) (v : Upsilon) :
    Tendsto (fun n => signedEmbedding (a n).1) atTop (𝓝 v.1) ↔
      ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun n => reversePolynomial (scaledRow (a n).1))
          (signedProduct (1 / 2) v) atTop K := by
  simp_rw [signedEmbedding_eq_OV]
  change Tendsto (fun n => ((signedOVTuple (a n)).pos, (signedOVTuple (a n)).neg,
    (signedOVTuple (a n)).sum, (signedOVTuple (a n)).sumSq)) atTop
      (𝓝 (v.1.1, v.1.2.1, v.1.2.2.1, v.1.2.2.2)) ↔ _
  simp only [nhds_prod_eq, tendsto_prod_iff', tendsto_pi_nhds]
  have he := OV.proposition_2_5_on_compacts (fun n => signedOVTuple (a n)) (signedOVParameters v)
  have hE : OV.E (signedOVParameters v) = signedProduct (1 / 2) v := funext (E_signedOVParameters v)
  rw [hE] at he
  exact he

/-- The finite signed polynomial in the actual inherited LP topology. -/
noncomputable def finiteSignedPolynomial (n : ℕ) : C(W n, LP (1 / 2)) where
  toFun x := ⟨reversePolynomialEntire (scaledRow x.1), finiteSignedState x,
    fun z => (signedProduct_finiteSignedState x z).symm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_reversePolynomialEntire.comp
    exact continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).div_const _

theorem finiteSignedPolynomial_eq_canonical {n : ℕ} (x : W n) :
    finiteSignedPolynomial n x = signedCanonicalHomeomorph (finiteSignedState x) := by
  ext z
  change reversePolynomial (scaledRow x.1) z = (signedCanonicalHomeomorph (finiteSignedState x)).1.1 z
  rw [signedCanonicalHomeomorph_apply, signedProduct_finiteSignedState]

theorem continuous_finiteSignedState {n : ℕ} : Continuous (finiteSignedState : W n → Upsilon) := by
  have h : finiteSignedState = signedCanonicalHomeomorph.symm ∘ finiteSignedPolynomial n := by
    funext x
    rw [Function.comp_apply, finiteSignedPolynomial_eq_canonical, Homeomorph.symm_apply_apply]
  rw [h]
  exact signedCanonicalHomeomorph.symm.continuous.comp (finiteSignedPolynomial n).continuous

/-- Initial polynomial and enhanced convergence are equivalent for arbitrary
finite ranks, so this also applies directly to ranks n+1. -/
theorem finiteSignedPolynomial_tendsto_iff_enhanced {rank : ℕ → ℕ}
    (a : (n : ℕ) → W (rank n)) (v : Upsilon) :
    Tendsto (fun n => finiteSignedPolynomial (rank n) (a n)) atTop
      (𝓝 (signedCanonicalHomeomorph v)) ↔
      Tendsto (fun n => signedEmbedding (a n).1) atTop (𝓝 v.1) := by
  simp_rw [finiteSignedPolynomial_eq_canonical, ← finiteSignedState_data]
  let b (n : ℕ) := finiteSignedState (a n)
  change Tendsto (signedCanonicalHomeomorph ∘ b) atTop (𝓝 (signedCanonicalHomeomorph v)) ↔
    Tendsto ((Subtype.val : Upsilon → SignedData) ∘ b) atTop (𝓝 v.1)
  rw [← signedCanonicalHomeomorph.isEmbedding.tendsto_nhds_iff,
    ← Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]

end GLNSpde
