module

public import GLNSpde.Finite.MatrixGLSpectralIdentification

/-! Approximate an arbitrary invertible deterministic matrix within its
fixed Gram eigenbasis, and transfer the actual strict path identification
by compact-open weak continuity. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology ComplexOrder
namespace GLNSpde
open Draft

private theorem matrix_diagonal_isUnit_of_pos {n : ℕ} (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) :
    IsUnit (Matrix.diagonal (fun i => (z i : ℂ))) := by
  apply Matrix.isUnit_diagonal.mpr
  refine Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr ?_)
  exact_mod_cast (hz i).ne'

/-- Every invertible deterministic start is the limit of invertible starts
with strictly decreasing positive squared singular values. The perturbation
keeps its actual Gram eigenspaces fixed. -/
theorem glMatrix_approx_invertible_strict {n : ℕ} (A : ComplexMatrix n) (hA : IsUnit A) :
    ∃ (A' : ℕ → ComplexMatrix n) (x' : ℕ → StrictWPlus n),
      Tendsto A' atTop (𝓝 A) ∧ ∀ k, IsUnit (A' k) ∧ glMatrix_sortedGram (A' k) = (x' k).val := by
  let hH := Matrix.PosDef.conjTranspose_mul_self A (Matrix.mulVec_injective_iff_isUnit.mpr hA)
  let h := hH.isHermitian
  let c : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let e0 : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e : Fin n ≃ Fin n := e0.symm.trans c.symm
  let z : Fin n → ℝ := fun i => h.eigenvalues₀ (c i)
  have he (i : Fin n) : h.eigenvalues i = z (e i) := by
    simp only [z, e, e0, Matrix.IsHermitian.eigenvalues, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hz (i : Fin n) : 0 < z i := by
    have hp := hH.eigenvalues_pos (e.symm i)
    rwa [he, Equiv.apply_symm_apply] at hp
  let x : WPlus n := ⟨z, fun i j hij => h.eigenvalues₀_antitone hij, fun i => (hz i).le⟩
  let x' := strictWPlusApprox x
  let d (k : ℕ) (i : Fin n) := Real.sqrt ((x' k).val.val (e i) / z (e i))
  let U := h.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℂ (ComplexMatrix n) U
  let D (k : ℕ) := Matrix.diagonal (fun i => (d k i : ℂ))
  let A' (k : ℕ) := A * C (D k)
  have hd (k : ℕ) (i : Fin n) : 0 < d k i :=
    Real.sqrt_pos.mpr (div_pos ((x' k).property.2 _) (hz _))
  have hDlimit (i : Fin n) : Tendsto (fun k => (d k i : ℂ)) atTop (𝓝 1) := by
    have hh := (((continuous_apply (e i)).comp continuous_subtype_val).continuousAt.tendsto.comp
      (strictWPlusApprox_tendsto x)).div_const (z (e i))
    change Tendsto (fun k => (x' k).val.val (e i) / z (e i)) atTop (𝓝 (z (e i) / z (e i))) at hh
    rw [div_self (hz _).ne'] at hh
    simpa only [d, Function.comp_def, Real.sqrt_one, Complex.ofReal_one] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto.comp hh))
  have hDl : Tendsto D atTop (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hij : i = j
    · subst j
      simpa only [D, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using hDlimit i
    · simpa only [D, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  have hC : Continuous (fun w : ComplexMatrix n => C w) := by
    change Continuous (fun w : ComplexMatrix n => (U : ComplexMatrix n) * w * (star U : ComplexMatrix n))
    fun_prop
  refine ⟨A', x', ?_, ?_⟩
  · simpa only [A', Function.comp_def, map_one, mul_one] using
      (tendsto_const_nhds.mul (hC.continuousAt.tendsto.comp hDl))
  · intro k
    refine ⟨hA.mul ((matrix_diagonal_isUnit_of_pos (d k) (hd k)).map C), ?_⟩
    apply squaredSingularValues_unique (A' k) _ _ (glMatrix_sortedGram_spec _)
    let Z := Matrix.diagonal (fun i => (z (e i) : ℂ))
    have hh : star A * A = C Z := by
      have he' := h.spectral_theorem
      change Aᴴ * A = C Z
      simpa only [C, Z, Function.comp_def, he, RCLike.ofReal_eq_complex_ofReal] using he'
    have hstar : star (D k) = D k := by
      change (D k)ᴴ = _
      simp [D, Matrix.diagonal_conjTranspose]
    have hzD : D k * Z * D k = Matrix.diagonal (fun i => ((x' k).val.val (e i) : ℂ)) := by
      simp only [D, Z, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hi := Real.sq_sqrt (div_nonneg ((x' k).property.2 (e i)).le (hz (e i)).le)
      change Real.sqrt ((x' k).val.val (e i) / z (e i)) ^ 2 = _ at hi
      change d k i * z (e i) * d k i = _
      calc
        _ = d k i ^ 2 * z (e i) := by ring
        _ = _ := by rw [show d k i ^ 2 = _ from hi, div_mul_cancel₀ _ (hz _).ne']
    have hGram : (A' k)ᴴ * A' k = C (D k * Z * D k) := by
      change star (A * C (D k)) * (A * C (D k)) = _
      rw [star_mul, show star (C (D k)) * star A * (A * C (D k)) =
        star (C (D k)) * (star A * A) * C (D k) by noncomm_ring, hh, ← map_star, hstar, map_mul, map_mul]
    unfold squaredSingularValues
    rw [hGram, hzD]
    change ((U : ComplexMatrix n) * _ * (star U : ComplexMatrix n)).charpoly = _
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
      Matrix.charpoly_diagonal]
    exact e.prod_comp (fun i => Polynomial.X - Polynomial.C ((x' k).val.val i : ℂ))

/-- At every invertible deterministic start the normalized singular-value
path law is the actual finite (7) law. -/
theorem glMatrix_edgeSpectrumLaw_eq_closed {n : ℕ}
    (θ : ℝ) (A : ComplexMatrix n) (hA : IsUnit A)
    {μ : PathLaw (ComplexMatrix n)} (hμ0 : startsAt μ A) (hμ : solvesGLMatrix θ μ) :
    μ.map glMatrix_edgeSpectrumPath = closedGLFiniteLaw θ (glMatrix_sortedGram A) := by
  obtain ⟨A', x', hA', hx'⟩ := glMatrix_approx_invertible_strict A hA
  obtain ⟨ν, hν0, hν⟩ := exists_glMatrix_identity_law n θ
  rw [glMatrix_law_eq_leftMul_identity A hA hν0 hν hμ0 hμ]
  refine tendsto_nhds_unique ((continuous_glMatrix_edgeSpectrum_laws ν).continuousAt.tendsto.comp hA') ?_
  have hlim := ((continuous_closedGLFiniteLaw θ n).comp continuous_glMatrix_sortedGram).continuousAt.tendsto.comp hA'
  refine hlim.congr (fun k => ?_)
  change closedGLFiniteLaw θ (glMatrix_sortedGram (A' k)) =
    (ν.map (glMatrix_leftMulPath (A' k))).map glMatrix_edgeSpectrumPath
  rw [(hx' k).2]
  symm
  exact glMatrix_edgeSpectrumLaw_eq_closed_of_strict θ (A' k) (x' k) (hx' k).2
    (by simpa only [Matrix.mul_one] using startsAt_glMatrix_leftMul (A' k) 1 hν0)
    (solvesGLMatrix_leftMul (A' k) (hx' k).1 hν)



theorem finiteGLMatrixIdentification_proved (θ : ℝ) :
    finiteGLMatrixIdentification θ (fun _ => closedGLFiniteLaw θ) := by
  intro n A hA
  obtain ⟨μ, hμ⟩ := glMatrix_initial_law_characterization (n+1) θ A hA
  have h := (hμ μ).mpr rfl
  refine ⟨μ, glMatrix_sortedGram A, hμ, glMatrix_sortedGram_spec A, ?_⟩
  simpa only [glMatrix_edgeSpectrumLaw_eq_closed θ A hA h.1 h.2] using
    glMatrix_edgeSpectrum_graphLaw μ

end GLNSpde
