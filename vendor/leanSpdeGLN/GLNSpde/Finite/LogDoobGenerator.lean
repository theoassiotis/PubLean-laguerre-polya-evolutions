module

public import GLNSpde.Finite.LogParticleDrift
public import GLNSpde.Finite.LogDoobDensity
public import LaguerreEvolution.Internal.VectorItoDerivatives
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! Differentiated Vandermonde identities for the local generator of the
logarithmic Doob transform in Proposition 2.1 of arXiv:2605.06429v1. -/

@[expose] public section

noncomputable section

open Set InterlacingDiffusions LaguerreGeneral.Internal
open scoped BigOperators Matrix

namespace GLNSpde

theorem contDiff_glLogVandermonde {n : ℕ} :
    ContDiff ℝ 2 (glLogVandermonde : (Fin n → ℝ) → ℝ) := by
  change ContDiff ℝ 2 (fun z : Fin n → ℝ => glLogVandermonde z)
  simp only [glLogVandermonde, vandermonde_eq_prod]
  fun_prop

private theorem hasDerivAt_product_mul_sum_div {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f : ι → ℝ → ℝ} {d : ι → ℝ} {u : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (d i) u) (hn : ∀ i ∈ s, f i u ≠ 0) :
    HasDerivAt (fun x => ∏ i ∈ s, f i x)
      ((∏ i ∈ s, f i u) * ∑ i ∈ s, d i / f i u) u := by
  apply (HasDerivAt.fun_finsetProd hf).congr_deriv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.prod_erase_mul _ _ hi, smul_eq_mul]
  field_simp [hn i hi]

private theorem update_glLogVandermonde_derivative {n : ℕ}
    (z : Fin n → ℝ) (hz : Function.Injective z) (i : Fin n) :
    HasDerivAt (fun u => glLogVandermonde (Function.update z i u))
      (glLogVandermonde z *
        ∑ j ∈ Finset.univ.erase i, Real.exp (z i) / (Real.exp (z i) - Real.exp (z j))) (z i) := by
  let E (j : Fin n) : ℝ := Real.exp (z j)
  let v (j : Fin n) : ℝ := if j = i then E j else 0
  let D (a b : Fin n) (u : ℝ) : ℝ :=
    Real.exp (Function.update z i u b) - Real.exp (Function.update z i u a)
  have hD (a b : Fin n) : HasDerivAt (D a b) (v b - v a) (z i) := by
    have h1 (j : Fin n) :
        HasDerivAt (fun u => Real.exp (Function.update z i u j)) (v j) (z i) := by
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self, v, ite_eq_left rfl, E] using Real.hasDerivAt_exp (z i)
      · simpa only [Function.update_of_ne hj, v, ite_eq_right hj] using
          (hasDerivAt_const (z i) (E j))
    exact (h1 b).sub (h1 a)
  have hDu (a b : Fin n) : D a b (z i) = E b - E a := by simp [D, E]
  have hneq (a b : Fin n) (hab : a < b) : D a b (z i) ≠ 0 := by
    rw [hDu]
    exact sub_ne_zero.mpr (fun he => hab.ne' (hz (Real.exp_injective he)))
  let R (a : Fin n) : ℝ := ∑ b ∈ Finset.Ioi a, (v b - v a) / (E b - E a)
  have hrow (a : Fin n) :
      HasDerivAt (fun u => ∏ b ∈ Finset.Ioi a, D a b u)
        ((∏ b ∈ Finset.Ioi a, D a b (z i)) * R a) (z i) := by
    simpa only [R, hDu] using hasDerivAt_product_mul_sum_div (Finset.Ioi a)
      (fun b _ => hD a b) (fun b hb => hneq a b (Finset.mem_Ioi.mp hb))
  have hrows (a : Fin n) : (∏ b ∈ Finset.Ioi a, D a b (z i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun b hb => hneq a b (Finset.mem_Ioi.mp hb))
  have h := hasDerivAt_product_mul_sum_div Finset.univ (fun a _ => hrow a) (fun a _ => hrows a)
  let g (j : Fin n) : ℝ := E i / (E i - E j)
  have hsum : (∑ a, R a) = ∑ j ∈ Finset.univ.erase i, g j := by
    have hpair (a : Fin n) :
        R a = (if a < i then g a else 0) +
          (if a = i then ∑ b ∈ Finset.Ioi i, g b else 0) := by
      by_cases ha : a = i
      · subst a
        rw [ite_eq_left rfl, ite_eq_right (lt_irrefl _), zero_add]
        apply Finset.sum_congr rfl
        intro b hb
        have hbi : b ≠ i := (Finset.mem_Ioi.mp hb).ne'
        simp only [v, g, ite_eq_left rfl, ite_eq_right hbi, zero_sub, neg_div]
        rw [← div_neg, neg_sub]
      · rw [ite_eq_right ha, add_zero]
        by_cases hi : a < i
        · rw [ite_eq_left hi]
          change (∑ b ∈ Finset.Ioi a, (v b - v a) / (E b - E a)) = g a
          rw [Finset.sum_eq_single i]
          · simp [v, g, ha]
          · intro b _ hb
            simp [v, ha, hb]
          · exact fun hn => False.elim (hn (Finset.mem_Ioi.mpr hi))
        · rw [ite_eq_right hi]
          apply Finset.sum_eq_zero
          intro b hb
          have hbi : b ≠ i := fun he => hi (he ▸ Finset.mem_Ioi.mp hb)
          simp [v, ha, hbi]
    simp only [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hil : (Finset.univ : Finset (Fin n)).filter (fun a => a < i) = Finset.Iio i := by
      ext a
      simp
    rw [← Finset.sum_filter, hil]
    have hunion : Finset.Iio i ∪ Finset.Ioi i = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h => h.elim LT.lt.ne LT.lt.ne', fun h => lt_or_gt_of_ne h⟩
    rw [← Finset.sum_union, hunion]
    exact Finset.disjoint_left.mpr fun j hj₁ hj₂ =>
      (Finset.mem_Iio.mp hj₁).not_ge (Finset.mem_Ioi.mp hj₂).le
  have hfactor (a : Fin n) :
      (∏ b ∈ Finset.Ioi a, D a b (z i)) * R a / (∏ b ∈ Finset.Ioi a, D a b (z i)) = R a := by
    rw [mul_div_cancel_left₀ _ (hrows a)]
  simp_rw [hfactor, hsum] at h
  simpa only [glLogVandermonde, vandermonde_eq_prod, D, E, Function.update_eq_self, g] using h

/-- The actual logarithmic Vandermonde derivative is the Doob correction
to the common log Brownian drift. -/
theorem vectorPartial_glLogVandermonde (θ : ℝ) {n : ℕ} (z : Fin n → ℝ)
    (hz : Function.Injective z) (i : Fin n) :
    vectorPartial glLogVandermonde i z =
      glLogVandermonde z * (glLogParticleDrift θ z i - glLogDrift θ n) := by
  let v : Fin n → ℝ := Pi.single i 1
  let F : ℝ → Fin n → ℝ := fun u => z + (u - z i) • v
  have he : F = fun u => Function.update z i u := by
    funext u j
    by_cases hj : j = i
    · subst j
      simp [F, v]
    · simp [F, v, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  have hF : HasDerivAt F v (z i) := by
    simpa [F] using ((((hasDerivAt_id (z i)).sub_const (z i)).smul_const v).const_add z)
  have hF0 : F (z i) = z := by simp [F]
  have hd := (contDiff_glLogVandermonde.differentiable (by norm_num) z).hasFDerivAt
  rw [← hF0] at hd
  have h := hd.comp_hasDerivAt (z i) hF
  rw [hF0, he] at h
  rw [glLogParticleDrift_eq_DoobCorrection θ z hz i, add_sub_cancel_left]
  exact h.unique (update_glLogVandermonde_derivative z hz i)

private def exponentLinear {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, (σ i : ℝ) • ContinuousLinearMap.proj i

private theorem exponentLinear_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) :
    exponentLinear σ z = ∑ i, (σ i : ℝ) * z i := by
  simp [exponentLinear, smul_eq_mul]

private theorem exponentLinear_basis {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    exponentLinear σ (Pi.single i 1) = (σ i : ℝ) := by
  rw [exponentLinear_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · simp

local notation "ε" σ:arg => (((Equiv.Perm.sign σ : ℤ) : ℝ))

private theorem glLogVandermonde_sum {n : ℕ} (z : Fin n → ℝ) :
    glLogVandermonde z = ∑ σ : Equiv.Perm (Fin n), ε σ * Real.exp (exponentLinear σ z) := by
  rw [glLogVandermonde, vandermonde, ← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, ← Real.exp_nat_mul,
    ← Real.exp_sum, exponentLinear_apply]

private theorem fderiv_glLogVandermonde {n : ℕ} (z : Fin n → ℝ) :
    fderiv ℝ glLogVandermonde z =
      ∑ σ : Equiv.Perm (Fin n), ε σ • (Real.exp (exponentLinear σ z) • exponentLinear σ) := by
  have hf (σ : Equiv.Perm (Fin n)) :=
    ((exponentLinear σ).hasFDerivAt (x := z)).exp.const_mul (ε σ)
  have he : (fun z : Fin n → ℝ => ∑ σ : Equiv.Perm (Fin n),
      ε σ * Real.exp (exponentLinear σ z)) = glLogVandermonde :=
    funext fun z => (glLogVandermonde_sum z).symm
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hf σ)
  rw [he] at h
  exact h.fderiv

private theorem vectorPartial_glLogVandermonde_sum {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    vectorPartial glLogVandermonde i z =
      ∑ σ : Equiv.Perm (Fin n), (ε σ * Real.exp (exponentLinear σ z)) * (σ i : ℝ) := by
  simp only [vectorPartial, fderiv_glLogVandermonde, sum_apply,
    smul_apply, exponentLinear_basis, smul_eq_mul, mul_assoc]

private theorem vectorSecondPartial_glLogVandermonde_sum {n : ℕ}
    (z : Fin n → ℝ) (i j : Fin n) :
    vectorSecondPartial glLogVandermonde i j z =
      ∑ σ : Equiv.Perm (Fin n), (ε σ * Real.exp (exponentLinear σ z)) * (σ i : ℝ) * (σ j : ℝ) := by
  have hf (σ : Equiv.Perm (Fin n)) :=
    (((exponentLinear σ).hasFDerivAt (x := z)).exp.smul_const (exponentLinear σ)).const_smul (ε σ)
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hf σ)
  change HasFDerivAt (fun z : Fin n → ℝ => ∑ σ : Equiv.Perm (Fin n),
    ε σ • (Real.exp (exponentLinear σ z) • exponentLinear σ)) _ z at h
  rw [show (fun z : Fin n → ℝ => ∑ σ : Equiv.Perm (Fin n),
      ε σ • (Real.exp (exponentLinear σ z) • exponentLinear σ)) = fderiv ℝ glLogVandermonde
      from funext fun z => (fderiv_glLogVandermonde z).symm] at h
  rw [vectorSecondPartial, h.fderiv, sum_apply, sum_apply]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
    exponentLinear_basis, smul_eq_mul]
  ring

/-- The actual constant-coefficient diffusion operator on the log row. -/
def glLogBaseGenerator (θ : ℝ) {n : ℕ} (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ i, (glLogDrift θ n * vectorPartial f i z + 1 / 2 * vectorSecondPartial f i i z)

/-- The exponentiated Vandermonde is an eigenfunction of the independent log
generator on the entire ambient space. This checks the local generator
counterpart of the finite-time eigenintegral. -/
theorem glLogBaseGenerator_vandermonde (θ : ℝ) {n : ℕ} (z : Fin n → ℝ) :
    glLogBaseGenerator θ glLogVandermonde z = glVandermondeRate θ n * glLogVandermonde z := by
  rw [glLogBaseGenerator, glLogVandermonde_sum]
  simp_rw [vectorPartial_glLogVandermonde_sum, vectorSecondPartial_glLogVandermonde_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  have h (i : Fin n) :
      glLogDrift θ n * (ε σ * Real.exp (exponentLinear σ z) * (σ i : ℝ)) +
        1 / 2 * (ε σ * Real.exp (exponentLinear σ z) * (σ i : ℝ) * (σ i : ℝ)) =
      (ε σ * Real.exp (exponentLinear σ z)) * glPowerRate θ n (σ i) := by
    rw [glPowerRate, glLogDrift_eq]
    ring
  simp_rw [h, ← Finset.mul_sum]
  rw [Equiv.sum_comp σ (fun j : Fin n => glPowerRate θ n j), sum_glPowerRate, mul_comm]

private theorem vectorPartial_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    {z : Fin n → ℝ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (i : Fin n) :
    vectorPartial (fun y => f y * g y) i z =
      vectorPartial f i z * g z + f z * vectorPartial g i z := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change (fderiv ℝ (f * g) z) _ = _
  simp only [vectorPartial, h, add_apply, smul_apply, smul_eq_mul]
  ring

theorem vectorPartial_iterated {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (z : Fin n → ℝ) (i j : Fin n) :
    vectorPartial (vectorPartial f j) i z = vectorSecondPartial f i j z := by
  let v : Fin n → ℝ := Pi.single j 1
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg : DifferentiableAt ℝ (fderiv ℝ f) z := (hf'.differentiable (by norm_num)) z
  have h := fderiv_clm_apply hg (differentiableAt_const (c := v))
  unfold vectorPartial vectorSecondPartial
  change (fderiv ℝ (fun y => (fderiv ℝ f y) v) z) _ = _
  rw [h]
  simp [v]

private theorem vectorSecondPartial_mul_diag {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : Fin n → ℝ) (i : Fin n) :
    vectorSecondPartial (fun y => f y * g y) i i z =
      vectorSecondPartial f i i z * g z + 2 * vectorPartial f i z * vectorPartial g i z +
        f z * vectorSecondPartial g i i z := by
  have hfd := hf.differentiable (by norm_num)
  have hgd := hg.differentiable (by norm_num)
  have hP : vectorPartial (fun y => f y * g y) i =
      fun z => vectorPartial f i z * g z + f z * vectorPartial g i z :=
    funext fun z => vectorPartial_mul (hfd z) (hgd z) i
  rw [← vectorPartial_iterated (hf.mul hg), hP]
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hdf : DifferentiableAt ℝ (vectorPartial f i) z := by
    unfold vectorPartial
    exact (hf'.differentiable (by norm_num) z).clm_apply (differentiableAt_const _)
  have hdg : DifferentiableAt ℝ (vectorPartial g i) z := by
    unfold vectorPartial
    exact (hg'.differentiable (by norm_num) z).clm_apply (differentiableAt_const _)
  change (fderiv ℝ (vectorPartial f i * g + f * vectorPartial g i) z) _ = _
  rw [fderiv_add (hdf.mul (hgd z)) ((hfd z).mul hdg),
    add_apply]
  change vectorPartial (fun y => vectorPartial f i y * g y) i z +
    vectorPartial (fun y => f y * vectorPartial g i y) i z = _
  rw [vectorPartial_mul hdf (hgd z), vectorPartial_mul (hfd z) hdg,
    vectorPartial_iterated hf, vectorPartial_iterated hg]
  ring

/-- The generator identity in Proposition 2.1 in log coordinates. The
diffusion has unit variance and the drift is exactly the log form of (7). -/
theorem glLogDoobGenerator_eq (θ : ℝ) {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (z : Fin n → ℝ) (hz : Function.Injective z) :
    glLogBaseGenerator θ (fun y => glLogVandermonde y * f y) z / glLogVandermonde z -
      glVandermondeRate θ n * f z =
      ∑ i, (glLogParticleDrift θ z i * vectorPartial f i z +
        1 / 2 * vectorSecondPartial f i i z) := by
  have hgz : glLogVandermonde z ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (Real.exp_injective.comp hz)
  have hd := (contDiff_glLogVandermonde.differentiable (by norm_num) z)
  have hfd := hf.differentiable (by norm_num) z
  have hprod : glLogBaseGenerator θ (fun y => glLogVandermonde y * f y) z =
      glLogBaseGenerator θ glLogVandermonde z * f z +
        glLogVandermonde z * ∑ i, (glLogParticleDrift θ z i * vectorPartial f i z +
          1 / 2 * vectorSecondPartial f i i z) := by
    simp only [glLogBaseGenerator, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      vectorPartial_mul hd hfd, vectorSecondPartial_mul_diag contDiff_glLogVandermonde hf]
    apply Finset.sum_congr rfl
    intro i _
    generalize hA : vectorPartial glLogVandermonde i z = a
    have ha := vectorPartial_glLogVandermonde θ z hz i
    rw [hA] at ha
    rw [ha]
    ring
  rw [hprod, glLogBaseGenerator_vandermonde, add_div,
    mul_comm (glVandermondeRate θ n) (glLogVandermonde z), mul_assoc,
    mul_div_cancel_left₀ _ hgz, mul_div_cancel_left₀ _ hgz, add_sub_cancel_left]

end GLNSpde
