import GLNSpde.Stochastic.StoppedComplexQuotientCutoff

/-! Exact first and second real-coordinate derivatives of a complex
quotient on the nonvanishing chart used in the logarithmic SPDE. -/

noncomputable section
open Filter ContinuousLinearMap LaguerreGeneral.Internal
open scoped Topology

namespace GLNSpde

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasFDerivAt_complexLinear_inv (B : E →L[ℝ] ℂ) {x : E} (hx : B x ≠ 0) :
    HasFDerivAt (fun y => (B y)⁻¹) (-(B x)⁻¹ ^ 2 • B) x := by
  have he : (-(B x)⁻¹ ^ 2 • B : E →L[ℝ] ℂ) =
      (-mulLeftRight ℝ ℂ (B x)⁻¹ (B x)⁻¹).comp B := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [smul_apply, smul_eq_mul, neg_apply, comp_apply, mulLeftRight_apply]
    ring
  rw [he]
  exact (hasFDerivAt_inv' (𝕜 := ℝ) hx).comp x B.hasFDerivAt

theorem hasFDerivAt_complexLinearQuotient (A B : E →L[ℝ] ℂ) {x : E} (hx : B x ≠ 0) :
    HasFDerivAt (fun y => A y / B y)
      ((B x)⁻¹ • A - (A x / (B x)^2) • B) x := by
  have h := A.hasFDerivAt.fun_mul (hasFDerivAt_complexLinear_inv B hx)
  convert h using 1
  · funext y
    exact div_eq_mul_inv _ _
  · ext u
    simp only [sub_apply, smul_apply, smul_eq_mul, div_eq_mul_inv, inv_pow]
    simp
    ring

theorem fderiv_complexLinearQuotient_apply (A B : E →L[ℝ] ℂ) {x : E} (hx : B x ≠ 0) (u : E) :
    fderiv ℝ (fun y => A y / B y) x u = A u / B x - A x * B u / (B x)^2 := by
  rw [(hasFDerivAt_complexLinearQuotient A B hx).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem hasFDerivAt_complexLinearQuotient_direction (A B : E →L[ℝ] ℂ)
    {x : E} (hx : B x ≠ 0) (u : E) :
    HasFDerivAt (fun y => A u / B y - A y * B u / (B y)^2)
      ((-(B u) / (B x)^2) • A +
        (2 * A x * B u / (B x)^3 - A u / (B x)^2) • B) x := by
  have hInv := hasFDerivAt_complexLinear_inv B hx
  have hInv₂ := hInv.fun_mul hInv
  have hL := hInv.const_mul (A u)
  have hR := (A.hasFDerivAt.mul_const (B u)).fun_mul hInv₂
  convert hL.fun_sub hR using 1
  · funext y
    simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
  · ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, div_eq_mul_inv, inv_pow]
    simp
    ring

theorem fderiv_complexLinearQuotient_second_apply (A B : E →L[ℝ] ℂ) {x : E}
    (hx : B x ≠ 0) (u v : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun w => A w / B w) y u) x v =
      2 * A x * B v * B u / (B x)^3 -
        (A v * B u + A u * B v) / (B x)^2 := by
  have hNear : ∀ᶠ y in 𝓝 x, B y ≠ 0 :=
    B.continuous.continuousAt.eventually (isOpen_ne.mem_nhds hx)
  have hEq : (fun y => fderiv ℝ (fun w => A w / B w) y u) =ᶠ[𝓝 x]
      fun y => A u / B y - A y * B u / (B y)^2 :=
    hNear.mono fun y hy => fderiv_complexLinearQuotient_apply A B hy u
  rw [hEq.fderiv_eq, (hasFDerivAt_complexLinearQuotient_direction A B hx u).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real projected coordinate derivatives of the complex quotient.
A smooth cutoff may be substituted on any germ of this chart. -/
theorem vectorPartials_complexQuotientObservation
    (A B : (ι → ℝ) →L[ℝ] ℂ) (L : ℂ →L[ℝ] ℝ) {x : ι → ℝ}
    (hx : B x ≠ 0) (i j : ι) :
    let a (k : ι) := A (Pi.single k 1)
    let b (k : ι) := B (Pi.single k 1)
    vectorPartial (fun y => L (A y / B y)) i x =
      L (a i / B x - A x * b i / (B x)^2) ∧
    vectorSecondPartial (fun y => L (A y / B y)) i j x =
      L (2 * A x * b i * b j / (B x)^3 - (a i * b j + a j * b i) / (B x)^2) := by
  dsimp only
  have first (y : ι → ℝ) (hy : B y ≠ 0) (u : ι → ℝ) :
      fderiv ℝ (fun w => L (A w / B w)) y u =
        L (fderiv ℝ (fun w => A w / B w) y u) := by
    let D := hasFDerivAt_complexLinearQuotient A B hy
    change (fderiv ℝ (L ∘ fun w => A w / B w) y) u = _
    rw [(L.hasFDerivAt.comp y D).fderiv, D.fderiv]
    rfl
  refine ⟨?_, ?_⟩
  · unfold vectorPartial
    rw [first x hx, fderiv_complexLinearQuotient_apply A B hx]
  · unfold vectorSecondPartial
    let u : ι → ℝ := Pi.single j 1
    let v : ι → ℝ := Pi.single i 1
    have hNear : ∀ᶠ y in 𝓝 x, B y ≠ 0 :=
      B.continuous.continuousAt.eventually (isOpen_ne.mem_nhds hx)
    have hEq : (fun y => fderiv ℝ (fun w => L (A w / B w)) y u) =ᶠ[𝓝 x]
        fun y => L (A u / B y - A y * B u / (B y)^2) := hNear.mono fun y hy => by
      exact (first y hy u).trans (congrArg L (fderiv_complexLinearQuotient_apply A B hy u))
    have hc := ((contDiffAt_complexQuotientObservation A B L hx).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hApply := fderiv_clm_apply hc (differentiableAt_const u)
    have hEval : fderiv ℝ (fun y => fderiv ℝ (fun w => L (A w / B w)) y u) x v =
        fderiv ℝ (fderiv ℝ (fun w => L (A w / B w))) x v u := by
      rw [hApply]
      simp [flip_apply]
    change fderiv ℝ (fderiv ℝ (fun y => L (A y / B y))) x v u = _
    rw [← hEval, hEq.fderiv_eq]
    change fderiv ℝ (L ∘ fun y => A u / B y - A y * B u / (B y)^2) x v = _
    rw [(L.hasFDerivAt.comp x (hasFDerivAt_complexLinearQuotient_direction A B hx u)).fderiv]
    congr 1
    simp only [comp_apply, add_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]
    dsimp only [u, v]
    ring

end GLNSpde
