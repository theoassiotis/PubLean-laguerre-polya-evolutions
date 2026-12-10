import GLNSpde.Entire.GLPositiveFixedContourMartingale

/-! Spectral continuity of the exact masked GL window tests on a
common spectral neighborhood avoiding zeros throughout the window. -/

noncomputable section

open Set

namespace GLNSpde
open Draft

/-- The masked logarithmic residual is continuous in the spectral
parameter on a zero-free common time window. -/
theorem continuousOn_glFixedContourLogResidual {Ω : Type*} (θ : ℝ) (X : Ω → Path LPPlus)
    (a : Ω → Time) (b : Time → Ω → Time) (E : Set Ω) (t : Time) (ω : Ω) {K : Set ℂ}
    (hWin : ω ∈ E → a ω ≤ b t ω ∧
      ∀ q ∈ Icc (a ω) (b t ω), ∀ z ∈ K, (X ω q).val.val z ≠ 0) :
    ContinuousOn (glFixedContourLogResidual θ X a b E t ω) K := by
  by_cases hE : ω ∈ E
  · obtain ⟨hab,hZero⟩ := hWin hE
    let p := X ω
    let u := a ω
    let v := b t ω
    have hUV : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast hab
    let J (x : ℂ × ℝ) : Entire × ℂ := ((p x.2.toNNReal).val, x.1)
    have hJ : Continuous J := ((continuous_subtype_val.comp p.continuous).comp
      (continuous_real_toNNReal.comp continuous_snd)).prodMk continuous_fst
    let D (z : ℂ) (q : ℝ) := deriv (glLogarithmicDrift θ (p q.toNNReal).val) z
    have hD : ContinuousOn (Function.uncurry D) (K ×ˢ Icc (u : ℝ) (v : ℝ)) := by
      change ContinuousOn ((fun q : Entire × ℂ => deriv (glLogarithmicDrift θ q.1) q.2) ∘ J) _
      exact (continuousOn_glLogarithmicDrift_and_deriv θ).2.comp hJ.continuousOn
        (fun x hx => hZero _ (hpFixedContour_time_mem hx.2) _ hx.1)
    have hI := continuousOn_fixedTimeIntegral hUV hD
    have hL (q : Time) (hq : q ∈ Icc u v) : ContinuousOn (logDeriv (p q).val.val) K :=
      (differentiable_deriv_entire (p q).val).continuous.continuousOn.div
        (p q).val.val.continuous.continuousOn (hZero q hq)
    have hR := ((hL v ⟨hab,le_rfl⟩).sub (hL u ⟨le_rfl,hab⟩)).sub hI
    apply hR.congr
    intro z _
    simp only [glFixedContourLogResidual, Set.indicator_of_mem hE, p, u, v, D, Pi.sub_apply]
  · refine (continuousOn_const (s := K) (c := (0 : ℂ))).congr ?_
    intro z _
    simp only [glFixedContourLogResidual, Set.indicator_of_notMem hE]

/-- The same fixed interval supports joint spectral continuity of the
masked covariation integral on arbitrary pairs avoiding all its zeros. -/
theorem continuousOn_glFixedContourLogCompensator {Ω : Type*} (X : Ω → Path LPPlus)
    (a : Ω → Time) (b : Time → Ω → Time) (E : Set Ω) (t : Time) (ω : Ω) {K : Set (ℂ × ℂ)}
    (hWin : ω ∈ E → a ω ≤ b t ω ∧
      ∀ q ∈ Icc (a ω) (b t ω), ∀ zw ∈ K,
        (X ω q).val.val zw.1 ≠ 0 ∧ (X ω q).val.val zw.2 ≠ 0) :
    ContinuousOn (Function.uncurry (glFixedContourLogCompensator X a b E t ω)) K := by
  by_cases hE : ω ∈ E
  · obtain ⟨hab,hZero⟩ := hWin hE
    let p := X ω
    let u := a ω
    let v := b t ω
    have hUV : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast hab
    let J (x : (ℂ × ℂ) × ℝ) : LPPlus × (ℂ × ℂ) := (p x.2.toNNReal, x.1)
    have hJ : Continuous J := (p.continuous.comp (continuous_real_toNNReal.comp continuous_snd)).prodMk continuous_fst
    let D (zw : ℂ × ℂ) (q : ℝ) := glLogCovariationDensity (p q.toNNReal).val zw.1 zw.2
    have hD : ContinuousOn (Function.uncurry D) (K ×ˢ Icc (u : ℝ) (v : ℝ)) := by
      change ContinuousOn ((fun q : LPPlus × (ℂ × ℂ) => glLogCovariationDensity q.1.val q.2.1 q.2.2) ∘ J) _
      exact continuousOn_glLogCovariationDensity_offZero.comp hJ.continuousOn
        (fun x hx => hZero _ (hpFixedContour_time_mem hx.2) _ hx.1)
    have hI := continuousOn_fixedTimeIntegral hUV hD
    exact hI.congr (fun zw _ => by
      simp only [glFixedContourLogCompensator, Function.uncurry, Set.indicator_of_mem hE, D, p, u, v])
  · refine (continuousOn_const (s := K) (c := (0 : ℂ))).congr ?_
    intro zw _
    simp only [glFixedContourLogCompensator, Function.uncurry, Set.indicator_of_notMem hE]

end GLNSpde
