import ISDE.Approximation.RankOneSpline
import ISDE.Approximation.WeakDeterminant
import ISDE.Approximation.CompactSlices

/-! The product-test induction for the weak determinant expression of
Theorem 2.39 of arXiv:2408.00717v2. The two lists of scalar laws correspond
to the spline and embedded boundary laws of the successive prefixes. -/

open Filter MeasureTheory Set
open scoped ContDiff BigOperators Topology SchwartzMap CompactlySupported

namespace ISDE.Approximation

/-- Mixed-derivative determinant pairings preserve convergence tested
uniformly in the label at each level. -/
theorem eventually_uniform_weakSplineDeterminant {K : ℕ} {X : ℕ → Type*}
    {p q : ∀ n, X n → Fin K → ProbabilityMeasure ℝ}
    (h : ∀ i, UniformSmoothTestApprox (fun n x => p n x i) (fun n x => q n x i))
    (g : 𝓢(Fin K → ℝ, ℝ)) (hg : HasCompactSupport (g : (Fin K → ℝ) → ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : X n,
      ‖weakSplineDeterminant (fun i => (p n x i : Measure ℝ)) g -
        weakSplineDeterminant (fun i => (q n x i : Measure ℝ)) g‖ < ε := by
  let A := ‖fullDeterminantPrefactor K‖ * (K.factorial : ℝ)
  let δ := ε / (1 + A)
  have hA : 0 ≤ A := by positivity
  have hδ : 0 < δ := by positivity
  let hσ (σ : Equiv.Perm (Fin K)) := applyDirections (determinantDirections σ).reverse g
  have hp (σ : Equiv.Perm (Fin K)) :
      ∀ᶠ n in atTop, ∀ x : X n,
        ‖(∫ y, hσ σ y ∂Measure.pi (fun i => (p n x (σ.symm i) : Measure ℝ))) -
          ∫ y, hσ σ y ∂Measure.pi (fun i => (q n x (σ.symm i) : Measure ℝ))‖ < δ := by
    have hprod := UniformSmoothTestApprox.pi
      (p := fun n x i => p n x (σ.symm i)) (q := fun n x i => q n x (σ.symm i))
      (fun i => h (σ.symm i))
    have hsupp : HasCompactSupport ((hσ σ) : (Fin K → ℝ) → ℝ) := by
      exact hg.of_isClosed_subset (t := tsupport (hσ σ : (Fin K → ℝ) → ℝ)) isClosed_closure
        (tsupport_applyDirections_subset _ _)
    exact hprod _ (hσ σ).smooth' hsupp δ hδ
  filter_upwards [Filter.eventually_all.mpr hp] with n hn
  intro x
  let D (σ : Equiv.Perm (Fin K)) : ℝ :=
    (∫ y, hσ σ y ∂Measure.pi (fun i => (p n x (σ.symm i) : Measure ℝ))) -
      ∫ y, hσ σ y ∂Measure.pi (fun i => (q n x (σ.symm i) : Measure ℝ))
  simp only [weakSplineDeterminant, ← mul_sub, ← Finset.sum_sub_distrib]
  change ‖fullDeterminantPrefactor K * (-1) ^ (K * (K - 1) / 2) *
    ∑ σ : Equiv.Perm (Fin K), ((Equiv.Perm.sign σ : ℤ) : ℝ) * D σ‖ < ε
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  have hsum : ‖∑ σ : Equiv.Perm (Fin K), ((Equiv.Perm.sign σ : ℤ) : ℝ) * D σ‖ ≤
      ∑ _σ : Equiv.Perm (Fin K), δ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [norm_mul, norm_permSign_real, one_mul]
    exact (hn σ x).le
  apply (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans_lt
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← mul_assoc]
  change A * δ < ε
  calc
    A * δ < (1 + A) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
    _ = ε := by unfold δ; field_simp

/-- Weak limits of the scalar laws can be passed through the determinant
tested against a compactly supported Schwartz function. -/
theorem tendsto_weakSplineDeterminant_of_scalar_laws {K : ℕ}
    {p : ℕ → Fin K → ProbabilityMeasure ℝ} {q : Fin K → ProbabilityMeasure ℝ}
    (h : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (q i)))
    (g : 𝓢(Fin K → ℝ, ℝ)) (hg : HasCompactSupport (g : (Fin K → ℝ) → ℝ)) :
    Tendsto (fun n => weakSplineDeterminant (fun i => (p n i : Measure ℝ)) g) atTop
      (𝓝 (weakSplineDeterminant (fun i => (q i : Measure ℝ)) g)) := by
  have htest (i : Fin K) : UniformSmoothTestApprox (X := fun _ => Unit)
      (fun n _ => p n i) (fun _ _ => q i) := by
    intro f hf hs ε hε
    let φ := (⟨⟨f, hf.continuous⟩, hs⟩ : C_c(ℝ, ℝ)).toBoundedContinuousFunction
    have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h i) φ
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
    intro _
    rw [dist_eq_norm] at hn
    exact hn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_uniform_weakSplineDeterminant
    (p := fun n (_ : Unit) => p n) (q := fun _ _ => q) htest g hg hε] with n hn
  exact (dist_eq_norm _ _).trans_lt (hn ())

/-- With total rank `n+K`, row `i` of the determinant uses the prefix
of rank `n+i+1`. The input coordinates are unscaled. -/
def splinePrefix {n K : ℕ} (b : Fin (n + K) → ℝ) (i : Fin K) :
    Fin (n + i.val + 1) → ℝ :=
  fun j => b ⟨j.val, by have hi := i.isLt; have hj := j.isLt; omega⟩

private theorem eventually_uniform_rankOneSpline_real {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ b : Fin N → ℝ,
      ‖(∫ w, g w ∂rankOneEmbeddedBoundary b) - (∫ w, g w ∂rankOneSpline b)‖ < ε := by
  let f : ℝ → ℂ := fun y => (g y : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hg
  have hfs : HasCompactSupport f := HasCompactSupport.comp_left hs Complex.ofReal_zero
  filter_upwards [eventually_uniform_rankOneSpline hf hfs hε] with N hN
  intro b
  have h := hN b
  simp only [f, integral_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real] at h
  exact h

/-- The comparison of the two normalized weak determinant expressions
in Theorem 2.39, before identifying the finite expression with the
symmetrized orbital transition law. -/
theorem eventually_uniform_splinePrefixDeterminant (K : ℕ)
    {g : (Fin K → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : Fin (n + K) → ℝ,
      ‖weakSplineDeterminant (fun i => rankOneEmbeddedBoundary (splinePrefix b i))
          (vandermondeTest hg hs) -
        weakSplineDeterminant (fun i => rankOneSpline (splinePrefix b i))
          (vandermondeTest hg hs)‖ < ε := by
  let X := fun n => Fin (n + K) → ℝ
  let p (n : ℕ) (b : X n) (i : Fin K) :=
    (rankOneEmbeddedBoundary (splinePrefix b i)).toProbabilityMeasure
  let q (n : ℕ) (b : X n) (i : Fin K) :=
    (rankOneSpline (splinePrefix b i)).toProbabilityMeasure
  have h (i : Fin K) : UniformSmoothTestApprox (fun n b => p n b i) (fun n b => q n b i) := by
    intro f hf hfs e he
    have htop : Tendsto (fun n : ℕ => n + i.val + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => show n ≤ n + i.val + 1 by omega) tendsto_id
    filter_upwards [htop.eventually (eventually_uniform_rankOneSpline_real hf hfs he)] with n hn
    intro b
    exact hn (splinePrefix b i)
  have hc : HasCompactSupport (vandermondeTest hg hs : (Fin K → ℝ) → ℝ) :=
    HasCompactSupport.mul_left (f := descendingVandermonde) hs
  exact eventually_uniform_weakSplineDeterminant (p := p) (q := q) h _ hc hε

end ISDE.Approximation
