module

public import OrbitalBeta.Foundations.DunklWordAction
public import OrbitalBeta.Foundations.DunklAnalyticLinearity

/-! Ordered actual Dunkl derivatives of finite C1 joint eigenfamilies.
Each use of integral-operator linearity has actual differentiability and
continuous-derivative hypotheses. No linearity on arbitrary functions is used. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A finite combination of actual C1 joint eigenfunctions remains a
displayed finite combination after one actual global integral Dunkl operator. -/
theorem dunklAnalytic_finset_eigenCombination {ι : Type*}
    (κ : ℝ) (s : Finset ι) (F : ι → (σ → ℂ) → ℂ)
    (A : ι → σ → ℂ) (c : ι → ℂ)
    (hF : ∀ e ∈ s, Differentiable ℂ (F e))
    (hdF : ∀ e ∈ s, Continuous (fun z => fderiv ℂ (F e) z))
    (hEigen : ∀ e ∈ s, ∀ i z, dunklAnalytic κ i (F e) z = A e i * F e z)
    (i : σ) (z : σ → ℂ) :
    dunklAnalytic κ i (fun v => ∑ e ∈ s, c e * F e v) z =
      ∑ e ∈ s, c e * A e i * F e z := by
  rw [dunklAnalytic_finsetSum κ i s (fun e v => c e * F e v)
    (fun e he => (hF e he).const_mul (c e))
    (fun e he => continuous_fderiv_const_mul _ (hF e he) (hdF e he) (c e))]
  apply Finset.sum_congr rfl
  intro e he
  rw [dunklAnalytic_const_mul κ i _ (hF e he), hEigen e he]
  ring

/-- Every ordered word acts spectrally on an actual finite C1 joint
eigenfamily, including collisions. The suffix is explicitly identified with
another finite combination before the next derivative is taken. -/
theorem dunklAnalyticWord_finset_eigenCombination {ι : Type*}
    (κ : ℝ) (s : Finset ι) (F : ι → (σ → ℂ) → ℂ)
    (A : ι → σ → ℂ) (c : ι → ℂ)
    (hF : ∀ e ∈ s, Differentiable ℂ (F e))
    (hdF : ∀ e ∈ s, Continuous (fun z => fderiv ℂ (F e) z))
    (hEigen : ∀ e ∈ s, ∀ i z, dunklAnalytic κ i (F e) z = A e i * F e z)
    (w : List σ) (z : σ → ℂ) :
    dunklAnalyticWord κ w (fun v => ∑ e ∈ s, c e * F e v) z =
      ∑ e ∈ s, c e * (w.map (A e)).prod * F e z := by
  induction w generalizing c z with
  | nil => simp [dunklAnalyticWord]
  | cons i w ih =>
    have hfun : dunklAnalyticWord κ w (fun v => ∑ e ∈ s, c e * F e v) =
        fun v => ∑ e ∈ s, (c e * (w.map (A e)).prod) * F e v := by
      funext v
      exact ih c v
    change dunklAnalytic κ i
      (dunklAnalyticWord κ w (fun v => ∑ e ∈ s, c e * F e v)) z = _
    rw [hfun, dunklAnalytic_finset_eigenCombination κ s F A
      (fun e => c e * (w.map (A e)).prod) hF hdF hEigen]
    apply Finset.sum_congr rfl
    intro e he
    simp only [List.map_cons, List.prod_cons]
    ring

/-- A single actual C1 joint eigenfunction satisfies the spectral equation
for every ordered word of global integral Dunkl operators. -/
theorem dunklAnalyticWord_eigenfunction (κ : ℝ) (f : (σ → ℂ) → ℂ)
    (a : σ → ℂ) (hf : Differentiable ℂ f)
    (hdf : Continuous (fun z => fderiv ℂ f z))
    (hEigen : ∀ i z, dunklAnalytic κ i f z = a i * f z)
    (w : List σ) (z : σ → ℂ) :
    dunklAnalyticWord κ w f z = (w.map a).prod * f z := by
  have h := dunklAnalyticWord_finset_eigenCombination κ ({()} : Finset Unit)
    (fun _ => f) (fun _ => a) (fun _ => 1)
    (fun _ _ => hf) (fun _ _ => hdf) (fun _ _ => hEigen) w z
  simpa using h

/-- The raw support-sum polynomial action is spectral on every actual
finite C1 joint eigenfamily. This concerns the actual function operator,
with no restriction of an unknown function to a chosen span. -/
theorem dunklAnalyticPolynomial_finset_eigenCombination {ι : Type*}
    (κ : ℝ) (s : Finset ι) (F : ι → (σ → ℂ) → ℂ)
    (A : ι → σ → ℂ) (c : ι → ℂ)
    (hF : ∀ e ∈ s, Differentiable ℂ (F e))
    (hdF : ∀ e ∈ s, Continuous (fun z => fderiv ℂ (F e) z))
    (hEigen : ∀ e ∈ s, ∀ i z, dunklAnalytic κ i (F e) z = A e i * F e z)
    (p : MvPolynomial σ ℂ) (z : σ → ℂ) :
    dunklAnalyticPolynomial κ p (fun v => ∑ e ∈ s, c e * F e v) z =
      ∑ e ∈ s, c e * MvPolynomial.eval (A e) p * F e z := by
  rw [dunklAnalyticPolynomial_apply]
  simp_rw [dunklAnalyticWord_finset_eigenCombination κ s F A c hF hdF hEigen,
    dunklMonomialWord_eval_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have heval : (∑ d ∈ p.support, p.coeff d *
      MvPolynomial.eval (A e) (MvPolynomial.monomial d 1)) = MvPolynomial.eval (A e) p := by
    simp_rw [MvPolynomial.eval_monomial, one_mul]
    exact (MvPolynomial.eval_eq (A e) p).symm
  calc
    _ = c e * (∑ d ∈ p.support, p.coeff d *
        MvPolynomial.eval (A e) (MvPolynomial.monomial d 1)) * F e z := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ = _ := by rw [heval]

/-- Every complex polynomial in the raw actual ordered Dunkl operators
acts on a single actual C1 joint eigenfunction by spectral evaluation. -/
theorem dunklAnalyticPolynomial_eigenfunction (κ : ℝ) (f : (σ → ℂ) → ℂ)
    (a : σ → ℂ) (hf : Differentiable ℂ f)
    (hdf : Continuous (fun z => fderiv ℂ f z))
    (hEigen : ∀ i z, dunklAnalytic κ i f z = a i * f z)
    (p : MvPolynomial σ ℂ) (z : σ → ℂ) :
    dunklAnalyticPolynomial κ p f z = MvPolynomial.eval a p * f z := by
  have h := dunklAnalyticPolynomial_finset_eigenCombination κ ({()} : Finset Unit)
    (fun _ => f) (fun _ => a) (fun _ => 1)
    (fun _ _ => hf) (fun _ _ => hdf) (fun _ _ => hEigen) p z
  simpa using h

end OrbitalBeta.Foundations
