module

public import OrbitalBeta.Foundations.SymmetricDunklTransform
public import OrbitalBeta.Foundations.DunklTaylorSumProperties

/-! Complex radial self-duality for two real spectral vectors. In particular,
the actual unit-bounded imaginary-axis symmetric kernel is symmetric in its
two real inputs. No arbitrary-complex spectral family or inversion is assumed. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem dunklTaylorSum_complex_radial_swap (κ : ℝ) (hκ : 0 ≤ κ)
    (a b : σ → ℝ) (c : ℂ) :
    dunklTaylorSum κ hκ a (c • (fun i => (b i : ℂ))) =
      dunklTaylorSum κ hκ b (c • (fun i => (a i : ℂ))) := by
  apply tsum_congr
  intro n
  rw [dunklHomogeneousTaylorEval_smul_variables, dunklHomogeneousTaylorEval_smul_variables]
  congr 1
  unfold dunklHomogeneousTaylorEval
  have hab := congrArg (fun r : ℝ => (r : ℂ)) (dunklHomogeneousTaylor_eval_swap κ hκ a b n)
  have he (v : σ → ℝ) (p : MvPolynomial σ ℝ) :
      ((MvPolynomial.eval v p : ℝ) : ℂ) =
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => (v i : ℂ)) p := by
    simpa only [MvPolynomial.eval₂_id, MvPolynomial.map_id, Complex.coe_algebraMap,
      Function.comp_def] using
      MvPolynomial.eval₂_comp_right (algebraMap ℝ ℂ) (RingHom.id ℝ) v p
  rw [he, he] at hab
  exact hab

theorem symmetricDunklTaylorSum_complex_radial_swap (κ : ℝ) (hκ : 0 ≤ κ)
    (a b : σ → ℝ) (c : ℂ) :
    symmetricDunklTaylorSum κ hκ a (c • (fun i => (b i : ℂ))) =
      symmetricDunklTaylorSum κ hκ b (c • (fun i => (a i : ℂ))) := by
  rw [symmetricDunklTaylorSum_eq_average_variables κ hκ b]
  unfold symmetricDunklTaylorSum
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  exact dunklTaylorSum_complex_radial_swap κ hκ (a ∘ e) b c

theorem symmetricDunklImaginaryTest_swap (κ : ℝ) (hκ : 0 ≤ κ)
    (a b : σ → ℝ) :
    symmetricDunklImaginaryTest κ hκ a b = symmetricDunklImaginaryTest κ hκ b a := by
  exact symmetricDunklTaylorSum_complex_radial_swap κ hκ b a Complex.I

end OrbitalBeta.Foundations
