module

public import OrbitalBeta.Foundations.DunklTaylorSum
public import OrbitalBeta.Foundations.DunklTaylorCovariance
public import OrbitalBeta.Foundations.DunklTaylorDuality

/-! Normalization, covariance, real self-duality and scaling of the actual
normally convergent Dunkl Taylor sum. These are properties of the constructed
sum; no orbital or Bessel identification is asserted. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

@[simp] theorem dunklHomogeneousTaylorEval_zero_degree (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (z : σ → ℂ) : dunklHomogeneousTaylorEval κ hκ a 0 z = 1 := by
  simp [dunklHomogeneousTaylorEval]

@[simp] theorem dunklHomogeneousTaylorEval_zero_variables (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) :
    dunklHomogeneousTaylorEval κ hκ a n (0 : σ → ℂ) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n; simp
  · simp [dunklHomogeneousTaylorEval, eval₂_zero_apply, constantCoeff_eq,
      dunklHomogeneousTaylor, coeff_homogeneousComponent, hn, Ne.symm hn]

@[simp] theorem dunklTaylorSum_zero_variables (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) : dunklTaylorSum κ hκ a (0 : σ → ℂ) = 1 := by
  simp [dunklTaylorSum]

@[simp] theorem dunklHomogeneousTaylorEval_zero_spectrum (κ : ℝ) (hκ : 0 ≤ κ)
    (n : ℕ) (z : σ → ℂ) :
    dunklHomogeneousTaylorEval κ hκ (0 : σ → ℝ) n z = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n; simp
  · simp [dunklHomogeneousTaylorEval,
      dunklHomogeneousTaylor_zero_spectrum κ hκ n (Nat.pos_of_ne_zero hn), hn]

@[simp] theorem dunklTaylorSum_zero_spectrum (κ : ℝ) (hκ : 0 ≤ κ)
    (z : σ → ℂ) : dunklTaylorSum κ hκ (0 : σ → ℝ) z = 1 := by
  simp [dunklTaylorSum]

/-- Exact variable/inverse-spectral permutation covariance of the constructed sum. -/
theorem dunklTaylorSum_permutation (κ : ℝ) (hκ : 0 ≤ κ)
    (e : Equiv.Perm σ) (a : σ → ℝ) (z : σ → ℂ) :
    dunklTaylorSum κ hκ (a ∘ e.symm) z = dunklTaylorSum κ hκ a (z ∘ e) := by
  apply tsum_congr
  intro n
  unfold dunklHomogeneousTaylorEval
  rw [← dunklHomogeneousTaylor_rename κ hκ e a n, eval₂_rename]

/-- Simultaneous inverse permutations preserve both arguments of the constructed sum. -/
theorem dunklTaylorSum_permutation_both (κ : ℝ) (hκ : 0 ≤ κ)
    (e : Equiv.Perm σ) (a : σ → ℝ) (z : σ → ℂ) :
    dunklTaylorSum κ hκ (a ∘ e.symm) (z ∘ e.symm) = dunklTaylorSum κ hκ a z := by
  rw [dunklTaylorSum_permutation]
  congr 1
  funext i
  simp

/-- At real evaluation points, the actual normally convergent sum is self-dual. -/
theorem dunklTaylorSum_real_eval_swap (κ : ℝ) (hκ : 0 ≤ κ)
    (a b : σ → ℝ) :
    dunklTaylorSum κ hκ a (fun i => (b i : ℂ)) =
      dunklTaylorSum κ hκ b (fun i => (a i : ℂ)) := by
  apply tsum_congr
  intro n
  unfold dunklHomogeneousTaylorEval
  have hab := congrArg (fun r : ℝ => (r : ℂ)) (dunklHomogeneousTaylor_eval_swap κ hκ a b n)
  have he (c : σ → ℝ) (p : MvPolynomial σ ℝ) :
      ((eval c p : ℝ) : ℂ) = eval₂ (algebraMap ℝ ℂ) (fun i => (c i : ℂ)) p := by
    simpa only [eval₂_id, map_id, Complex.coe_algebraMap, Function.comp_def] using
      eval₂_comp_right (algebraMap ℝ ℂ) (RingHom.id ℝ) c p
  rw [he, he] at hab
  exact hab

/-- Complex radial scaling acts on each actual homogeneous term by its degree. -/
theorem dunklHomogeneousTaylorEval_smul_variables (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) (z : σ → ℂ) (r : ℂ) :
    dunklHomogeneousTaylorEval κ hκ a n (r • z) =
      r^n*dunklHomogeneousTaylorEval κ hκ a n z := by
  exact dunklHomogeneousTaylor_eval₂Hom_smul κ hκ a n z r

/-- Real spectral scaling may be transferred exactly to complex evaluation variables. -/
theorem dunklTaylorSum_spectral_smul (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (z : σ → ℂ) (r : ℝ) :
    dunklTaylorSum κ hκ (r • a) z = dunklTaylorSum κ hκ a ((r : ℂ) • z) := by
  apply tsum_congr
  intro n
  rw [dunklHomogeneousTaylorEval_smul_variables]
  unfold dunklHomogeneousTaylorEval
  rw [dunklHomogeneousTaylor_spectral_smul]
  change eval₂Hom (algebraMap ℝ ℂ) z (r^n • dunklHomogeneousTaylor κ hκ a n) = _
  rw [eval₂Hom_smul]
  simp only [map_pow, smul_eq_mul]
  rfl

end OrbitalBeta.Foundations
