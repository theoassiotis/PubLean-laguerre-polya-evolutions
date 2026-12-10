module

public import OrbitalBeta.Foundations.FiniteOrbital
public import OrbitalBeta.Foundations.TraceMoments

/-! Actual bottom marginals and polynomial prerequisites for the finite
orbital law. The all-level Dirichlet identification is not asserted here. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace OrbitalBeta.Foundations
open Draft

def bottomValue : (n : ℕ) → OrbitalPrefix (n+1) → ℝ
  | 0, p => p.2.val 0
  | n+1, p => bottomValue n p.1

lemma measurable_bottomValue : ∀ n, Measurable (bottomValue n)
  | 0 => (measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_snd)
  | n+1 => (measurable_bottomValue n).comp measurable_fst

def finiteBottomKernel (θ : Theta) (n : ℕ) : Kernel (Row (n+1)) ℝ :=
  (orbitalBetaPrefix θ n).map (bottomValue n)

instance finiteBottomKernel_isMarkov (θ : Theta) (n : ℕ) :
    IsMarkovKernel (finiteBottomKernel θ n) :=
  Kernel.IsMarkovKernel.map _ (measurable_bottomValue n)

lemma finiteBottomKernel_apply (θ : Theta) (n : ℕ) (b : Row (n+1)) :
    finiteBottomKernel θ n b =
      Measure.map (bottomValue n) (orbitalBetaPrefix θ n b) :=
  Kernel.map_apply _ (measurable_bottomValue n) b

lemma finiteBottomKernel_zero (θ : Theta) (b : Row 1) :
    finiteBottomKernel θ 0 b = Measure.dirac (b.val 0) := by
  rw [finiteBottomKernel_apply]
  change Measure.map (bottomValue 0) (Measure.dirac ((),b)) = _
  rw [Measure.map_dirac' (measurable_bottomValue 0)]
  rfl

lemma finiteBottomKernel_succ (θ : Theta) (n : ℕ) :
    finiteBottomKernel θ (n+1) = finiteBottomKernel θ n ∘ₖ OrbitalBeta.dixonAnderson θ n := by
  unfold finiteBottomKernel orbitalBetaPrefix
  change (finiteOrbital (OrbitalBeta.dixonAnderson θ) (n+1)).map (bottomValue n ∘ Prod.fst) = _
  rw [Kernel.map_comp_right _ measurable_fst (measurable_bottomValue n),
    finiteOrbital_lower, Kernel.map_comp]

lemma dirichletWeights_map_perm (N : ℕ) (t : PositiveTheta) (e : Equiv.Perm (Fin N)) :
    Measure.map (fun w : Fin N → ℝ => w ∘ e) (dirichletWeights N t) =
      dirichletWeights N t := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  have hpi : Measure.map (fun g : Fin N → ℝ => g ∘ e)
      (Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)) =
      Measure.pi (fun _ : Fin N => gammaMeasure t.val 1) := by
    have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) e.symm :
        (Fin N → ℝ) → (Fin N → ℝ)) = (fun g => g ∘ e) := by
      funext g j
      simpa only [Equiv.symm_apply_apply, Function.comp_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => ℝ) g (e j))
    simpa only [he] using
      (measurePreserving_piCongrLeft (fun _ : Fin N => gammaMeasure t.val 1) e.symm).map_eq
  unfold dirichletWeights
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext g j
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp e g]

lemma finiteBottomKernel_one_map_rowSum (θ : Theta) (b : Row 2) :
    finiteBottomKernel θ 1 b =
      Measure.map rowSum (OrbitalBeta.dixonAnderson θ 0 b) := by
  have hm : Measurable (fun p : OrbitalPrefix 2 => p.1.2) := measurable_snd.comp measurable_fst
  have hpred : Measure.map (fun p : OrbitalPrefix 2 => p.1.2)
      (orbitalBetaPrefix θ 1 b) = OrbitalBeta.dixonAnderson θ 0 b := by
    rw [← Kernel.map_apply _ hm, orbitalBetaPrefix, finiteOrbital_predecessor]
  rw [← hpred, Measure.map_map (measurable_rowSum 1) hm,
    finiteBottomKernel_apply]
  congr 1
  funext p
  simp only [bottomValue, rowSum, Fin.sum_univ_one, Function.comp_apply]

/-- Exact bottom Dirichlet law at the first level (one upper coordinate). -/
theorem finiteBottomKernel_zero_dirichlet (t : PositiveTheta) (b : Row 1) :
    finiteBottomKernel (.finite t) 0 b =
      Measure.map (weightedTrace b.val) (dirichletWeights 1 t) := by
  rw [finiteBottomKernel_zero]
  have he : weightedTrace b.val =ᵐ[dirichletWeights 1 t] (fun _ => b.val 0) := by
    filter_upwards [dirichletWeights_ae_sum (by omega : 0 < 1) t] with w hw
    simp only [Fin.sum_univ_one] at hw
    simp only [weightedTrace, Fin.sum_univ_one, hw, one_mul]
  rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]

/-- Exact bottom Dirichlet law at the first genuine deletion step, including ties. -/
theorem finiteBottomKernel_one_dirichlet (t : PositiveTheta) (b : Row 2) :
    finiteBottomKernel (.finite t) 1 b =
      Measure.map (weightedTrace b.val) (dirichletWeights 2 t) := by
  let F : ℝ → ℝ := fun x => rowSum b - x
  have hleft : Measure.map F
      (Measure.map (fun a : Row 1 => rowSum b - rowSum a)
        (OrbitalBeta.dixonAnderson (.finite t) 0 b)) =
        Measure.map rowSum (OrbitalBeta.dixonAnderson (.finite t) 0 b) := by
    rw [Measure.map_map (by fun_prop) (measurable_lostTrace b)]
    congr 1
    funext a
    dsimp [F]
    ring
  rw [finiteBottomKernel_one_map_rowSum, ← hleft,
    dixonAnderson_map_trace]
  change Measure.map F (Measure.map (weightedTrace b.val) (dirichletWeights 2 t)) = _
  rw [Measure.map_map (by fun_prop) (measurable_weightedTrace b.val)]
  have he : (F ∘ weightedTrace b.val) =ᵐ[dirichletWeights 2 t]
      (weightedTrace b.val ∘ (fun w : Fin 2 → ℝ => w ∘ Fin.revPerm)) := by
    filter_upwards [dirichletWeights_ae_sum (by omega : 0 < 2) t] with w hw
    simp only [Fin.sum_univ_two] at hw
    simp only [Function.comp_apply, F, weightedTrace, rowSum, Fin.sum_univ_two,
      Fin.revPerm_apply]
    norm_num [Fin.rev] at *
    have h0 := congrArg (fun z : ℝ => z * b.val 0) hw
    have h1 := congrArg (fun z : ℝ => z * b.val 1) hw
    nlinarith
  rw [Measure.map_congr he, ← Measure.map_map (measurable_weightedTrace b.val) (by fun_prop),
    dirichletWeights_map_perm]

lemma integrable_deletionCoefficients (N : ℕ) (t : PositiveTheta) (b : Row (N+1)) (k : ℕ) :
    Integrable (fun w => deletionCoefficients b w k) (dirichletWeights (N+1) t) := by
  simp only [deletionCoefficients, deletionPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul]
  apply integrable_finsetSum
  intro j _
  have h := integrable_coordinate_pow_dirichletWeights (Nat.succ_pos N) t j 1
  simpa only [pow_one] using h.mul_const
    ((∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b.val l))).coeff k)

lemma integrable_rowCoefficients_dixonAnderson (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) (k : ℕ) :
    Integrable (fun a => rowCoefficients a k) (OrbitalBeta.dixonAnderson (.finite t) n b) := by
  have hmap := ((OrbitalBeta.dixonAnderson_spec (.finite t)).2 n b).2
  have hm : Integrable (fun c : ℕ → ℝ => c k)
      (Measure.map rowCoefficients (OrbitalBeta.dixonAnderson (.finite t) n b)) := by
    rw [hmap]
    exact (integrable_map_measure (measurable_pi_apply k).aestronglyMeasurable
      (measurable_deletionCoefficients b).aemeasurable).mpr
        (integrable_deletionCoefficients (n+1) t b k)
  exact (integrable_map_measure (measurable_pi_apply k).aestronglyMeasurable
    (measurable_rowCoefficients (n+1)).aemeasurable).mp hm

lemma integral_deletionCoefficients (N : ℕ) (t : PositiveTheta) (b : Row (N+1)) (k : ℕ) :
    (∫ w, deletionCoefficients b w k ∂dirichletWeights (N+1) t) =
      ((k+1:ℕ):ℝ) / ((N+1:ℕ):ℝ) * rowCoefficients b (k+1) := by
  have hi (j : Fin (N+1)) : Integrable
      (fun w : Fin (N+1) → ℝ => w j *
        (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b.val l))).coeff k)
      (dirichletWeights (N+1) t) := by
    have h := integrable_coordinate_pow_dirichletWeights (Nat.succ_pos N) t j 1
    simpa only [pow_one] using h.mul_const _
  simp only [deletionCoefficients, deletionPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul]
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  simp_rw [integral_mul_const, integral_coordinate_dirichletWeights (Nat.succ_pos N) t]
  have h := congrArg (fun p : Polynomial ℝ => p.coeff k)
    (deletionPolynomial_uniform_eq_derivative b)
  simp only [deletionPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_derivative] at h
  rw [h]
  unfold rowCoefficients
  push_cast
  ring

/-- The actual link expectation of every polynomial coefficient is normalized differentiation.
This linear identity alone does not identify arbitrary powers of the bottom coordinate. -/
theorem integral_rowCoefficients_dixonAnderson (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) (k : ℕ) :
    (∫ a, rowCoefficients a k ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      ((k+1:ℕ):ℝ) / ((n+2:ℕ):ℝ) * rowCoefficients b (k+1) := by
  have hmap := ((OrbitalBeta.dixonAnderson_spec (.finite t)).2 n b).2
  have h := congrArg (fun μ : Measure (ℕ → ℝ) => ∫ c, c k ∂μ) hmap
  rw [integral_map (measurable_rowCoefficients (n+1)).aemeasurable
    (measurable_pi_apply k).aestronglyMeasurable,
    integral_map (measurable_deletionCoefficients b).aemeasurable
    (measurable_pi_apply k).aestronglyMeasurable] at h
  exact h.trans (integral_deletionCoefficients (n+1) t b k)

end OrbitalBeta.Foundations
