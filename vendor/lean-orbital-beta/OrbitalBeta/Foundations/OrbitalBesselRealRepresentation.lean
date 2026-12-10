module

public import OrbitalBeta.Foundations.DixonAndersonBesselBranching
public import OrbitalBeta.Foundations.DunklKernelTranslation
public import OrbitalBeta.Foundations.FiniteJointLaplaceBounds
public import OrbitalBeta.Foundations.FiniteDiagonalMoments

/-! Actual all-rank finite orbital representation of the constructed symmetric
kernel for real spectral arguments and real signed weak upper rows. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- The actual backward integral recursion, for complex-valued observables. -/
theorem integral_complex_orbitalBetaPrefix_succ (t : PositiveTheta) (n : ℕ) (b : Row (n+2))
    (f : OrbitalPrefix (n+2) → ℂ) (hf : Measurable f)
    (hi : Integrable f (orbitalBetaPrefix (.finite t) (n+1) b)) :
    (∫ p, f p ∂orbitalBetaPrefix (.finite t) (n+1) b) =
      ∫ a, ∫ p, f (p,b) ∂orbitalBetaPrefix (.finite t) n a
        ∂OrbitalBeta.dixonAnderson (.finite t) n b := by
  change (∫ p, f p ∂finiteOrbital (OrbitalBeta.dixonAnderson (.finite t)) (n+1) b) = _
  rw [finiteOrbital_succ_apply]
  have him : Integrable (fun p => f (p,b))
      ((finiteOrbital (OrbitalBeta.dixonAnderson (.finite t)) n ∘ₖ
        OrbitalBeta.dixonAnderson (.finite t) n) b) := by
    rw [orbitalBetaPrefix, finiteOrbital_succ_apply] at hi
    exact (integrable_map_measure hf.aestronglyMeasurable
      (measurable_id.prodMk measurable_const).aemeasurable).mp hi
  rw [integral_map (φ := fun p : OrbitalPrefix (n+1) => (p,b))
    (f := f) (measurable_id.prodMk measurable_const).aemeasurable hf.aestronglyMeasurable,
    Kernel.integral_comp him]
  rfl

/-- Trace telescoping gives the exact centered last-coordinate recursion of
the actual exponential integrand, pointwise on every prefix. -/
theorem finiteJointDiagonalIntegrand_succ (n : ℕ) (z : Fin (n+2) → ℂ)
    (p : OrbitalPrefix (n+1)) (b : Row (n+2)) :
    finiteJointDiagonalIntegrand le_rfl z (p,b) =
      Complex.exp (z (Fin.last (n+1)) * (rowSum b : ℂ)) *
        finiteJointDiagonalIntegrand le_rfl
          (fun i : Fin (n+1) => z i.castSucc-z (Fin.last (n+1))) p := by
  have hs : (∑ i : Fin (n+1), (prefixDiagonal n i p : ℂ)) = (rowSum p.2 : ℂ) := by
    exact_mod_cast sum_prefixDiagonal n p
  unfold finiteJointDiagonalIntegrand
  simp only [Fin.castLE_rfl]
  rw [Fin.sum_univ_castSucc]
  simp only [id_eq, prefixDiagonal_castSucc, prefixDiagonal_last, Complex.ofReal_sub]
  rw [← Complex.exp_add]
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  ring

/-- The actual full joint Laplace transform satisfies its centered backward
recursion at every complex argument. Integrability is supplied by the actual
finite-prefix exponential bound. -/
theorem finiteJointDiagonalLaplace_succ (t : PositiveTheta) (n : ℕ) (b : Row (n+2))
    (z : Fin (n+2) → ℂ) :
    finiteJointDiagonalLaplace t (n+1) (n+2) b le_rfl z =
      Complex.exp (z (Fin.last (n+1)) * (rowSum b : ℂ)) *
        ∫ a : Row (n+1), finiteJointDiagonalLaplace t n (n+1) a le_rfl
          (fun i => z i.castSucc-z (Fin.last (n+1)))
          ∂OrbitalBeta.dixonAnderson (.finite t) n b := by
  unfold finiteJointDiagonalLaplace
  rw [integral_complex_orbitalBetaPrefix_succ t n b _
    (continuous_finiteJointDiagonalIntegrand le_rfl z).measurable
    (integrable_finiteJointDiagonalIntegrand t (n+1) (n+2) b le_rfl z)]
  have hf : (fun p : OrbitalPrefix (n+1) => finiteJointDiagonalIntegrand le_rfl z (p,b)) =
      fun p => Complex.exp (z (Fin.last (n+1)) * (rowSum b : ℂ)) *
        finiteJointDiagonalIntegrand le_rfl
          (fun i : Fin (n+1) => z i.castSucc-z (Fin.last (n+1))) p :=
    funext (fun p => finiteJointDiagonalIntegrand_succ n z p b)
  simp_rw [hf, integral_const_mul]

/-- Actual finite orbital representation for ALL real spectra, ALL finite
positive theta, and ALL signed weak upper rows, with no representation premise. -/
theorem finiteJointDiagonalLaplace_real_eq_symmetricDunklTaylorSum (t : PositiveTheta) :
    ∀ (n : ℕ) (b : Row (n+1)) (a : Fin (n+1) → ℝ),
    finiteJointDiagonalLaplace t n (n+1) b le_rfl (fun i => (a i : ℂ)) =
      symmetricDunklTaylorSum t.val t.property.le a (fun i => (b.val i : ℂ)) := by
  intro n
  induction n with
  | zero =>
      intro b a
      have ha : a = fun _ : Fin 1 => a 0 := by
        funext i
        exact congrArg a (Fin.eq_zero i)
      rw [ha, symmetricDunklTaylorSum_constant_spectrum]
      change (∫ p, finiteJointDiagonalIntegrand le_rfl (fun _ : Fin 1 => (a 0 : ℂ)) p
        ∂Measure.dirac ((),b)) = _
      rw [integral_dirac]
      simp [finiteJointDiagonalIntegrand, prefixDiagonal]
  | succ n ih =>
      intro b a
      let c := a (Fin.last (n+1))
      let d : Fin (n+1) → ℝ := fun i => a i.castSucc-c
      have ha : (fun i : Fin (n+2) => Fin.lastCases 0 d i+c) = a := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [c]
        · simp [d]
      rw [finiteJointDiagonalLaplace_succ]
      have hi : (fun y : Row (n+1) => finiteJointDiagonalLaplace t n (n+1) y le_rfl
          (fun i => (a i.castSucc : ℂ)-(a (Fin.last (n+1)) : ℂ))) =
          fun y => symmetricDunklTaylorSum t.val t.property.le d (fun i => (y.val i : ℂ)) := by
        funext y
        simpa only [d, c, Complex.ofReal_sub] using ih y d
      rw [hi, integral_symmetricDunklTaylorSum_dixonAnderson]
      have ht := symmetricDunklTaylorSum_translate_spectrum t.val t.property.le
        (Fin.lastCases 0 d) c (fun i => (b.val i : ℂ))
      rw [ha] at ht
      simpa only [c, rowSum, Complex.ofReal_sum] using ht.symm

end OrbitalBeta.Foundations
