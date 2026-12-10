import ISDE.Intertwiners.HaarUnitaryGaussian
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Scalar polar integration gives Gamma(shape one, rate one) at half the squared radius, and the exact iid vector identity gives the Haar–Dirichlet principal-corner law.

The polar and Haar computations follow the bundled `OV` Gaussian and Dirichlet interfaces. 
-/

/-! Source module `OV.GaussianGammaReduction`. -/


open Matrix MeasureTheory ProbabilityTheory Finset Set WithLp

namespace OV.MatrixModel

noncomputable def halfSquaredCoordinates {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) : Fin N → ℝ :=
  fun i => ‖v i‖ ^ 2 / 2

theorem measurable_halfSquaredCoordinates (N : ℕ) : Measurable (@halfSquaredCoordinates N) :=
  Measurable.of_eval (fun i => (((PiLp.continuous_apply 2 _ i).norm.pow 2).div_const 2).measurable)

theorem squared_normalizedVector {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    squaredCoordinates (normalizedVector v) i = ‖v i‖ ^ 2 / ‖v‖ ^ 2 := by
  simp only [squaredCoordinates, normalizedVector, PiLp.smul_apply, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow, div_eq_mul_inv]
  ring

theorem squared_normalizedVector_eq_gammaNormalization {N : ℕ}
    (v : EuclideanSpace ℂ (Fin (N + 1))) (hv : ∀ i, v i ≠ 0) :
    squaredCoordinates (normalizedVector v) = (Orbital.normalizeGammaVector (halfSquaredCoordinates v)).val := by
  have hp : ∀ i, 0 < halfSquaredCoordinates v i := by
    intro i
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (hv i))) (by norm_num)
  have hv0 : v ≠ 0 := by
    intro h
    exact hv 0 (by rw [h]; rfl)
  rw [Orbital.normalizeGammaVector_of_pos hp]
  funext i
  rw [squared_normalizedVector]
  change ‖v i‖ ^ 2 / ‖v‖ ^ 2 = (‖v i‖ ^ 2 / 2) / (∑ j, ‖v j‖ ^ 2 / 2)
  rw [← sum_div, ← EuclideanSpace.norm_sq_eq]
  field_simp

/-- The precise remaining Gaussian identity; it includes independence of all
the squared coordinates, rather than just their individual marginal laws. -/
def GaussianSquaredGamma : Prop := ∀ N,
  (stdGaussian (EuclideanSpace ℂ (Fin (N + 1)))).map halfSquaredCoordinates = Orbital.gammaVector N 1

theorem normalizedGaussian_sq_of_gaussianSquaredGamma (hG : GaussianSquaredGamma) (N : ℕ) :
    (normalizedGaussian (N + 1)).map squaredCoordinates =
      (Orbital.symmetricDirichlet N 1).map Subtype.val := by
  have hpos : MeasurableSet {u : Fin (N + 1) → ℝ | ∀ i, 0 < u i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
  have hp : ∀ᵐ v ∂stdGaussian (EuclideanSpace ℂ (Fin (N + 1))),
      ∀ i, 0 < halfSquaredCoordinates v i := by
    have ha : ∀ᵐ u ∂(stdGaussian (EuclideanSpace ℂ (Fin (N + 1)))).map halfSquaredCoordinates,
        ∀ i, 0 < u i := by
      rw [hG N]
      exact Orbital.gammaVector_ae_pos N zero_lt_one
    exact (ae_map_iff (measurable_halfSquaredCoordinates _).aemeasurable hpos).mp ha
  rw [normalizedGaussian, Measure.map_map (measurable_squaredCoordinates _) (measurable_normalizedVector _),
    Orbital.symmetricDirichlet, Measure.map_map measurable_subtype_coe (Orbital.measurable_normalizeGammaVector _),
    ← hG N, Measure.map_map
      (measurable_subtype_coe.comp (Orbital.measurable_normalizeGammaVector _))
      (measurable_halfSquaredCoordinates _)]
  apply Measure.map_congr
  filter_upwards [hp] with v hv
  apply squared_normalizedVector_eq_gammaNormalization
  intro i hi
  have h := hv i
  simp only [halfSquaredCoordinates, hi, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at h
  exact lt_irrefl _ h

theorem haarRowDirichlet_of_gaussianSquaredGamma (hG : GaussianSquaredGamma) : HaarRowDirichlet := by
  intro N
  have hs : MeasurableSet {d : Fin (N + 1) → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j, d j = 1} := by
    change MeasurableSet ({d : Fin (N + 1) → ℝ | ∀ j, 0 ≤ d j} ∩ {d | ∑ j, d j = 1})
    apply MeasurableSet.inter
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun j => measurableSet_le measurable_const (measurable_pi_apply j))
    · exact (isClosed_eq (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const).measurableSet
  have he : MeasurableEmbedding (Subtype.val : Orbital.Weights N → Fin (N + 1) → ℝ) :=
    MeasurableEmbedding.subtype_coe hs
  apply he.map_injective
  rw [Measure.map_map measurable_subtype_coe (measurable_rowWeights N (Fin.last N))]
  exact (haar_row_sq_eq_normalizedGaussian N (Fin.last N)).trans
    (normalizedGaussian_sq_of_gaussianSquaredGamma hG N)

end OV.MatrixModel


/-! Source module `OV.GaussianCoordinates`. -/


open Matrix MeasureTheory ProbabilityTheory Module WithLp Finset Set

namespace OV.MatrixModel

theorem map_pi_sigmaUncurry {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    (μ : (i : I) → J i → Measure ℝ) [∀ i j, IsProbabilityMeasure (μ i j)] :
    (Measure.pi (fun i => Measure.pi (μ i))).map
      (fun (x : (i : I) → J i → ℝ) (p : (i : I) × J i) => x p.1 p.2) =
        Measure.pi (fun p : (i : I) × J i => μ p.1 p.2) := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hm : Measurable (fun (x : (i : I) → J i → ℝ) (p : (i : I) × J i) => x p.1 p.2) :=
    measurable_sigmaUncurry
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun (x : (i : I) → J i → ℝ) (p : (i : I) × J i) => x p.1 p.2) ⁻¹'
      Set.univ.pi s = Set.univ.pi (fun i => Set.univ.pi (fun j => s ⟨i, j⟩)) := by
    ext x
    simp only [Set.mem_preimage, mem_univ_pi, Sigma.forall]
  rw [he, Measure.pi_pi]
  simp only [Measure.pi_pi, Fintype.prod_sigma]

theorem stdGaussian_complex_pi_finite (ι : Type*) [Fintype ι] :
    (Measure.pi (fun _ : ι => stdGaussian ℂ)).map (toLp 2) =
      stdGaussian (EuclideanSpace ℂ (ι)) := by
  classical
  let B := fun _ : ι => Complex.orthonormalBasisOneI
  let b := Pi.orthonormalBasis B
  let μ := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
  let f : (Fin 2 → ℝ) → ℂ := fun x => ∑ j, x j • Complex.orthonormalBasisOneI j
  have hf : Measurable f := by fun_prop
  have hscalar : μ.map f = stdGaussian ℂ :=
    (stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI).symm
  have hp := Measure.pi_map_pi (μ := fun _ : ι => μ) (f := fun _ => f)
    (fun _ : ι => hf.aemeasurable)
  change (Measure.pi (fun _ : ι => μ)).map (fun x i => f (x i)) =
    Measure.pi (fun _ : ι => μ.map f) at hp
  rw [hscalar] at hp
  have hmf : Measurable (fun x : ι → Fin 2 → ℝ => fun i => f (x i)) :=
    Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
  have hmu : Measurable (fun (x : ι → Fin 2 → ℝ) (p : (i : ι) × Fin 2) => x p.1 p.2) :=
    measurable_sigmaUncurry
  rw [← hp, Measure.map_map (PiLp.continuous_toLp 2 _).measurable hmf,
    stdGaussian_eq_map_pi_orthonormalBasis b,
    ← map_pi_sigmaUncurry (fun (_ : ι) (_ : Fin 2) => gaussianReal 0 1),
    Measure.map_map (by fun_prop) hmu]
  congr 1
  funext x
  apply (WithLp.equiv 2 (ι → ℂ)).injective
  funext i
  change f (x i) = (∑ p : (j : ι) × Fin 2, x p.1 p.2 • b p) i
  simp [b, B, Pi.orthonormalBasis_apply, Pi.single_apply, Fintype.sum_sigma, f,
    Finset.sum_add_distrib]

theorem stdGaussian_complex_pi (N : ℕ) :
    (Measure.pi (fun _ : Fin N => stdGaussian ℂ)).map (toLp 2) =
      stdGaussian (EuclideanSpace ℂ (Fin N)) := stdGaussian_complex_pi_finite (Fin N)

/-- Independence upgrades the scalar radial identity to the full Gamma vector
identity used by the Haar-row reduction. -/
theorem gaussianSquaredGamma_of_scalar
    (h : (stdGaussian ℂ).map (fun z : ℂ => ‖z‖ ^ 2 / 2) = gammaMeasure 1 1) :
    GaussianSquaredGamma := by
  intro N
  rw [← stdGaussian_complex_pi (N + 1),
    Measure.map_map (measurable_halfSquaredCoordinates _) (PiLp.continuous_toLp 2 _).measurable]
  have hm : Measurable (fun z : ℂ => ‖z‖ ^ 2 / 2) := continuous_norm.pow 2 |>.div_const 2 |>.measurable
  have he := Measure.pi_map_pi (μ := fun _ : Fin (N + 1) => stdGaussian ℂ)
    (f := fun _ (z : ℂ) => ‖z‖ ^ 2 / 2) (fun _ => hm.aemeasurable)
  rw [h] at he
  exact he

end OV.MatrixModel


/-! Source module `OV.ComplexGaussianDensity`. -/


open Matrix MeasureTheory ProbabilityTheory Module WithLp Finset Set
open scoped ENNReal

namespace OV.MatrixModel

theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
  have hm : Measurable (s.indicator (fun y => f (e.symm y))) :=
    (hf.comp e.symm.measurable).indicator hs
  rw [lintegral_map hm e.measurable]
  apply lintegral_congr
  intro x
  simp [Set.indicator, Set.mem_preimage]; rfl

theorem stdGaussian_complex_eq_prod : stdGaussian ℂ =
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Complex.measurableEquivRealProd.symm := by
  rw [← (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq,
    Measure.map_map Complex.measurableEquivRealProd.symm.measurable
      MeasurableEquiv.finTwoArrow.measurable,
    stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI]
  congr 1
  funext x
  simp [Complex.coe_orthonormalBasisOneI, Fin.sum_univ_two,
    Complex.measurableEquivRealProd, Complex.equivRealProdCLM_symm_apply]

noncomputable def complexGaussianPDF (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2) / 2))

theorem complexGaussianPDF_eq (z : ℂ) :
    gaussianPDF 0 1 z.re * gaussianPDF 0 1 z.im = complexGaussianPDF z := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z.re)]
  unfold complexGaussianPDF
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simpa only [Complex.normSq_apply, pow_two] using (Complex.normSq_eq_norm_sq z).symm
  have hπ : 0 < 2 * Real.pi := by positivity
  have hs := Real.sq_sqrt hπ.le
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 = (2 * Real.pi)⁻¹ := by
    rw [inv_pow, hs]
  calc
    _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
        (Real.exp (-(z.re ^ 2) / 2) * Real.exp (-(z.im ^ 2) / 2)) := by ring
    _ = _ := by
      rw [hc, ← Real.exp_add, hnorm]
      congr 2
      ring

theorem stdGaussian_complex_density : stdGaussian ℂ = volume.withDensity complexGaussianPDF := by
  rw [stdGaussian_complex_eq_prod]
  simp only [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
  have hm : Measurable (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  rw [prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    map_withDensity_equiv _ Complex.measurableEquivRealProd.symm hm]
  have he : (volume.prod volume : Measure (ℝ × ℝ)).map Complex.measurableEquivRealProd.symm =
      (volume : Measure ℂ) := by
    change (volume : Measure (ℝ × ℝ)).map Complex.measurableEquivRealProd.symm = _
    exact Complex.volume_preserving_equiv_real_prod.symm.map_eq
  rw [he]
  congr 1
  funext z
  exact complexGaussianPDF_eq z

end OV.MatrixModel


/-! Source module `OV.RadialSquare`. -/


open MeasureTheory Set
open scoped ENNReal

namespace OV.MatrixModel

theorem halfSquare_image_Ioi : (fun r : ℝ => r ^ 2 / 2) '' Set.Ioi 0 = Set.Ioi 0 := by
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact div_pos (sq_pos_of_pos (Set.mem_Ioi.mp hr)) (by norm_num)
  · intro ht
    change 0 < t at ht
    refine ⟨Real.sqrt (2 * t), Real.sqrt_pos.mpr (by positivity), ?_⟩
    change Real.sqrt (2 * t) ^ 2 / 2 = t
    rw [Real.sq_sqrt (by positivity)]
    ring

theorem lintegral_halfSquare (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * f (r ^ 2 / 2) = ∫⁻ t in Set.Ioi (0 : ℝ), f t := by
  have hd : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u ^ 2 / 2) r (Set.Ioi 0) r := by
    intro r _
    convert (((hasDerivAt_id r).pow 2).div_const 2).hasDerivWithinAt using 1 <;> simp
  have hi : InjOn (fun r : ℝ => r ^ 2 / 2) (Set.Ioi 0) := by
    intro r hr s hs he
    have hr0 : 0 < r := hr
    have hs0 : 0 < s := hs
    nlinarith
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi f
  rw [halfSquare_image_Ioi] at he
  calc
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal |r| * f (r ^ 2 / 2) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change ENNReal.ofReal r * f (r ^ 2 / 2) = ENNReal.ofReal |r| * f (r ^ 2 / 2)
      rw [abs_of_pos hr]
    _ = _ := he.symm

end OV.MatrixModel


/-! Source module `OV.ComplexRadial`. -/


open MeasureTheory Set
open scoped ENNReal

namespace OV.MatrixModel

theorem complex_halfSquare_lintegral {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : ℂ, f (‖z‖ ^ 2 / 2) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Set.Ioi (0 : ℝ), f t := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (p.1 ^ 2 / 2)) := by
    fun_prop
  calc
    _ = ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * f (p.1 ^ 2 / 2) := by
      rw [← Complex.lintegral_comp_polarCoord_symm]
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p _
      change ENNReal.ofReal p.1 * f (‖Complex.polarCoord.symm p‖ ^ 2 / 2) = _
      rw [Complex.norm_polarCoord_symm, sq_abs]
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ _θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * f (r ^ 2 / 2) := setLIntegral_prod _ hm.aemeasurable
    _ = ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * f (r ^ 2 / 2) := by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
        sub_neg_eq_add, ← two_mul]
      rw [lintegral_mul_const]
      · exact mul_comm _ _
      · fun_prop
    _ = _ := by rw [lintegral_halfSquare]

end OV.MatrixModel


/-! Source module `OV.HaarDirichlet`. -/


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OV.MatrixModel

theorem gamma_one_apply {s : Set ℝ} (hs : MeasurableSet s) :
    gammaMeasure 1 1 s = ∫⁻ t in Set.Ioi (0 : ℝ), s.indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t := by
  have hpdf : gammaPDF 1 1 = (Set.Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) := by
    funext t
    by_cases ht : 0 ≤ t <;> simp [gammaPDF_eq, ht, Real.Gamma_one, Set.indicator, Set.mem_Ici]
  rw [gammaMeasure, withDensity_apply _ hs, ← lintegral_indicator hs, hpdf]
  have he : s.indicator ((Set.Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t)))) =
      (Set.Ici (0 : ℝ)).indicator (s.indicator (fun t => ENNReal.ofReal (Real.exp (-t)))) := by
    funext t
    by_cases ht : t ∈ s <;> by_cases ht0 : t ∈ Set.Ici (0 : ℝ) <;> simp [Set.indicator, ht, ht0]
  rw [he, lintegral_indicator measurableSet_Ici]
  exact setLIntegral_congr Ioi_ae_eq_Ici.symm

/-- A complex Gaussian with real/imaginary variances one has |Z|^2/2
distributed as Gamma(shape=1, rate=1). -/
theorem stdGaussian_complex_halfSquared_gamma :
    (stdGaussian ℂ).map (fun z : ℂ => ‖z‖ ^ 2 / 2) = gammaMeasure 1 1 := by
  ext s hs
  have hm : Measurable (fun z : ℂ => ‖z‖ ^ 2 / 2) := by fun_prop
  let g : ℝ → ℝ≥0∞ := s.indicator (fun t => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-t)))
  have hg : Measurable g := by dsimp [g]; fun_prop
  rw [Measure.map_apply hm hs, stdGaussian_complex_density, withDensity_apply _ (hm hs),
    ← lintegral_indicator (hm hs), gamma_one_apply hs]
  calc
    _ = ∫⁻ z : ℂ, g (‖z‖ ^ 2 / 2) := by
      apply lintegral_congr
      intro z
      by_cases hz : ‖z‖ ^ 2 / 2 ∈ s <;>
        simp [g, complexGaussianPDF, Set.indicator, Set.preimage, hz, neg_div]
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Set.Ioi (0 : ℝ), g t :=
      complex_halfSquare_lintegral hg
    _ = _ := by
      rw [← lintegral_const_mul _ hg]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t _
      change ENNReal.ofReal (2 * Real.pi) * g t = s.indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t
      by_cases ht : t ∈ s
      · simp only [g, Set.indicator_of_mem ht]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
        congr 1
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]
      · simp [g, Set.indicator_of_notMem ht]

theorem gaussianSquaredGamma : GaussianSquaredGamma :=
  gaussianSquaredGamma_of_scalar stdGaussian_complex_halfSquared_gamma

/-- The complete Haar-row squared-modulus identity, in the precise Gamma
normalisation used by the existing Dixon–Anderson kernel. -/
theorem haarRowDirichlet : HaarRowDirichlet :=
  haarRowDirichlet_of_gaussianSquaredGamma gaussianSquaredGamma

/-- Haar orbital compression has exactly the theta=1 Dixon–Anderson link. -/
theorem matrixOrbitalKernel_compression_spectrum (N : ℕ) (x : Tuple (N + 1)) :
    (matrixOrbitalKernel (N + 1) x).map
      (fun A => eigenvalues (restrict (Nat.le_succ N) A)) =
        Orbital.dixonAndersonKernel N 1 (by norm_num) x :=
  compression_spectrum_law_of_haarRowDirichlet haarRowDirichlet N x

end OV.MatrixModel
