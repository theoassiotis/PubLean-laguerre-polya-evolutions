module

public import OrbitalBeta.Foundations.DirichletWeights
public import OrbitalBeta.Foundations.GammaRealMoments
public import OrbitalBeta.Foundations.GammaTransform
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.Pi

/-! Moments of the actual normalized independent-Gamma weights. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal BigOperators
namespace OrbitalBeta.Foundations
open Draft

theorem gammaMeasure_map_sum_pi {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) {r : ℝ} (hr : 0 < r) :
    (Measure.pi (fun i => gammaMeasure (a i) r)).map (fun g => ∑ i, g i) =
      gammaMeasure (∑ i, a i) r := by
  classical
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) r) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) hr
  have hsum : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  let : IsProbabilityMeasure (gammaMeasure (∑ i, a i) r) :=
    isProbabilityMeasure_gammaMeasure hsum hr
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_map_sum_pi_eq_prod]
  simp only [Finset.prod_apply]
  simp_rw [charFun_gammaMeasure (ha _) hr]
  rw [charFun_gammaMeasure hsum hr]
  have hb : (1 : ℂ) - Complex.I * (x : ℂ) / (r : ℂ) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [Complex.div_re, Complex.normSq_ofReal] at h'
  simp_rw [Complex.cpow_def_of_ne_zero hb]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.mul_sum, Finset.sum_neg_distrib]

theorem pi_withDensity_ofReal {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] (f : ι → ℝ → ℝ)
    (hn : ∀ i x, 0 ≤ f i x)
    (hi : ∀ i, Integrable (f i) (μ i)) :
    (Measure.pi μ).withDensity (fun g => ENNReal.ofReal (∏ i, f i (g i))) =
      Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (f i x))) := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hprod : Integrable (fun g : ι → ℝ => ∏ i, f i (g i))
      (Measure.pi (fun i => (μ i).restrict (s i))) :=
    Integrable.fintype_prod (fun i => (hi i).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod
    (ae_of_all _ fun g => Finset.prod_nonneg fun i _ => hn i (g i)),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun x => hn i x)]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i),
    ← ofReal_integral_eq_lintegral_ofReal (hi i).restrict (ae_of_all _ (hn i))]

theorem pi_smul_ofReal {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    Measure.pi (fun i => ENNReal.ofReal (c i) • μ i) =
      ENNReal.ofReal (∏ i, c i) • Measure.pi μ := by
  classical
  let : ∀ i, SigmaFinite (ENNReal.ofReal (c i) • μ i) := fun i =>
    inferInstanceAs (SigmaFinite (Real.toNNReal (c i) • μ i))
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.pi_pi]
  simp_rw [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hc i), Finset.prod_mul_distrib]

theorem integrable_posPart_pow_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : ℝ => (max x 0)^n) (gammaMeasure a r) := by
  apply (integrable_pow_gammaMeasure ha hr n).congr
  filter_upwards [gammaMeasure_ae_pos a r] with x hx
  rw [max_eq_left hx.le]

theorem gammaMeasure_withDensity_posPart_pow {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    (gammaMeasure a r).withDensity (fun x => ENNReal.ofReal ((max x 0)^n)) =
      ENNReal.ofReal (Gamma (a+n) / (Gamma a * r^n)) • gammaMeasure (a+n) r := by
  have hc : 0 ≤ Gamma (a+n) / (Gamma a * r^n) := by positivity
  have hshift : (fun x => gammaPDFReal a r x * (max x 0)^n) =ᵐ[volume]
      (fun x => (Gamma (a+n) / (Gamma a * r^n)) * gammaPDFReal (a+n) r x) := by
    filter_upwards [gammaPDFReal_mul_pow_ae ha hr n] with x hx
    by_cases hp : 0 ≤ x
    · simpa only [max_eq_left hp] using hx
    · have hn : x < 0 := not_le.mp hp
      simp only [gammaPDFReal, ite_eq_right hp, zero_mul, mul_zero]
  unfold gammaMeasure gammaPDF
  rw [← withDensity_mul volume (measurable_gammaPDFReal a r).ennreal_ofReal (by fun_prop)]
  rw [← withDensity_smul _ (measurable_gammaPDFReal (a+n) r).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [hshift] with x hx
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul' (pow_nonneg (le_max_right x 0) n),
    ← ENNReal.ofReal_mul hc, hx]

theorem gammaPi_withDensity_monomial {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) (k : ι → ℕ) :
    (Measure.pi (fun i => gammaMeasure (a i) 1)).withDensity
      (fun g => ENNReal.ofReal (∏ i, (max (g i) 0)^(k i))) =
      ENNReal.ofReal (∏ i, Gamma (a i+k i) / Gamma (a i)) •
        Measure.pi (fun i => gammaMeasure (a i+k i) 1) := by
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) zero_lt_one
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (a i+k i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure
      (add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)) zero_lt_one
  rw [pi_withDensity_ofReal _ _
    (fun i x => pow_nonneg (le_max_right x 0) (k i))
    (fun i => integrable_posPart_pow_gammaMeasure (ha i) zero_lt_one (k i))]
  simp_rw [gammaMeasure_withDensity_posPart_pow (ha _) zero_lt_one, one_pow, mul_one]
  exact pi_smul_ofReal _ _ (fun i =>
    div_nonneg (Gamma_pos_of_pos
      (add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _))).le
      (Gamma_pos_of_pos (ha i)).le)

theorem integral_normalizedGamma_monomial {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) (k : ι → ℕ) :
    (∫ g : ι → ℝ, ∏ i, (g i / ∑ j, g j)^(k i)
      ∂Measure.pi (fun i => gammaMeasure (a i) 1)) =
      Gamma (∑ i, a i) / Gamma ((∑ i, a i) + (∑ i, k i : ℕ)) *
        ∏ i, Gamma (a i+k i) / Gamma (a i) := by
  classical
  let μ := Measure.pi (fun i => gammaMeasure (a i) 1)
  let ν := Measure.pi (fun i => gammaMeasure (a i+k i) 1)
  let K : ℕ := ∑ i, k i
  let P : (ι → ℝ) → ℝ := fun g => ∏ i, (max (g i) 0)^(k i)
  let C : ℝ := ∏ i, Gamma (a i+k i) / Gamma (a i)
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) zero_lt_one
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (a i+k i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure
      (add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)) zero_lt_one
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have hshift : (∑ i, (a i + (k i : ℝ))) = (∑ i, a i) + (K : ℝ) := by
    simp only [Finset.sum_add_distrib, K, Nat.cast_sum]
  have hshape : 0 < ∑ i, (a i + (k i : ℝ)) := by rw [hshift]; positivity
  have hK : (K : ℝ) < ∑ i, (a i + (k i : ℝ)) := by rw [hshift]; linarith
  have hmap := gammaMeasure_map_sum_pi (fun i => a i+k i)
    (fun i => add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)) zero_lt_one
  have hinv : (∫ g : ι → ℝ, ((∑ i, g i)^K)⁻¹ ∂ν) =
      Gamma (∑ i, a i) / Gamma ((∑ i, a i) + (K : ℝ)) := by
    have h := integral_inv_pow_gammaMeasure_rate_one hshape K hK
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)] at h
    simpa only [ν, hshift, add_sub_cancel_right] using h
  have hpos : ∀ᵐ g ∂μ, ∀ i, 0 < g i :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun i => gammaMeasure (a i) 1) i).quasiMeasurePreserving.ae
        (gammaMeasure_ae_pos (a i) 1)
  have heq : (fun g : ι → ℝ => ∏ i, (g i / ∑ j, g j)^(k i)) =ᵐ[μ]
      (fun g => P g * ((∑ i, g i)^K)⁻¹) := by
    filter_upwards [hpos] with g hg
    simp only [P, max_eq_left (hg _).le, div_pow, Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum, K]
    rw [div_eq_mul_inv]
  have hP : Measurable P := by
    exact Finset.measurable_fun_prod Finset.univ fun i _ =>
      ((measurable_pi_apply i).max measurable_const).pow_const (k i)
  have hPn : ∀ g, 0 ≤ P g := fun g => Finset.prod_nonneg
    fun i _ => pow_nonneg (le_max_right (g i) 0) (k i)
  have hCn : 0 ≤ C := Finset.prod_nonneg fun i _ =>
    div_nonneg (Gamma_pos_of_pos
      (add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _))).le (Gamma_pos_of_pos (ha i)).le
  calc
    _ = ∫ g, P g * ((∑ i, g i)^K)⁻¹ ∂μ := integral_congr_ae heq
    _ = ∫ g : ι → ℝ, ((∑ i, g i)^K)⁻¹
        ∂μ.withDensity (fun g => ENNReal.ofReal (P g)) := by
      rw [integral_withDensity_eq_integral_toReal_smul hP.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hPn _), smul_eq_mul]
    _ = C * ∫ g : ι → ℝ, ((∑ i, g i)^K)⁻¹ ∂ν := by
      rw [gammaPi_withDensity_monomial a ha k, integral_smul_measure,
        ENNReal.toReal_ofReal hCn, smul_eq_mul]
    _ = _ := by rw [hinv]; ring

theorem integral_monomial_dirichletWeights {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (k : Fin N → ℕ) :
    (∫ w : Fin N → ℝ, ∏ i, (w i)^(k i) ∂dirichletWeights N t) =
      Gamma ((N : ℝ)*t.val) / Gamma ((N : ℝ)*t.val + (∑ i, k i : ℕ)) *
        ∏ i, Gamma (t.val+k i) / Gamma t.val := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  rw [dirichletWeights_eq_map_normalizedWeights,
    integral_map (measurable_normalizedWeights N).aemeasurable
      ((Finset.measurable_fun_prod Finset.univ fun i _ =>
        (measurable_pi_apply i).pow_const (k i)).aestronglyMeasurable)]
  simpa only [normalizedWeights, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using
      integral_normalizedGamma_monomial (fun _ : Fin N => t.val) (fun _ => t.property) k

theorem integrable_monomial_dirichletWeights {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (k : Fin N → ℕ) :
    Integrable (fun w : Fin N → ℝ => ∏ i, (w i)^(k i)) (dirichletWeights N t) := by
  apply (integrable_const (1 : ℝ)).mono'
    ((Finset.measurable_fun_prod Finset.univ fun i _ =>
      (measurable_pi_apply i).pow_const (k i)).aestronglyMeasurable)
  filter_upwards [weightLaw_ae_bounds hN (.finite t)] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg
    (Finset.prod_nonneg fun i _ => pow_nonneg (hw i).1.le (k i))]
  exact Finset.prod_le_one₀ (fun i _ => pow_nonneg (hw i).1.le (k i))
    (fun i _ => pow_le_one₀ (hw i).1.le (hw i).2)

theorem integral_coordinate_pow_dirichletWeights {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (j : Fin N) (m : ℕ) :
    (∫ w : Fin N → ℝ, (w j)^m ∂dirichletWeights N t) =
      Gamma ((N : ℝ)*t.val) / Gamma ((N : ℝ)*t.val + m) *
        (Gamma (t.val+m) / Gamma t.val) := by
  classical
  have h := integral_monomial_dirichletWeights hN t (fun i => if i=j then m else 0)
  have hp (w : Fin N → ℝ) : (∏ i, (w i)^(if i=j then m else 0)) = (w j)^m := by
    simp only [pow_ite, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hp] at h
  have hs : (∑ i : Fin N, if i=j then m else 0) = m := by simp
  have hprod : (∏ i : Fin N,
      Gamma (t.val + (if i=j then m else 0 : ℕ)) / Gamma t.val) =
      Gamma (t.val+m) / Gamma t.val := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij
      simp [hij, (Gamma_pos_of_pos t.property).ne']
    · simp
  rw [hs, hprod] at h
  exact h

theorem integral_coordinate_dirichletWeights {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (j : Fin N) :
    (∫ w : Fin N → ℝ, w j ∂dirichletWeights N t) = 1 / (N : ℝ) := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hA : 0 < (N : ℝ)*t.val := mul_pos hNR t.property
  have h := integral_coordinate_pow_dirichletWeights hN t j 1
  simp only [pow_one, Nat.cast_one, Gamma_add_one t.property.ne',
    Gamma_add_one hA.ne'] at h
  rw [h]
  field_simp [(Gamma_pos_of_pos t.property).ne', (Gamma_pos_of_pos hA).ne',
    t.property.ne', hNR.ne']

theorem integral_coordinate_sq_dirichletWeights {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (j : Fin N) :
    (∫ w : Fin N → ℝ, (w j)^2 ∂dirichletWeights N t) =
      (t.val+1) / ((N : ℝ)*((N : ℝ)*t.val+1)) := by
  have h := integral_coordinate_pow_dirichletWeights hN t j 2
  rw [h]
  have hA : 0 < (N : ℝ)*t.val := mul_pos (by exact_mod_cast hN) t.property
  rw [show (N : ℝ)*t.val + (2 : ℕ) = ((N : ℝ)*t.val+1)+1 by push_cast; ring,
    show t.val + (2 : ℕ) = (t.val+1)+1 by push_cast; ring,
    Gamma_add_one (by linarith : (N : ℝ)*t.val+1 ≠ 0), Gamma_add_one hA.ne',
    Gamma_add_one (by linarith [t.property] : t.val+1 ≠ 0), Gamma_add_one t.property.ne']
  field_simp [(Gamma_pos_of_pos t.property).ne', (Gamma_pos_of_pos hA).ne', t.property.ne']

theorem integrable_coordinate_pow_dirichletWeights {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (j : Fin N) (m : ℕ) :
    Integrable (fun w : Fin N → ℝ => (w j)^m) (dirichletWeights N t) := by
  classical
  have h := integrable_monomial_dirichletWeights hN t (fun i => if i=j then m else 0)
  simpa only [pow_ite, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ite_true] using h

theorem integral_coordinate_mul_dirichletWeights {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (j l : Fin N) (hjl : j ≠ l) :
    (∫ w : Fin N → ℝ, w j * w l ∂dirichletWeights N t) =
      t.val / ((N : ℝ)*((N : ℝ)*t.val+1)) := by
  classical
  let k : Fin N → ℕ := fun i => (if i=j then 1 else 0) + (if i=l then 1 else 0)
  have h := integral_monomial_dirichletWeights hN t k
  have hmon (w : Fin N → ℝ) : (∏ i, (w i)^(k i)) = w j * w l := by
    simp only [k, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
      Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hs : (∑ i, k i) = 2 := by simp [k, Finset.sum_add_distrib]
  have hpoint (i : Fin N) : Gamma (t.val + (k i : ℝ)) / Gamma t.val =
      (if i=j then t.val else 1) * (if i=l then t.val else 1) := by
    by_cases hij : i=j
    · subst i
      simp [k, hjl, Gamma_add_one t.property.ne', (Gamma_pos_of_pos t.property).ne']
    · by_cases hil : i=l
      · subst i
        simp [k, hij, Gamma_add_one t.property.ne', (Gamma_pos_of_pos t.property).ne']
      · simp [k, hij, hil, (Gamma_pos_of_pos t.property).ne']
  have hprod : (∏ i, Gamma (t.val + (k i : ℝ)) / Gamma t.val) = t.val*t.val := by
    simp_rw [hpoint]
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [hmon] at h
  rw [hs, hprod] at h
  rw [h]
  have hA : 0 < (N : ℝ)*t.val := mul_pos (by exact_mod_cast hN) t.property
  rw [show (N : ℝ)*t.val + (2 : ℕ) = ((N : ℝ)*t.val+1)+1 by push_cast; ring,
    Gamma_add_one (by linarith : (N : ℝ)*t.val+1 ≠ 0), Gamma_add_one hA.ne']
  field_simp [(Gamma_pos_of_pos hA).ne', t.property.ne']

theorem integrable_coordinate_mul_dirichletWeights {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (j l : Fin N) :
    Integrable (fun w : Fin N → ℝ => w j * w l) (dirichletWeights N t) := by
  classical
  have h := integrable_monomial_dirichletWeights hN t
    (fun i => (if i=j then 1 else 0) + (if i=l then 1 else 0))
  simpa only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
    Finset.prod_ite_eq', Finset.mem_univ, ite_true] using h

end OrbitalBeta.Foundations
