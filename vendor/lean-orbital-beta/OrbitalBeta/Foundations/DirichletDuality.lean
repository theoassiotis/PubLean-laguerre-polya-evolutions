module

public import OrbitalBeta.Foundations.DirichletDensity
public import OrbitalBeta.Foundations.TraceMoments
public import OrbitalBeta.Foundations.CompactMomentUniqueness
public import Mathlib.Probability.Independence.Integration

/-! Radial factorization and projective identities for normalized independent Gamma variables. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal BigOperators
namespace OrbitalBeta.Foundations
open Draft

theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {T : α → β} (hT : Measurable T)
    {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (fun x => f (T x))).map T = (μ.map T).withDensity f := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs),
    withDensity_apply _ hs, setLIntegral_map hs hf hT]

theorem gammaMeasure_withDensity_rpow {a r s : ℝ} (ha : 0 < a) (hr : 0 < r)
    (has : 0 < a+s) :
    (gammaMeasure a r).withDensity (fun x => ENNReal.ofReal (x^s)) =
      ENNReal.ofReal (Gamma (a+s) / (Gamma a * r^s)) • gammaMeasure (a+s) r := by
  have hc : 0 ≤ Gamma (a+s) / (Gamma a * r^s) := by positivity
  unfold gammaMeasure gammaPDF
  rw [← withDensity_mul volume (measurable_gammaPDFReal a r).ennreal_ofReal
    (by fun_prop)]
  rw [← withDensity_smul _ (measurable_gammaPDFReal (a+s) r).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [gammaPDFReal_mul_rpow_ae ha hr has] with x hx
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr x),
    ← ENNReal.ofReal_mul hc, hx]

theorem gammaMeasure_withDensity_inv_pow {a : ℝ} (ha : 0 < a) (K : ℕ)
    (hK : (K : ℝ) < a) :
    (gammaMeasure a 1).withDensity (fun x => ENNReal.ofReal ((x^K)⁻¹)) =
      ENNReal.ofReal (Gamma (a-K) / Gamma a) • gammaMeasure (a-K) 1 := by
  simpa only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast,
    Real.one_rpow, one_pow, inv_one, mul_one, sub_eq_add_neg] using
    gammaMeasure_withDensity_rpow (s := -(K : ℝ)) ha zero_lt_one (by linarith)

/-- A monomial tilt of the normalized weights leaves the radial Gamma law unchanged. -/
theorem gammaPi_map_sum_withDensity_normalized_monomial {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℝ) (ha : ∀ i, 0 < a i) (k : Fin N → ℕ) :
    ((Measure.pi (fun i => gammaMeasure (a i) 1)).withDensity
      (fun g => ENNReal.ofReal (∏ i, (normalizedWeights g i)^(k i)))).map
        (fun g => ∑ i, g i) =
      ENNReal.ofReal (Gamma (∑ i, a i) / Gamma ((∑ i, a i) + (∑ i, k i : ℕ)) *
        ∏ i, Gamma (a i+k i) / Gamma (a i)) • gammaMeasure (∑ i, a i) 1 := by
  classical
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) zero_lt_one
  let μ := Measure.pi (fun i => gammaMeasure (a i) 1)
  let ν := Measure.pi (fun i => gammaMeasure (a i+k i) 1)
  let K : ℕ := ∑ i, k i
  let P := fun g : Fin N → ℝ => ∏ i, (max (g i) 0)^(k i)
  let R := fun x : ℝ => (x^K)⁻¹
  let C := ∏ i, Gamma (a i+k i) / Gamma (a i)
  have hP : Measurable P := by fun_prop
  have hR : Measurable R := by fun_prop
  have hS : Measurable (fun g : Fin N → ℝ => ∑ i, g i) := by fun_prop
  have hPn : ∀ g, 0 ≤ P g := fun g => Finset.prod_nonneg
    fun i _ => pow_nonneg (le_max_right (g i) 0) (k i)
  have hCn : 0 ≤ C := Finset.prod_nonneg fun i _ =>
    div_nonneg (Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _))).le (Gamma_pos_of_pos (ha i)).le
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have hshift : (∑ i, (a i + (k i : ℝ))) = (∑ i, a i) + (K : ℝ) := by
    simp only [Finset.sum_add_distrib, K, Nat.cast_sum]
  have hpos : ∀ᵐ g ∂μ, ∀ i, 0 < g i := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun i => gammaMeasure (a i) 1) i).quasiMeasurePreserving.ae
      (gammaMeasure_ae_pos (a i) 1)
  have hfactor : μ.withDensity
      (fun g => ENNReal.ofReal (∏ i, (normalizedWeights g i)^(k i))) =
      (μ.withDensity (fun g => ENNReal.ofReal (P g))).withDensity
        (fun g => ENNReal.ofReal (R (∑ i, g i))) := by
    rw [← withDensity_mul μ hP.ennreal_ofReal (show Measurable (fun g => ENNReal.ofReal (R (∑ i, g i))) from (hR.comp hS).ennreal_ofReal)]
    apply withDensity_congr_ae
    filter_upwards [hpos] with g hg
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hPn g)]
    congr 1
    simp only [normalizedWeights, P, R, max_eq_left (hg _).le, div_pow,
      Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, K]
    rw [div_eq_mul_inv]
  rw [hfactor, gammaPi_withDensity_monomial a ha k,
    withDensity_smul_measure, Measure.map_smul]
  rotate_left
  · exact hS.aemeasurable
  rw [map_withDensity_comp ν hS hR.ennreal_ofReal,
    gammaMeasure_map_sum_pi (fun i => a i+k i) (fun i => add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)) zero_lt_one]
  rw [gammaMeasure_withDensity_inv_pow (by rw [hshift]; positivity) K
    (by rw [hshift]; linarith), hshift]
  simp only [add_sub_cancel_right, smul_smul]
  rw [← ENNReal.ofReal_mul hCn]
  congr 2
  ring

theorem integral_normalizedGamma_monomial_restrict_sum {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℝ) (ha : ∀ i, 0 < a i) (k : Fin N → ℕ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ g : Fin N → ℝ, ∏ i, (normalizedWeights g i)^(k i)
      ∂(Measure.pi (fun i => gammaMeasure (a i) 1)).restrict
        ((fun g => ∑ i, g i) ⁻¹' s)) =
      (Gamma (∑ i, a i) / Gamma ((∑ i, a i) + (∑ i, k i : ℕ)) *
        ∏ i, Gamma (a i+k i) / Gamma (a i)) * (gammaMeasure (∑ i, a i) 1).real s := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) zero_lt_one
  let μ := Measure.pi (fun i => gammaMeasure (a i) 1)
  have hpos : ∀ᵐ g ∂μ, ∀ i, 0 < g i := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun i => gammaMeasure (a i) 1) i).quasiMeasurePreserving.ae
      (gammaMeasure_ae_pos (a i) 1)
  have hn : ∀ᵐ g ∂μ, 0 ≤ ∏ i, (normalizedWeights g i)^(k i) := by
    filter_upwards [hpos] with g hg
    have hS : 0 < ∑ i, g i := Finset.sum_pos' (fun i _ => (hg i).le)
      ⟨⟨0,hN⟩, Finset.mem_univ _, hg _⟩
    exact Finset.prod_nonneg fun i _ => pow_nonneg (div_nonneg (hg i).le hS.le) _
  have hm : Measurable (fun g : Fin N → ℝ => ∏ i, (normalizedWeights g i)^(k i)) := by
    exact Finset.measurable_fun_prod Finset.univ fun i _ =>
      ((measurable_pi_apply i).comp (measurable_normalizedWeights N)).pow_const _
  have hS : Measurable (fun g : Fin N → ℝ => ∑ i, g i) := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hn) hm.aestronglyMeasurable]
  have heq := congrArg (fun ρ : Measure ℝ => ρ.real s)
    (gammaPi_map_sum_withDensity_normalized_monomial hN a ha k)
  rw [Measure.real, Measure.map_apply hS hs, withDensity_apply _ (hS hs)] at heq
  rw [heq, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal]
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  exact mul_nonneg (div_nonneg (Gamma_pos_of_pos (Finset.sum_pos
    (fun i _ => ha i) (by exact Finset.univ_nonempty))).le
    (Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hA (Nat.cast_nonneg _))).le) (Finset.prod_nonneg fun i _ =>
      div_nonneg (Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _))).le
        (Gamma_pos_of_pos (ha i)).le)

/-- The actual Gamma radius is independent of the normalized weights. -/
theorem gammaPi_map_normalizedWeights_sum {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℝ) (ha : ∀ i, 0 < a i) :
    (Measure.pi (fun i => gammaMeasure (a i) 1)).map
      (fun g => (normalizedWeights g, ∑ i, g i)) =
      ((Measure.pi (fun i => gammaMeasure (a i) 1)).map normalizedWeights).prod
        (gammaMeasure (∑ i, a i) 1) := by
  classical
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) zero_lt_one
  let μ := Measure.pi (fun i => gammaMeasure (a i) 1)
  have hS : Measurable (fun g : Fin N → ℝ => ∑ i, g i) := by fun_prop
  have hW := measurable_normalizedWeights N
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  let : IsProbabilityMeasure (gammaMeasure (∑ i, a i) 1) :=
    isProbabilityMeasure_gammaMeasure hA zero_lt_one
  have hpos : ∀ᵐ g ∂μ, ∀ i, 0 < g i := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun i => gammaMeasure (a i) 1) i).quasiMeasurePreserving.ae
      (gammaMeasure_ae_pos (a i) 1)
  have hb : ∀ᵐ g ∂μ, normalizedWeights g ∈ Icc (0 : Fin N → ℝ) 1 := by
    filter_upwards [hpos] with g hg
    have hsum : 0 < ∑ i, g i := Finset.sum_pos (fun i _ => hg i) Finset.univ_nonempty
    constructor
    · exact fun i => div_nonneg (hg i).le hsum.le
    · intro i
      apply (div_le_one hsum).mpr
      exact Finset.single_le_sum (fun j _ => (hg j).le) (Finset.mem_univ i)
  have hbW : ∀ᵐ w ∂μ.map normalizedWeights, w ∈ Icc (0 : Fin N → ℝ) 1 :=
    (ae_map_iff hW.aemeasurable measurableSet_Icc).mpr hb
  apply Measure.ext_prod
  intro s t hs ht
  have hrestriction : (μ.restrict ((fun g => ∑ i, g i) ⁻¹' t)).map normalizedWeights =
      (gammaMeasure (∑ i, a i) 1 t) • μ.map normalizedWeights := by
    let : IsFiniteMeasure ((gammaMeasure (∑ i, a i) 1 t) • μ.map normalizedWeights) :=
      ⟨by rw [Measure.smul_apply]; exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
    apply measure_eq_of_compact_monomial_integrals_finite isCompact_Icc
    · exact (ae_map_iff hW.aemeasurable measurableSet_Icc).mpr (ae_restrict_of_ae hb)
    · exact Measure.ae_smul_measure hbW _
    · intro k
      have hm : Measurable (fun w : Fin N → ℝ => ∏ i, (w i)^(k i)) := by fun_prop
      rw [integral_map hW.aemeasurable hm.aestronglyMeasurable,
        integral_smul_measure, integral_map hW.aemeasurable hm.aestronglyMeasurable]
      rw [integral_normalizedGamma_monomial_restrict_sum hN a ha k ht]
      change _ = _ * ∫ x : Fin N → ℝ, ∏ i, (x i / ∑ j, x j)^(k i) ∂μ
      rw [integral_normalizedGamma_monomial a ha k]
      exact mul_comm _ _
  rw [Measure.map_apply (hW.prodMk hS) (hs.prod ht), Measure.prod_prod]
  calc
    μ ((fun g => (normalizedWeights g, ∑ i, g i)) ⁻¹' (s ×ˢ t)) =
        ((μ.restrict ((fun g => ∑ i, g i) ⁻¹' t)).map normalizedWeights) s := by
      rw [Measure.map_apply hW hs, Measure.restrict_apply (hW hs)]
      congr 1
    _ = _ := by rw [hrestriction, Measure.smul_apply]; exact mul_comm _ _

theorem gammaMeasure_map_div_rate_one {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (gammaMeasure a 1).map (fun x => x/c) = gammaMeasure a c := by
  let : IsProbabilityMeasure (gammaMeasure a 1) :=
    isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let : IsProbabilityMeasure (gammaMeasure a c) :=
    isProbabilityMeasure_gammaMeasure ha hc
  apply Measure.ext_of_charFun
  funext x
  have hfun : (fun x : ℝ => x/c) = (c⁻¹ * ·) := by funext x; simp [div_eq_mul_inv, mul_comm]
  rw [hfun, charFun_map_mul, charFun_gammaMeasure ha zero_lt_one,
    charFun_gammaMeasure ha hc]
  congr 2
  push_cast
  ring

theorem gammaMeasure_withDensity_exp {a r u : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hu : u < r) :
    (gammaMeasure a r).withDensity (fun x => ENNReal.ofReal (exp (u*x))) =
      ENNReal.ofReal ((r/(r-u))^a) • gammaMeasure a (r-u) := by
  have hc : 0 ≤ (r/(r-u))^a := Real.rpow_nonneg (by positivity) _
  unfold gammaMeasure gammaPDF
  rw [← withDensity_mul volume (measurable_gammaPDFReal a r).ennreal_ofReal
    (by fun_prop)]
  rw [← withDensity_smul _ (measurable_gammaPDFReal a (r-u)).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [gammaPDFReal_mul_exp_ae ha hr hu] with x hx
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr x),
    ← ENNReal.ofReal_mul hc, hx]

theorem map_fst_withDensity_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    ((μ.prod ν).withDensity f).map Prod.fst =
      μ.withDensity (fun x => ∫⁻ y, f (x,y) ∂ν) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  have hset : Prod.fst ⁻¹' s = s ×ˢ (univ : Set β) := by ext p; simp
  rw [hset, setLIntegral_prod f hf.aemeasurable, Measure.restrict_univ]

theorem gammaPi_withDensity_exp_linear {N : ℕ}
    (a : Fin N → ℝ) (ha : ∀ i, 0 < a i) (c : Fin N → ℝ) (hc : ∀ i, 0 < c i) :
    (Measure.pi (fun i => gammaMeasure (a i) 1)).withDensity
      (fun g => ENNReal.ofReal (exp (∑ i, (1-c i)*g i))) =
      ENNReal.ofReal (∏ i, (c i)^(-a i)) •
        Measure.pi (fun i => gammaMeasure (a i) (c i)) := by
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) zero_lt_one
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) (c i)) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) (hc i)
  have hcoord (i : Fin N) : (gammaMeasure (a i) 1).withDensity
      (fun x => ENNReal.ofReal (exp ((1-c i)*x))) =
      ENNReal.ofReal ((c i)^(-a i)) • gammaMeasure (a i) (c i) := by
    have h := gammaMeasure_withDensity_exp (ha i) zero_lt_one (u := 1-c i) (by linarith [hc i])
    simpa only [sub_sub_cancel, one_div, ← Real.rpow_neg_eq_inv_rpow] using h
  simp only [Real.exp_sum]
  rw [pi_withDensity_ofReal _ _ (fun i x => (exp_pos _).le)
    (fun i => integrable_exp_mul_gammaMeasure (ha i) zero_lt_one (by linarith [hc i]))]
  simp_rw [hcoord]
  exact pi_smul_ofReal _ _ (fun i => Real.rpow_nonneg (hc i).le _)

theorem gammaPi_eq_map_div {N : ℕ}
    (a : Fin N → ℝ) (ha : ∀ i, 0 < a i) (c : Fin N → ℝ) (hc : ∀ i, 0 < c i) :
    Measure.pi (fun i => gammaMeasure (a i) (c i)) =
      (Measure.pi (fun i => gammaMeasure (a i) 1)).map (fun g i => g i/c i) := by
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) zero_lt_one
  rw [Measure.pi_map_pi (fun i => (show Measurable (fun x : ℝ => x/c i) by fun_prop).aemeasurable)]
  simp_rw [gammaMeasure_map_div_rate_one (ha _) (hc _)]

/-- The projective change of positive simplex coordinates, obtained from actual Gamma laws. -/
theorem dirichletWeights_projective_transport {N : ℕ} (hN : 0 < N) (t : PositiveTheta)
    (c : Fin N → ℝ) (hc : ∀ i, 0 < c i) :
    (dirichletWeights N t).withDensity
      (fun w => ENNReal.ofReal ((∑ i, w i*c i)^(-((N : ℝ)*t.val)))) =
      ENNReal.ofReal (∏ i, (c i)^(-t.val)) •
        (dirichletWeights N t).map (fun w => normalizedWeights (fun i => w i/c i)) := by
  classical
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  let μ := Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)
  let A : ℝ := (N : ℝ)*t.val
  have hA : 0 < A := mul_pos (by exact_mod_cast hN) t.property
  let : IsProbabilityMeasure (gammaMeasure A 1) := isProbabilityMeasure_gammaMeasure hA zero_lt_one
  let L := fun w : Fin N → ℝ => ∑ i, w i*c i
  let T := fun g : Fin N → ℝ => (normalizedWeights g, ∑ i, g i)
  let f := fun p : (Fin N → ℝ) × ℝ => ENNReal.ofReal (exp ((1-L p.1)*p.2))
  let R := fun w : Fin N → ℝ => normalizedWeights (fun i => w i/c i)
  have hL : Measurable L := by fun_prop
  have hT : Measurable T := (measurable_normalizedWeights N).prodMk (by fun_prop)
  have hf : Measurable f := by fun_prop
  have hR : Measurable R := (measurable_normalizedWeights N).comp (by fun_prop)
  have hsum : ∀ᵐ g ∂μ, (∑ i, g i) ≠ 0 :=
    (independentGamma_sum_pos hN t).mono fun g hg => hg.ne'
  have hjoint : μ.map T = (dirichletWeights N t).prod (gammaMeasure A 1) := by
    simpa only [μ, T, A, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dirichletWeights_eq_map_normalizedWeights]
      using gammaPi_map_normalizedWeights_sum hN (fun _ => t.val) (fun _ => t.property)
  have htilt : μ.withDensity (fun g => f (T g)) =
      μ.withDensity (fun g => ENNReal.ofReal (exp (∑ i, (1-c i)*g i))) := by
    apply withDensity_congr_ae
    filter_upwards [hsum] with g hg
    change ENNReal.ofReal (exp _) = ENNReal.ofReal (exp _)
    apply congrArg ENNReal.ofReal
    apply congrArg exp
    dsimp [f, T, L, normalizedWeights]
    have hlin : (∑ i, g i / (∑ j, g j) * c i) = (∑ i, g i*c i)/(∑ j, g j) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hlin]
    field_simp
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hleft : (μ.withDensity (fun g => f (T g))).map normalizedWeights =
      ENNReal.ofReal (∏ i, (c i)^(-t.val)) • (dirichletWeights N t).map R := by
    rw [htilt, gammaPi_withDensity_exp_linear (fun _ => t.val) (fun _ => t.property) c hc,
      Measure.map_smul _ (measurable_normalizedWeights N).aemeasurable,
      gammaPi_eq_map_div (fun _ => t.val) (fun _ => t.property) c hc,
      Measure.map_map (measurable_normalizedWeights N) (by fun_prop),
      dirichletWeights_eq_map_normalizedWeights, Measure.map_map hR (measurable_normalizedWeights N)]
    congr 1
    apply Measure.map_congr
    filter_upwards [hsum] with g hg
    funext i
    dsimp [R, normalizedWeights]
    have hlin : (∑ j, g j / (∑ k, g k) / c j) = (∑ j, g j/c j)/(∑ k, g k) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hlin, div_right_comm (g i) (∑ k, g k) (c i), div_div_div_cancel_right₀ hg]
  have hright : (μ.withDensity (fun g => f (T g))).map normalizedWeights =
      (dirichletWeights N t).withDensity
        (fun w => ENNReal.ofReal ((L w)^(-A))) := by
    have h := congrArg (fun ρ : Measure ((Fin N → ℝ) × ℝ) => ρ.map Prod.fst)
      (map_withDensity_comp μ hT hf)
    rw [Measure.map_map measurable_fst hT, hjoint, map_fst_withDensity_prod _ _ hf] at h
    change (μ.withDensity (fun g => f (T g))).map normalizedWeights = _ at h
    rw [h]
    apply withDensity_congr_ae
    filter_upwards [dirichletWeights_ae_pos hN t] with w hw
    have hp : 0 < L w := Finset.sum_pos (fun i _ => mul_pos (hw i) (hc i))
      (by have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩; exact Finset.univ_nonempty)
    have hexp := integrable_exp_mul_gammaMeasure hA zero_lt_one (t := 1-L w) (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ fun x => (exp_pos _).le)]
    change ENNReal.ofReal (mgf id (gammaMeasure A 1) (1-L w)) = _
    rw [mgf_id_gammaMeasure hA zero_lt_one (by linarith)]
    simp only [sub_sub_cancel, one_div, ← Real.rpow_neg_eq_inv_rpow]
  exact hright.symm.trans hleft

theorem sum_mul_pos_of_simplex {N : ℕ} {w c : Fin N → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hc : ∀ i, 0 < c i) :
    0 < ∑ i, w i*c i := by
  have hex : ∃ i, 0 < w i := by
    by_contra h
    push Not at h
    have hle : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (hc j).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (hc i)⟩

theorem integrable_rpow_weighted_sum_dirichletWeights {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (c : Fin N → ℝ) (hc : ∀ i, 0 < c i) (q : ℝ) :
    Integrable (fun w : Fin N → ℝ => (∑ i, w i*c i)^q) (dirichletWeights N t) := by
  let K : Set (Fin N → ℝ) := Icc 0 1 ∩ {w | ∑ i, w i = 1}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hmem : ∀ᵐ w ∂dirichletWeights N t, w ∈ K := by
    filter_upwards [weightLaw_ae_bounds hN (.finite t), dirichletWeights_ae_sum hN t] with w hw hs
    exact ⟨⟨fun i => (hw i).1.le, fun i => (hw i).2⟩, hs⟩
  have hL : Continuous (fun w : Fin N → ℝ => ∑ i, w i*c i) := by fun_prop
  have hcont : ContinuousOn (fun w : Fin N → ℝ => (∑ i, w i*c i)^q) K :=
    hL.continuousOn.rpow_const fun w hw =>
      Or.inl (sum_mul_pos_of_simplex hw.1.1 hw.2 hc).ne'
  have h := hcont.integrableOn_compact hK (μ := dirichletWeights N t)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at h

/-- Euler's Dirichlet duality, for every real exponent and every positive coefficient vector. -/
theorem integral_dirichletWeights_rpow_weighted_sum {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (c : Fin N → ℝ) (hc : ∀ i, 0 < c i) (p : ℝ) :
    (∫ w : Fin N → ℝ, (∑ i, w i*c i)^(-p) ∂dirichletWeights N t) =
      (∏ i, (c i)^(-t.val)) *
        ∫ w : Fin N → ℝ, (∑ i, w i/c i)^(-((N : ℝ)*t.val-p))
          ∂dirichletWeights N t := by
  let A : ℝ := (N : ℝ)*t.val
  let L := fun w : Fin N → ℝ => ∑ i, w i*c i
  let R := fun w : Fin N → ℝ => normalizedWeights (fun i => w i/c i)
  have hL : Measurable L := by fun_prop
  have hR : Measurable R := (measurable_normalizedWeights N).comp (by fun_prop)
  have h := congrArg (fun ρ : Measure (Fin N → ℝ) => ∫ w, (L w)^(A-p) ∂ρ)
    (dirichletWeights_projective_transport hN t c hc)
  rw [integral_withDensity_eq_integral_toReal_smul
      (hL.pow_const (-A)).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_smul_measure, ENNReal.toReal_ofReal
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hc i).le _),
    integral_map hR.aemeasurable (hL.pow_const (A-p)).aestronglyMeasurable] at h
  have hl : (fun w => (ENNReal.ofReal ((L w)^(-A))).toReal • (L w)^(A-p)) =ᵐ[dirichletWeights N t]
      (fun w => (L w)^(-p)) := by
    filter_upwards [dirichletWeights_ae_pos hN t, dirichletWeights_ae_sum hN t] with w hw hs
    have hp : 0 < L w := sum_mul_pos_of_simplex (fun i => (hw i).le) hs hc
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hp.le _), smul_eq_mul, ← Real.rpow_add hp]
    congr 1
    ring
  have hr : (fun w => (L (R w))^(A-p)) =ᵐ[dirichletWeights N t]
      (fun w => (∑ i, w i/c i)^(-(A-p))) := by
    filter_upwards [dirichletWeights_ae_pos hN t, dirichletWeights_ae_sum hN t] with w hw hs
    have hp : 0 < ∑ i, w i/c i := by
      simpa only [div_eq_mul_inv] using sum_mul_pos_of_simplex (fun i => (hw i).le) hs
        (fun i => inv_pos.mpr (hc i))
    have hcalc : L (R w) = 1/(∑ i, w i/c i) := by
      dsimp [L, R, normalizedWeights]
      rw [← hs, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [(hc i).ne', hp.ne']
    rw [hcalc, one_div, ← Real.rpow_neg_eq_inv_rpow]
  rw [integral_congr_ae hl, integral_congr_ae hr] at h
  exact h

theorem integral_dirichletWeights_rpow_weighted_sum_total {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (c : Fin N → ℝ) (hc : ∀ i, 0 < c i) :
    (∫ w : Fin N → ℝ, (∑ i, w i*c i)^(-((N : ℝ)*t.val)) ∂dirichletWeights N t) =
      ∏ i, (c i)^(-t.val) := by
  simpa using
    integral_dirichletWeights_rpow_weighted_sum hN t c hc ((N : ℝ)*t.val)

theorem sub_weightedTrace_eq_sum {N : ℕ} (b w : Fin N → ℝ) (z : ℝ)
    (hw : ∑ i, w i = 1) :
    z - weightedTrace b w = ∑ i, w i*(z-b i) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, weightedTrace]

theorem integrable_sub_weightedTrace_rpow_dirichletWeights {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (b : Fin N → ℝ) (z : ℝ) (hz : ∀ i, b i < z) (q : ℝ) :
    Integrable (fun w => (z-weightedTrace b w)^q) (dirichletWeights N t) := by
  apply (integrable_rpow_weighted_sum_dirichletWeights hN t (fun i => z-b i)
    (fun i => sub_pos.mpr (hz i)) q).congr
  filter_upwards [dirichletWeights_ae_sum hN t] with w hw
  rw [sub_weightedTrace_eq_sum b w z hw]

/-- The generalized Stieltjes transform of the actual Dirichlet trace law. -/
theorem integral_sub_weightedTrace_rpow_total {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (b : Fin N → ℝ) (z : ℝ) (hz : ∀ i, b i < z) :
    (∫ w, (z-weightedTrace b w)^(-((N : ℝ)*t.val)) ∂dirichletWeights N t) =
      ∏ i, (z-b i)^(-t.val) := by
  calc
    _ = ∫ w : Fin N → ℝ, (∑ i, w i*(z-b i))^(-((N : ℝ)*t.val))
        ∂dirichletWeights N t := by
      apply integral_congr_ae
      filter_upwards [dirichletWeights_ae_sum hN t] with w hw
      rw [sub_weightedTrace_eq_sum b w z hw]
    _ = _ := integral_dirichletWeights_rpow_weighted_sum_total hN t _
      (fun i => sub_pos.mpr (hz i))

theorem integral_sub_rpow_map_weightedTrace_total {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (b : Fin N → ℝ) (z : ℝ) (hz : ∀ i, b i < z) :
    (∫ x : ℝ, (z-x)^(-((N : ℝ)*t.val))
      ∂(dirichletWeights N t).map (weightedTrace b)) =
      ∏ i, (z-b i)^(-t.val) := by
  rw [integral_map (show Measurable (weightedTrace b) by unfold weightedTrace; fun_prop).aemeasurable
    (show Measurable (fun x : ℝ => (z-x)^(-((N : ℝ)*t.val))) by fun_prop).aestronglyMeasurable]
  exact integral_sub_weightedTrace_rpow_total hN t b z hz

/-- The resolvent form of Euler duality used by Dixon--Anderson branching. -/
theorem integral_dirichletWeights_resolvent_duality {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (b : Fin N → ℝ) (z : ℝ) (hz : ∀ i, b i < z) :
    (∏ i, (z-b i)^(-t.val)) *
        (∫ w : Fin N → ℝ, (∑ i, w i/(z-b i))^(-t.val) ∂dirichletWeights N t) =
      ∫ w, (z-weightedTrace b w)^(-((N : ℝ)*t.val-t.val)) ∂dirichletWeights N t := by
  have h := integral_dirichletWeights_rpow_weighted_sum hN t (fun i => z-b i)
    (fun i => sub_pos.mpr (hz i)) ((N : ℝ)*t.val-t.val)
  rw [sub_sub_cancel] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [dirichletWeights_ae_sum hN t] with w hw
  rw [sub_weightedTrace_eq_sum b w z hw]

end OrbitalBeta.Foundations
