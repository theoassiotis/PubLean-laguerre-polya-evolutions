import ISDE.Intertwiners.OrbitalContinuity
import ISDE.Intertwiners.LinkFellerCriterion
import OrbitalBeta.Foundations.GammaSeries

/-! Static scalar escape prerequisites for the full signed orbital boundary.
The diagonal is the pinned independent Gamma/Gaussian natural-order series. -/

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped Topology ProbabilityTheory ENNReal NNReal BigOperators

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation

/-- Resampling one coordinate independently preserves an infinite product law. -/
theorem infinitePi_map_coordinateUpdate {I : Type*} [DecidableEq I]
    (μ : I → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : I) :
    ((μ i).prod (Measure.infinitePi μ)).map
      (fun p : ℝ × (I → ℝ) => Function.update p.2 i p.1) = Measure.infinitePi μ := by
  have hm : Measurable (fun p : ℝ × (I → ℝ) => Function.update p.2 i p.1) := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · subst j; simpa using measurable_fst
    · simpa [Function.update_of_ne h, Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun j _ => ht j))]
  by_cases hi : i ∈ s
  · have he : (fun p : ℝ × (I → ℝ) => Function.update p.2 i p.1) ⁻¹' ((s : Set I).pi t) =
        t i ×ˢ ((s.erase i : Set I).pi t) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨?_, fun j hj => ?_⟩
        · simpa using h i hi
        · simpa [Function.update_of_ne hj.1] using h j hj.2
      · rintro ⟨hx,hu⟩ j hj
        by_cases hji : j = i
        · subst j; simpa using hx
        · simpa [Function.update_of_ne hji] using hu j ⟨hji,hj⟩
    rw [he, Measure.prod_prod, Measure.infinitePi_pi _ (fun j _ => ht j)]
    exact s.mul_prod_erase (fun j => μ j (t j)) hi
  · have he : (fun p : ℝ × (I → ℝ) => Function.update p.2 i p.1) ⁻¹' ((s : Set I).pi t) =
        Set.univ ×ˢ ((s : Set I).pi t) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Set.mem_univ, true_and]
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [Function.update_of_ne hji]
    rw [he, Measure.prod_prod, measure_univ, one_mul,
      Measure.infinitePi_pi _ (fun j _ => ht j)]

/-- An affine coordinate with a continuous law removes every atom,
even when the remaining coordinates form an infinite product. -/
theorem infinitePi_map_singleton_eq_zero_of_coordinateAffine {I : Type*} [DecidableEq I]
    (μ : I → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : I)
    [NullSingletonClass (μ i)] (F : (I → ℝ) → ℝ) (hF : Measurable F)
    (A : ℝ) (hA : A ≠ 0) (B : (I → ℝ) → ℝ)
    (h : ∀ᵐ u ∂Measure.infinitePi μ, ∀ x,
      F (Function.update u i x) = A*x+B u) (z : ℝ) :
    (Measure.infinitePi μ).map F {z} = 0 := by
  have hm : Measurable (fun p : ℝ × (I → ℝ) => Function.update p.2 i p.1) := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j = i
    · subst j; simpa using measurable_fst
    · simpa [Function.update_of_ne hj, Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
  have hset : MeasurableSet {p : ℝ × (I → ℝ) | F (Function.update p.2 i p.1) ≠ z} :=
    (measurableSet_eq_fun (hF.comp hm) measurable_const).compl
  have he : ∀ᵐ p ∂(μ i).prod (Measure.infinitePi μ),
      F (Function.update p.2 i p.1) ≠ z := by
    apply (Measure.ae_prod_iff_ae_ae hset).mpr
    apply (Measure.ae_ae_comm hset).mpr
    filter_upwards [h] with u hu
    filter_upwards [(μ i).ae_ne ((z-B u)/A)] with x hx
    rw [hu x]
    intro he
    apply hx
    apply (eq_div_iff hA).mpr
    linarith
  have hz : ∀ᵐ u ∂Measure.infinitePi μ, F u ≠ z := by
    rw [← infinitePi_map_coordinateUpdate μ i]
    exact (ae_map_iff hm.aemeasurable
      ((measurableSet_eq_fun hF measurable_const).compl)).mpr he
  rw [Measure.map_apply hF (measurableSet_singleton z)]
  exact measure_eq_zero_iff_ae_notMem.mpr hz

/-- A nondegenerate Gaussian component makes the actual diagonal law atomless. -/
theorem finiteDiagonalLaw_singleton_zero_of_gamma2_pos
    (t : PositiveTheta) (ω : Omega) (hω : 0 < ω.gamma2) (z : ℝ) :
    finiteDiagonalLaw t ω {z} = 0 := by
  letI : NullSingletonClass (coordinateLaw t ω none) := by
    apply nullSingletonClass_gaussianReal
    intro h
    have hzero : ω.gamma2 / t.val = 0 := congrArg (fun v : ℝ≥0 => (v : ℝ)) h
    exact (div_pos hω t.property).ne' hzero
  apply infinitePi_map_singleton_eq_zero_of_coordinateAffine (coordinateLaw t ω) none
    (seriesValue ω) (measurable_seriesValue ω) 1 one_ne_zero
    (fun u => naturalSum (centeredTerm ω u true) - naturalSum (centeredTerm ω u false))
  apply ae_of_all
  intro u x
  have hp : centeredTerm ω (Function.update u none x) true = centeredTerm ω u true := by
    funext k
    simp [centeredTerm]
  have hm : centeredTerm ω (Function.update u none x) false = centeredTerm ω u false := by
    funext k
    simp [centeredTerm]
  simp only [seriesValue, Function.update_self, hp, hm, one_mul]
  ring

/-- Updating a single term of a convergent natural-order series changes
its sum by exactly the change in that term. -/
theorem naturalSum_update_of_converges (f : ℕ → ℝ) (hf : NaturalConverges f)
    (k : ℕ) (c : ℝ) :
    naturalSum (Function.update f k c) = naturalSum f + c - f k := by
  apply naturalSum_eq_of_tendsto
  apply ((tendsto_naturalSum hf).add_const c |>.sub_const (f k)).congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [Finset.sum_update_of_mem (Finset.mem_range.mpr hn)]
  rw [Finset.sdiff_singleton_eq_erase]
  have hs := Finset.sum_erase_add (Finset.range n) f (Finset.mem_range.mpr hn)
  linarith

private theorem centeredTerm_update_same (ω : Omega) (u : Option (Bool × ℕ) → ℝ)
    (sign : Bool) (k : ℕ) (x : ℝ) :
    centeredTerm ω (Function.update u (some (sign,k)) x) sign =
      Function.update (centeredTerm ω u sign) k
        ((if sign then ω.alphaPlus k else ω.alphaMinus k)*(x-1)) := by
  funext j
  by_cases h : j = k
  · subst j; simp [centeredTerm]
  · simp [centeredTerm, h]

private theorem centeredTerm_update_other (ω : Omega) (u : Option (Bool × ℕ) → ℝ)
    (sign : Bool) (k : ℕ) (x : ℝ) :
    centeredTerm ω (Function.update u (some (sign,k)) x) (!sign) =
      centeredTerm ω u (!sign) := by
  funext j
  cases sign <;> simp [centeredTerm]

/-- Every nonzero positive spectral coefficient makes the physical diagonal
law atomless, including when the Gaussian component vanishes. -/
theorem finiteDiagonalLaw_singleton_zero_of_alphaPlus_ne_zero
    (t : PositiveTheta) (ω : Omega) (k : ℕ) (hk : ω.alphaPlus k ≠ 0) (z : ℝ) :
    finiteDiagonalLaw t ω {z} = 0 := by
  let i := some (true,k)
  letI : NullSingletonClass (coordinateLaw t ω i) := by
    change NullSingletonClass (gammaMeasure t.val t.val)
    unfold gammaMeasure
    infer_instance
  apply infinitePi_map_singleton_eq_zero_of_coordinateAffine (coordinateLaw t ω) i
    (seriesValue ω) (measurable_seriesValue ω) (ω.alphaPlus k) hk
    (fun u => seriesValue ω u - ω.alphaPlus k * u i)
  filter_upwards [gammaSeriesConverge t ω] with u hu
  intro x
  change seriesValue ω (Function.update u (some (true,k)) x) = _
  rw [seriesValue, Function.update_of_ne (by simp : (none : Option (Bool × ℕ)) ≠ some (true,k))]
  have he := centeredTerm_update_other ω u true k x
  simp only [Bool.not_true] at he
  rw [centeredTerm_update_same, he]
  rw [naturalSum_update_of_converges _ hu.1]
  simp only [ite_true, centeredTerm, seriesValue, i]
  ring

/-- Every nonzero negative spectral coefficient likewise removes all atoms. -/
theorem finiteDiagonalLaw_singleton_zero_of_alphaMinus_ne_zero
    (t : PositiveTheta) (ω : Omega) (k : ℕ) (hk : ω.alphaMinus k ≠ 0) (z : ℝ) :
    finiteDiagonalLaw t ω {z} = 0 := by
  let i := some (false,k)
  letI : NullSingletonClass (coordinateLaw t ω i) := by
    change NullSingletonClass (gammaMeasure t.val t.val)
    unfold gammaMeasure
    infer_instance
  apply infinitePi_map_singleton_eq_zero_of_coordinateAffine (coordinateLaw t ω) i
    (seriesValue ω) (measurable_seriesValue ω) (-ω.alphaMinus k) (neg_ne_zero.mpr hk)
    (fun u => seriesValue ω u + ω.alphaMinus k * u i)
  filter_upwards [gammaSeriesConverge t ω] with u hu
  intro x
  change seriesValue ω (Function.update u (some (false,k)) x) = _
  rw [seriesValue, Function.update_of_ne (by simp : (none : Option (Bool × ℕ)) ≠ some (false,k))]
  have he := centeredTerm_update_other ω u false k x
  simp only [Bool.not_false] at he
  rw [he, centeredTerm_update_same]
  rw [naturalSum_update_of_converges _ hu.2]
  simp only [Bool.false_eq_true, ite_false, centeredTerm, seriesValue, i]
  ring

/-- With no spectral coefficients, the physical diagonal is its pinned
Gaussian coordinate, including the zero-variance Dirac case. -/
theorem finiteDiagonalLaw_eq_gaussian_of_spectral_zero
    (t : PositiveTheta) (ω : Omega)
    (hp : ∀ k, ω.alphaPlus k = 0) (hm : ∀ k, ω.alphaMinus k = 0) :
    finiteDiagonalLaw t ω = gaussianReal ω.gamma1
      ⟨ω.gamma2/t.val, div_nonneg ω.gamma2_nonneg t.property.le⟩ := by
  have hs : seriesValue ω = (fun u => u none) := by
    funext u
    have hzero : naturalSum (fun _ : ℕ => (0 : ℝ)) = 0 := by
      rw [naturalSum_eq_tsum (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))]
      simp
    have hp' : centeredTerm ω u true = (fun _ => 0) := by
      funext k; simp [centeredTerm, hp]
    have hm' : centeredTerm ω u false = (fun _ => 0) := by
      funext k; simp [centeredTerm, hm]
    rw [seriesValue, hp', hm', hzero]
    ring
  rw [finiteDiagonalLaw, hs, seriesInputLaw_map_eval]
  rfl

/-- A nonzero signed boundary point has no atom at zero in its scalar
physical diagonal law. Nonzero deterministic translations are included. -/
theorem finiteDiagonalLaw_singleton_zero_of_nonzero
    (t : PositiveTheta) (ω : Omega) (hω : ω.gamma1 ≠ 0 ∨ 0 < ω.delta) :
    finiteDiagonalLaw t ω {0} = 0 := by
  classical
  by_cases hp : ∃ k, ω.alphaPlus k ≠ 0
  · obtain ⟨k,hk⟩ := hp
    exact finiteDiagonalLaw_singleton_zero_of_alphaPlus_ne_zero t ω k hk 0
  by_cases hm : ∃ k, ω.alphaMinus k ≠ 0
  · obtain ⟨k,hk⟩ := hm
    exact finiteDiagonalLaw_singleton_zero_of_alphaMinus_ne_zero t ω k hk 0
  by_cases hg : 0 < ω.gamma2
  · exact finiteDiagonalLaw_singleton_zero_of_gamma2_pos t ω hg 0
  push Not at hp hm
  have hg0 : ω.gamma2 = 0 := le_antisymm (not_lt.mp hg) ω.gamma2_nonneg
  have hd : ω.delta = 0 := by simp [Omega.delta, hg0, hp, hm]
  have h1 : ω.gamma1 ≠ 0 := hω.resolve_right (by rw [hd]; exact lt_irrefl 0)
  rw [finiteDiagonalLaw_eq_gaussian_of_spectral_zero t ω hp hm]
  have hz : (⟨ω.gamma2/t.val, div_nonneg ω.gamma2_nonneg t.property.le⟩ : ℝ≥0) = 0 := by
    ext; simp [hg0]
  rw [hz]
  change (gaussianReal ω.gamma1 (0 : NNReal)) {0} = 0
  rw [gaussianReal_zero_var]
  simp [h1]

/-- Compact families of nonzero signed states have uniformly vanishing scalar small balls. -/
theorem exists_uniform_finiteDiagonalLaw_small_ball (t : PositiveTheta) (C : Set Omega)
    (hC : IsCompact C) (hzero : ∀ ω ∈ C, ω.gamma1 ≠ 0 ∨ 0 < ω.delta)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ C, finiteDiagonalLaw t a (Icc (-δ) δ) < ε := by
  let r (j : ℕ) : ℝ := 1 / ((j : ℝ)+1)
  let S (j : ℕ) : Set ℝ := Icc (-r j) (r j)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hrmono : Antitone r := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.mpr hij) le_rfl)
  have hSmono : Antitone S := fun _ _ hij =>
    Icc_subset_Icc (neg_le_neg (hrmono hij)) (hrmono hij)
  have hS : (⋂ j, S j) = {0} := by
    ext x
    constructor
    · intro hx
      apply mem_singleton_iff.mpr
      by_contra hx0
      have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨j,hj⟩ := (ht.eventually_lt_const (abs_pos.mpr hx0)).exists
      have hbound := mem_iInter.mp hx j
      exact (not_lt_of_ge (abs_le.mpr hbound)) hj
    · rintro rfl
      exact mem_iInter.mpr fun j => ⟨by linarith [hr j], (hr j).le⟩
  let U (j : ℕ) := interior {a : Omega | finiteDiagonalLaw t a (S j) < ε}
  have hcover : C ⊆ ⋃ j, U j := by
    intro a ha
    have ht := tendsto_measure_iInter_atTop (μ := finiteDiagonalLaw t a)
      (fun j => (isClosed_Icc.measurableSet : MeasurableSet (S j)).nullMeasurableSet)
      hSmono ⟨0, measure_ne_top _ _⟩
    rw [hS, finiteDiagonalLaw_singleton_zero_of_nonzero t a (hzero a ha)] at ht
    obtain ⟨j,hj⟩ := (ht.eventually_lt_const hε).exists
    refine mem_iUnion.mpr ⟨j, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      ((continuous_finiteDiagonalLaw t).tendsto a)
      (isClosed_Icc : IsClosed (S j))
    exact eventually_lt_of_limsup_lt (hp.trans_lt hj)
  have hUmono : Monotone U := by
    intro i j hij
    apply interior_mono
    intro a ha
    exact (measure_mono (hSmono hij)).trans_lt ha
  obtain ⟨j,hj⟩ := hC.elim_directed_cover U (fun _ => isOpen_interior) hcover
    hUmono.directed_le
  refine ⟨r j,hr j,fun a ha => ?_⟩
  exact (interior_subset : U j ⊆ {a : Omega | finiteDiagonalLaw t a (S j) < ε}) (hj ha)


/-- Homogeneous scaling on the full signed orbital boundary; the Gaussian
variance scales quadratically, while particles and signed trace scale linearly. -/
def scaleSignedBoundary (r : ℝ) (hr : 0 ≤ r) (ω : Omega) : Omega where
  alphaPlus := fun k => r * ω.alphaPlus k
  alphaMinus := fun k => r * ω.alphaMinus k
  gamma1 := r * ω.gamma1
  gamma2 := r^2 * ω.gamma2
  plus_nonneg := fun k => mul_nonneg hr (ω.plus_nonneg k)
  minus_nonneg := fun k => mul_nonneg hr (ω.minus_nonneg k)
  plus_antitone := fun _ _ hij => mul_le_mul_of_nonneg_left (ω.plus_antitone hij) hr
  minus_antitone := fun _ _ hij => mul_le_mul_of_nonneg_left (ω.minus_antitone hij) hr
  plus_sq_summable := by simpa only [mul_pow] using ω.plus_sq_summable.mul_left (r^2)
  minus_sq_summable := by simpa only [mul_pow] using ω.minus_sq_summable.mul_left (r^2)
  gamma2_nonneg := mul_nonneg (sq_nonneg r) ω.gamma2_nonneg

@[simp] theorem scaleSignedBoundary_delta (r : ℝ) (hr : 0 ≤ r) (ω : Omega) :
    (scaleSignedBoundary r hr ω).delta = r^2 * ω.delta := by
  simp only [Omega.delta, scaleSignedBoundary, mul_pow, tsum_mul_left]
  ring

private theorem gammaFactor_mul_scale (a r t x : ℝ) :
    gammaFactor (r*a) t x = gammaFactor a t (r*x) := by
  unfold gammaFactor
  push_cast
  congr 2 <;> ring

/-- The actual pinned physical diagonal scales with the signed boundary. -/
theorem finiteDiagonalLaw_scaleSignedBoundary (t : PositiveTheta)
    (r : ℝ) (hr : 0 ≤ r) (ω : Omega) :
    finiteDiagonalLaw t (scaleSignedBoundary r hr ω) =
      (finiteDiagonalLaw t ω).map (r * ·) := by
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_map_mul, charFun_finiteDiagonalLaw, charFun_finiteDiagonalLaw]
  simp only [characteristic, scaleSignedBoundary, gammaFactor_mul_scale]
  have hm (k : ℕ) : gammaFactor (-(r*ω.alphaMinus k)) t.val x =
      gammaFactor (-ω.alphaMinus k) t.val (r*x) := by
    rw [← mul_neg, gammaFactor_mul_scale]
  simp_rw [hm]
  congr 2
  push_cast
  congr 1
  ring

/-- A compact section of the nonzero signed scaling rays. -/
def signedBoundaryUnitShell : Set Omega :=
  omegaBox 1 ∩ {ω | |ω.gamma1| = 1 ∨ ω.delta = 1}

theorem isCompact_signedBoundaryUnitShell : IsCompact signedBoundaryUnitShell := by
  apply (isCompact_omegaBox (by norm_num : (0 : ℝ) ≤ 1)).inter_right
  exact (isClosed_eq continuous_gamma1.abs continuous_const).union
    (isClosed_eq continuous_delta continuous_const)

private theorem normalizedSignedBoundary_mem_shell (ω : Omega)
    (hr : 0 < max |ω.gamma1| (Real.sqrt ω.delta)) :
    scaleSignedBoundary (max |ω.gamma1| (Real.sqrt ω.delta))⁻¹
      (inv_nonneg.mpr hr.le) ω ∈ signedBoundaryUnitShell := by
  let r := max |ω.gamma1| (Real.sqrt ω.delta)
  have hr' : 0 < r := hr
  have ha : |ω.gamma1| ≤ r := le_max_left _ _
  have hd : Real.sqrt ω.delta ≤ r := le_max_right _ _
  have hd2 : ω.delta ≤ r^2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) hr'.le).mpr hd
    simpa [Real.sq_sqrt (omega_delta_nonneg ω)] using h
  have hgamma : |(scaleSignedBoundary r⁻¹ (inv_nonneg.mpr hr'.le) ω).gamma1| =
      |ω.gamma1|/r := by
    simp [scaleSignedBoundary, abs_mul, abs_of_pos hr', div_eq_mul_inv, mul_comm]
  have hdelta : (scaleSignedBoundary r⁻¹ (inv_nonneg.mpr hr'.le) ω).delta =
      ω.delta/r^2 := by rw [scaleSignedBoundary_delta]; field_simp
  refine ⟨?_, ?_⟩
  · change |(scaleSignedBoundary r⁻¹ _ ω).gamma1| ≤ 1 ∧
      (scaleSignedBoundary r⁻¹ _ ω).delta ≤ 1^2
    rw [hgamma,hdelta]
    exact ⟨(div_le_one hr').mpr ha, by simpa using (div_le_one (sq_pos_of_pos hr')).mpr hd2⟩
  · change |(scaleSignedBoundary r⁻¹ _ ω).gamma1| = 1 ∨
      (scaleSignedBoundary r⁻¹ _ ω).delta = 1
    rw [hgamma,hdelta]
    rcases le_total |ω.gamma1| (Real.sqrt ω.delta) with h | h
    · right
      have he : r = Real.sqrt ω.delta := max_eq_right h
      rw [he, Real.sq_sqrt (omega_delta_nonneg ω)]
      exact div_self (by intro hzero; rw [he, hzero, Real.sqrt_zero] at hr'; exact lt_irrefl _ hr')
    · left
      have he : r = |ω.gamma1| := max_eq_left h
      rw [← he]
      exact div_self hr'.ne'

/-- The physical scalar diagonal escapes every fixed bounded interval
when the full signed boundary point escapes compact sets. -/
theorem eventually_finiteDiagonalLaw_Icc_small (t : PositiveTheta)
    (R : ℝ) (hR : 0 ≤ R) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ ω : Omega in cocompact Omega,
      finiteDiagonalLaw t ω (Icc (-R) R) < ε := by
  have hnonzero : ∀ ω ∈ signedBoundaryUnitShell, ω.gamma1 ≠ 0 ∨ 0 < ω.delta := by
    intro ω hω
    rcases hω.2 with h | h
    · left; intro h0; simp [h0] at h
    · right; rw [h]; norm_num
  obtain ⟨δ,hδ,hsmall⟩ := exists_uniform_finiteDiagonalLaw_small_ball t
    signedBoundaryUnitShell isCompact_signedBoundaryUnitShell hnonzero hε
  let A := R/δ+1
  have hA : 0 < A := by dsimp [A]; positivity
  filter_upwards [(isCompact_omegaBox hA.le).compl_mem_cocompact] with ω hω
  let r := max |ω.gamma1| (Real.sqrt ω.delta)
  have hlarge : A < r := by
    by_contra h
    have hr : r ≤ A := not_lt.mp h
    apply hω
    refine ⟨(le_max_left _ _).trans hr, ?_⟩
    have hs : Real.sqrt ω.delta ≤ A := (le_max_right _ _).trans hr
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) hA.le).mpr hs
    simpa [Real.sq_sqrt (omega_delta_nonneg ω)] using hsq
  have hr : 0 < r := hA.trans hlarge
  let v := scaleSignedBoundary r⁻¹ (inv_nonneg.mpr hr.le) ω
  have hv : v ∈ signedBoundaryUnitShell := normalizedSignedBoundary_mem_shell ω hr
  have hRr : R/r ≤ δ := by
    apply (div_le_iff₀ hr).mpr
    have h1 : R/δ < r := by dsimp [A] at hlarge; linarith
    have h2 := (div_lt_iff₀ hδ).mp h1
    nlinarith
  calc
    finiteDiagonalLaw t ω (Icc (-R) R) ≤
        finiteDiagonalLaw t ω ((r⁻¹ * ·) ⁻¹' Icc (-δ) δ) := by
      apply measure_mono
      intro x hx
      apply abs_le.mp
      rw [abs_mul, abs_inv, abs_of_pos hr]
      have hx' : |x| ≤ R := abs_le.mpr hx
      calc
        r⁻¹ * |x| ≤ r⁻¹ * R := mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr hr.le)
        _ = R/r := by ring
        _ ≤ δ := hRr
    _ = finiteDiagonalLaw t v (Icc (-δ) δ) := by
      rw [finiteDiagonalLaw_scaleSignedBoundary, Measure.map_apply (by fun_prop) measurableSet_Icc]
    _ < ε := hsmall v hv

private theorem signed_bottom_between_extremes (a : Array) (ha : IsInterlacing a) (k : ℕ) :
    (a k).val (Fin.last k) ≤ (a 0).val 0 ∧ (a 0).val 0 ≤ (a k).val 0 := by
  induction k with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    constructor
    · exact ((ha k (Fin.last k)).1).trans ih.1
    · exact ih.2.trans ((ha k (0 : Fin (k+1))).2)

/-- Consistency bounds a bounded finite row by the same bounded scalar
physical diagonal, with both signed extremes retained. -/
theorem boundaryDACorner_coordinate_box_le (k : ℕ) (ω : Omega) (R : ℝ) :
    boundaryDACorner k ω {b | ∀ i, |b.val i| ≤ R} ≤
      finiteDiagonalLaw Approximation.thetaOne ω (Icc (-R) R) := by
  have hbox : MeasurableSet {b : Row (k+1) | ∀ i, |b.val i| ≤ R} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have hi : Measurable (fun b : Row (k+1) => |b.val i|) :=
      (((continuous_apply i).comp
        (continuous_subtype_val : Continuous (fun b : Row (k+1) => b.val))).abs).measurable
    exact measurableSet_le hi measurable_const
  have hm : Measurable (fun b : Row 1 => b.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  rw [boundaryDACorner_apply, Measure.map_apply (measurable_pi_apply k) hbox]
  rw [← boundaryDACorner_bottom, boundaryDACorner_apply,
    Measure.map_map hm (measurable_pi_apply 0),
    Measure.map_apply (hm.comp (measurable_pi_apply 0)) measurableSet_Icc]
  apply measure_mono_ae
  filter_upwards [(unitaryOrbitalBoundary.classification.1 ω).1.1] with a ha
  intro h
  have hab := signed_bottom_between_extremes a ha k
  exact ⟨(abs_le.mp (h (Fin.last k))).1.trans hab.1,
    hab.2.trans (abs_le.mp (h 0)).2⟩

/-- Every actual signed boundary link carries C₀ into C₀. The proof uses
weak continuity, the homogeneous physical diagonal and coherent interlacing. -/
theorem preservesC0_boundaryDACorner (k : ℕ) : PreservesC0 (boundaryDACorner k) := by
  apply preservesC0_of_compact_escape _ (continuous_boundaryDACorner k)
  intro C hC
  have hn : Continuous (fun b : Row (k+1) => ‖b.val‖) := continuous_subtype_val.norm
  obtain ⟨R,hR⟩ := hC.bddAbove_image hn.continuousOn
  let A := max R 0
  have hA : 0 ≤ A := le_max_right _ _
  have hsub : C ⊆ {b : Row (k+1) | ∀ i, |b.val i| ≤ A} := by
    intro b hb i
    have hi : |b.val i| ≤ ‖b.val‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm b.val i
    exact hi.trans ((hR (mem_image_of_mem _ hb)).trans (le_max_left _ _))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_finiteDiagonalLaw_Icc_small Approximation.thetaOne A hA
    (ENNReal.ofReal_pos.mpr hε)] with ω hω
  rw [dist_zero_right, Real.norm_of_nonneg (measureReal_nonneg)]
  have he := (measure_mono hsub).trans (boundaryDACorner_coordinate_box_le k ω A)
  have hb : boundaryDACorner k ω C < ENNReal.ofReal ε := he.trans_lt hω
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hb |>
    fun h => by simpa only [Measure.real, ENNReal.toReal_ofReal hε.le] using h

end ISDE
