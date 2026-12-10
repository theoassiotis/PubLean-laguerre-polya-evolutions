module

public import HuaPickrell.FinitePaths

public import HuaPickrell.Definitions
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Measure.SubFinite
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Tactic

/-! Finite Hua–Pickrell normalization, with the conventions of Definitions.

The scalar envelope and the endpoint-counting argument adapt the elementary
normalization proof in OV.HuaPickrellIntegrability, OV.VandermondeBound and
OV.EnsemblePositiveMass in the bundled `OV` library, to the ascending chamber and beta = 2.
No closed-form normalizing constant or compatibility identity is assumed. 
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace HuaPickrell

set_option backward.isDefEq.respectTransparency false

lemma speed_pos (s : ℂ) (n : ℕ) (x : ℝ) : 0 < speed s n x := by
  unfold speed a
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

lemma continuous_speed (s : ℂ) (n : ℕ) : Continuous (speed s n) := by
  unfold speed a
  simp only [Real.rpow_eq_pow]
  apply Continuous.mul
  · exact (by fun_prop : Continuous (fun x : ℝ => 1 + x ^ 2)).rpow_const (fun x => Or.inl (by positivity))
  · fun_prop

lemma continuous_vandermonde (n : ℕ) : Continuous (@vandermonde n) := by
  unfold vandermonde
  fun_prop

lemma continuous_hpWeight (s : ℂ) (n : ℕ) : Continuous (hpWeight s n) := by
  unfold hpWeight
  exact ((continuous_vandermonde n).comp continuous_subtype_val).pow 2 |>.mul
    (continuous_finsetProd _ fun i _ => (continuous_speed s n).comp (continuous_apply i |>.comp continuous_subtype_val))

lemma hpWeight_nonneg (s : ℂ) (n : ℕ) (x : Chamber n) : 0 ≤ hpWeight s n x := by
  exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => (speed_pos s n _).le)

lemma vandermonde_pos_of_strict {n : ℕ} (x : Chamber n) (hx : Strict x) :
    0 < vandermonde x.val := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  exact sub_pos.mpr (hx (Finset.mem_filter.mp hj).2)

lemma hpWeight_pos_of_strict {n : ℕ} (s : ℂ) (x : Chamber n) (hx : Strict x) :
    0 < hpWeight s n x := by
  exact mul_pos (sq_pos_of_pos (vandermonde_pos_of_strict x hx))
    (Finset.prod_pos fun i _ => speed_pos s n _)

private lemma prod_pair_endpoints {M : Type*} [CommMonoid M] {n : ℕ} (g : Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), g i * g j) =
      ∏ i, g i ^ (n - 1) := by
  classical
  have hsplit (i j : Fin n) :
      (if i < j then g i * g j else 1) =
        (if i < j then g i else 1) * (if i < j then g j else 1) := by
    split_ifs <;> simp
  simp_rw [Finset.prod_filter, hsplit, Finset.prod_mul_distrib]
  conv_lhs => arg 2; rw [Finset.prod_comm]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hgt : (Finset.univ.filter (fun j : Fin n => i < j)) = Finset.Ioi i := by ext j; simp
  have hlt : (Finset.univ.filter (fun j : Fin n => j < i)) = Finset.Iio i := by ext j; simp
  rw [← Finset.prod_filter, ← Finset.prod_filter, hgt, hlt,
    Finset.prod_const, Finset.prod_const, ← pow_add, Fin.card_Ioi, Fin.card_Iio]
  congr 1
  have := i.isLt
  omega

lemma vandermonde_sq_le {n : ℕ} (x : Fin n → ℝ) :
    vandermonde x ^ 2 ≤ ∏ i, (a (x i)) ^ (n - 1) := by
  classical
  unfold vandermonde
  simp_rw [← Finset.prod_pow]
  calc
    _ ≤ ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), a (x i) * a (x j) := by
      apply Finset.prod_le_prod₀
      · intro i _; exact Finset.prod_nonneg fun j _ => sq_nonneg _
      · intro i _
        apply Finset.prod_le_prod₀ (fun j _ => sq_nonneg _)
        intro j _
        unfold a
        nlinarith [sq_nonneg (1 + x i * x j)]
    _ = _ := prod_pair_endpoints _

lemma speed_one_le_envelope (s : ℂ) (x : ℝ) :
    speed s 1 x ≤ Real.exp (|s.im| * Real.pi) * (1 + x ^ 2) ^ (-(s.re + 1)) := by
  have ht : |Real.arctan x| ≤ Real.pi / 2 := (abs_lt.mpr (Real.arctan_mem_Ioo x)).le
  have he : 2 * s.im * Real.arctan x ≤ |s.im| * Real.pi := by
    calc
      _ ≤ |2 * s.im * Real.arctan x| := le_abs_self _
      _ = 2 * |s.im| * |Real.arctan x| := by simp [abs_mul]
      _ ≤ _ := by nlinarith [abs_nonneg s.im]
  unfold speed a
  have hr : -s.re - (1 : ℝ) = -(s.re + 1) := by ring
  norm_num only [Nat.cast_one]
  rw [hr]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (Real.rpow_nonneg (by positivity) _)).trans_eq (mul_comm _ _)

lemma integrable_speed_one (s : ℂ) (hs : -(1 / 2 : ℝ) < s.re) :
    Integrable (speed s 1) (volume : Measure ℝ) := by
  have hb : Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 1))) := by
    have hdim : (Module.finrank ℝ ℝ : ℝ) < 2 * (s.re + 1) := by
      norm_num only [Module.finrank_self, Nat.cast_one]
      linarith
    convert (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) hdim) using 1
    funext x
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  apply (hb.const_mul (Real.exp (|s.im| * Real.pi))).mono'
    (continuous_speed s 1).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (speed_pos s 1 x)]
  exact speed_one_le_envelope s x

lemma speed_cancel_growth (s : ℂ) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    speed s n x * a x ^ (n - 1) = speed s 1 x := by
  unfold speed
  simp only [Real.rpow_eq_pow]
  rw [mul_right_comm, ← Real.rpow_natCast (a x) (n - 1), ← Real.rpow_add (by unfold a; positivity)]
  congr 2
  rw [Nat.cast_sub hn, Nat.cast_one]
  ring

lemma hpWeight_le_product (s : ℂ) {n : ℕ} (hn : 0 < n) (x : Chamber n) :
    hpWeight s n x ≤ ∏ i, speed s 1 (x.val i) := by
  calc
    hpWeight s n x ≤ (∏ i, speed s n (x.val i)) * ∏ i, a (x.val i) ^ (n - 1) := by
      rw [hpWeight, mul_comm]
      exact mul_le_mul_of_nonneg_left (vandermonde_sq_le x.val)
        (Finset.prod_nonneg fun i _ => (speed_pos s n _).le)
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => speed_cancel_growth s hn _

lemma chamber_measurable (n : ℕ) : MeasurableSet {x : Fin n → ℝ | Monotone x} :=
  isClosed_monotone.measurableSet

lemma measurableEmbedding_chamber_val (n : ℕ) :
    MeasurableEmbedding (Subtype.val : Chamber n → Fin n → ℝ) :=
  (Topology.IsClosedEmbedding.subtypeVal isClosed_monotone).measurableEmbedding

lemma chamberVolume_map_val (n : ℕ) :
    (chamberVolume n).map Subtype.val =
      (volume : Measure (Fin n → ℝ)).restrict {x | Monotone x} := by
  change ((volume : Measure (Fin n → ℝ)).comap (Subtype.val : Chamber n → Fin n → ℝ)).map Subtype.val = _
  rw [(measurableEmbedding_chamber_val n).map_comap, Subtype.range_val]
  rfl

lemma integrable_hpWeight (s : ℂ) (n : ℕ) (hn : 0 < n)
    (hs : -(1 / 2 : ℝ) < s.re) : Integrable (hpWeight s n) (chamberVolume n) := by
  have hi : Integrable (fun x : Fin n → ℝ => ∏ i, speed s 1 (x i))
      (volume : Measure (Fin n → ℝ)) :=
    Integrable.fintype_prod (fun _ => integrable_speed_one s hs)
  have hr := hi.restrict (s := {x : Fin n → ℝ | Monotone x})
  rw [← chamberVolume_map_val n] at hr
  have he := hr.comp_measurable (measurable_subtype_coe : Measurable (Subtype.val : Chamber n → Fin n → ℝ))
  apply he.mono' (continuous_hpWeight s n).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (hpWeight_nonneg s n x)]
  exact hpWeight_le_product s hn x

lemma hpNormalizer_lt_top (s : ℂ) (n : ℕ) (hn : 0 < n)
    (hs : -(1 / 2 : ℝ) < s.re) : hpNormalizer s n < ∞ :=
  (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
    (hpWeight_nonneg s n))).mp (integrable_hpWeight s n hn hs).hasFiniteIntegral

private def orderedBox (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi univ (fun i => Ioo (2 * (i : ℝ)) (2 * (i : ℝ) + 1))

private lemma volume_orderedBox (n : ℕ) : volume (orderedBox n) = 1 := by
  unfold orderedBox
  rw [Real.volume_pi_Ioo]
  simp

private lemma orderedBox_strictMono {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ orderedBox n) :
    StrictMono x := by
  intro i j hij
  have hi := (Set.mem_pi.mp hx) i (Set.mem_univ i)
  have hj := (Set.mem_pi.mp hx) j (Set.mem_univ j)
  have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
  linarith [hi.2, hj.1]

lemma hpNormalizer_pos (s : ℂ) (n : ℕ) : 0 < hpNormalizer s n := by
  apply (lintegral_pos_iff_support (continuous_hpWeight s n).measurable.ennreal_ofReal).mpr
  change 0 < ((volume : Measure (Fin n → ℝ)).comap Subtype.val)
    (Function.support (fun x => ENNReal.ofReal (hpWeight s n x)))
  rw [(measurableEmbedding_chamber_val n).comap_apply]
  have hsub : orderedBox n ⊆ Subtype.val '' Function.support (fun x => ENNReal.ofReal (hpWeight s n x)) := by
    intro f hf
    let x : Chamber n := ⟨f, (orderedBox_strictMono hf).monotone⟩
    refine ⟨x, ?_, rfl⟩
    exact (ENNReal.ofReal_pos.mpr (hpWeight_pos_of_strict s x (orderedBox_strictMono hf))).ne'
  exact lt_of_lt_of_le (by rw [volume_orderedBox]; exact zero_lt_one) (measure_mono hsub)

 
lemma normalized_hpWeight_lintegral (s : ℂ) (n : ℕ) (hn : 0 < n)
    (hs : -(1 / 2 : ℝ) < s.re) :
    (∫⁻ x, (hpNormalizer s n)⁻¹ * ENNReal.ofReal (hpWeight s n x) ∂chamberVolume n) = 1 := by
  rw [lintegral_const_mul _ (continuous_hpWeight s n).measurable.ennreal_ofReal]
  exact ENNReal.inv_mul_cancel (hpNormalizer_pos s n).ne' (hpNormalizer_lt_top s n hn hs).ne

/-- The canonically normalized law, using precisely chamberVolume, with no factorial. -/
noncomputable def finiteHPLaw (s : ℂ) (n : ℕ) (hn : 0 < n)
    (hs : -(1 / 2 : ℝ) < s.re) : ProbabilityMeasure (Chamber n) :=
  ⟨(chamberVolume n).withDensity
      (fun x => (hpNormalizer s n)⁻¹ * ENNReal.ofReal (hpWeight s n x)),
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact normalized_hpWeight_lintegral s n hn hs⟩⟩

lemma isFiniteHPLaw_finiteHPLaw (s : ℂ) (n : ℕ) (hn : 0 < n)
    (hs : -(1 / 2 : ℝ) < s.re) : IsFiniteHPLaw s n (finiteHPLaw s n hn hs) :=
  ⟨hpNormalizer_pos s n, hpNormalizer_lt_top s n hn hs, rfl⟩

/-- Existence of the normalized finite Hua–Pickrell probability in the full source range. -/
theorem exists_finiteHPLaw (s : ℂ) (n : ℕ) (hn : 0 < n)
    (hs : -(1 / 2 : ℝ) < s.re) :
    ∃ μ : ProbabilityMeasure (Chamber n), IsFiniteHPLaw s n μ :=
  ⟨finiteHPLaw s n hn hs, isFiniteHPLaw_finiteHPLaw s n hn hs⟩

lemma IsFiniteHPLaw.unique {s : ℂ} {n : ℕ} {μ ν : ProbabilityMeasure (Chamber n)}
    (hμ : IsFiniteHPLaw s n μ) (hν : IsFiniteHPLaw s n ν) : μ = ν := by
  apply Subtype.ext
  exact hμ.2.2.trans hν.2.2.symm

/-- Uniqueness here concerns the specified density; invariance is a separate obligation. -/
theorem existsUnique_finiteHPLaw (s : ℂ) (n : ℕ) (hn : 0 < n)
    (hs : -(1 / 2 : ℝ) < s.re) :
    ∃! μ : ProbabilityMeasure (Chamber n), IsFiniteHPLaw s n μ := by
  obtain ⟨μ, hμ⟩ := exists_finiteHPLaw s n hn hs
  exact ⟨μ, hμ, fun ν hν => hν.unique hμ⟩

/-- Scalar speed reversibility passes through the determinant by row and column scaling. -/
theorem karlinMcGregor_detailedBalance_of_scalar {n : ℕ} (s : ℂ)
    (p : TransitionDensity) (t : Time)
    (hscalar : ∀ u v : ℝ, speed s n u * p t u v = speed s n v * p t v u)
    (x y : Chamber n) :
    (∏ i, speed s n (x.val i)) * karlinMcGregor p t x y =
      (∏ i, speed s n (y.val i)) * karlinMcGregor p t y x := by
  have hm : (fun i j : Fin n => speed s n (x.val i) * p t (x.val i) (y.val j)) =
      (fun i j : Fin n => speed s n (y.val j) * p t (y.val j) (x.val i)) := by
    funext i j
    exact hscalar _ _
  have hd := congrArg Matrix.det hm
  calc
    _ = Matrix.det (fun i j : Fin n => speed s n (x.val i) * p t (x.val i) (y.val j)) :=
      (Matrix.det_mul_column _ _).symm
    _ = _ := hd
    _ = (∏ i, speed s n (y.val i)) * Matrix.det (fun i j : Fin n => p t (y.val j) (x.val i)) :=
      Matrix.det_mul_row _ _
    _ = _ := by
      congr 1
      exact Matrix.det_transpose _

/-- The exact transformed density is reversible against the unnormalized HP weight.
This uses scalar detailed balance only, and does not assert existence of scalar kernels. -/
theorem hpDensity_detailedBalance_of_scalar {n : ℕ} (s : ℂ)
    (p : TransitionDensity) (t : Time)
    (hscalar : ∀ u v : ℝ, speed s n u * p t u v = speed s n v * p t v u)
    (x y : Chamber n) (hx : Strict x) (hy : Strict y) :
    hpWeight s n x * hpDensity s p t x y = hpWeight s n y * hpDensity s p t y x := by
  have hd := karlinMcGregor_detailedBalance_of_scalar s p t hscalar x y
  have hvx := (vandermonde_pos_of_strict x hx).ne'
  have hvy := (vandermonde_pos_of_strict y hy).ne'
  unfold hpWeight hpDensity
  field_simp
  exact hd

/-- Detailed balance implies invariance even if the density representation is specified
only at starts where the weight is nonzero. This avoids imposing any boundary-start
formula for the Vandermonde transform. -/
theorem invariant_withDensity_of_density_balance {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (κ : Kernel X X) [IsMarkovKernel κ]
    (w : X → ℝ≥0∞) (k : X → X → ℝ≥0∞) (hw : Measurable w)
    (hk : Measurable (Function.uncurry k))
    (hκ : ∀ x, w x ≠ 0 → κ x = ν.withDensity (k x))
    (hbalance : ∀ x y, w x * k x y = w y * k y x) :
    κ ∘ₘ ν.withDensity w = ν.withDensity w := by
  have hsection (x : X) : Measurable (k x) :=
    hk.comp (measurable_const.prodMk measurable_id)
  have hweighted (x : X) (A : Set X) (hA : MeasurableSet A) :
      w x * κ x A = ∫⁻ y in A, w x * k x y ∂ν := by
    by_cases hx : w x = 0
    · simp [hx]
    · rw [hκ x hx, withDensity_apply _ hA, lintegral_const_mul _ (hsection x)]
  have hmass (y : X) : w y * (∫⁻ x, k y x ∂ν) = w y := by
    by_cases hy : w y = 0
    · simp [hy]
    · have hm : (∫⁻ x, k y x ∂ν) = 1 := by
        calc
          _ = (ν.withDensity (k y)) univ := by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          _ = κ y univ := by rw [hκ y hy]
          _ = 1 := measure_univ
      rw [hm, mul_one]
  ext A hA
  rw [Measure.bind_apply hA κ.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hw (κ.measurable_coe hA)]
  simp only [Pi.mul_apply]
  simp_rw [hweighted _ A hA]
  rw [lintegral_lintegral_swap]
  · simp_rw [hbalance, lintegral_const_mul _ (hsection _), hmass]
    rw [withDensity_apply _ hA]
  · exact ((hw.comp measurable_fst).mul hk).aemeasurable

lemma strict_of_vandermonde_ne_zero {n : ℕ} (x : Chamber n)
    (hv : vandermonde x.val ≠ 0) : Strict x := by
  classical
  intro i j hij
  have hi := Finset.prod_ne_zero_iff.mp hv i (Finset.mem_univ i)
  have hj := Finset.prod_ne_zero_iff.mp hi j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
  exact lt_of_le_of_ne (x.property hij.le) (fun he => hj (by rw [he, sub_self]))

lemma hpWeight_eq_zero_of_not_strict {n : ℕ} (s : ℂ) (x : Chamber n)
    (hx : ¬ Strict x) : hpWeight s n x = 0 := by
  have hv : vandermonde x.val = 0 := by
    by_contra hv
    exact hx (strict_of_vandermonde_ne_zero x hv)
  simp [hpWeight, hv]



theorem hpDensity_detailedBalance_all_of_scalar {n : ℕ} (s : ℂ)
    (p : TransitionDensity) (t : Time)
    (hscalar : ∀ u v : ℝ, speed s n u * p t u v = speed s n v * p t v u)
    (x y : Chamber n) :
    hpWeight s n x * hpDensity s p t x y = hpWeight s n y * hpDensity s p t y x := by
  by_cases hvx : vandermonde x.val = 0
  · simp [hpWeight, hpDensity, hvx]
  by_cases hvy : vandermonde y.val = 0
  · simp [hpWeight, hpDensity, hvy]
  exact hpDensity_detailedBalance_of_scalar s p t hscalar x y
    (strict_of_vandermonde_ne_zero x hvx) (strict_of_vandermonde_ne_zero y hvy)

lemma measurable_hpDensity_of_scalar {n : ℕ} (s : ℂ) (p : TransitionDensity) (t : Time)
    (hp : Measurable (fun z : ℝ × ℝ => p t z.1 z.2)) :
    Measurable (fun z : Chamber n × Chamber n => hpDensity s p t z.1 z.2) := by
  unfold hpDensity karlinMcGregor
  apply Measurable.mul
  · exact measurable_const.mul
      (((continuous_vandermonde n).measurable.comp (measurable_subtype_coe.comp measurable_snd)).div
       ((continuous_vandermonde n).measurable.comp (measurable_subtype_coe.comp measurable_fst)))
  · simp only [Matrix.det_apply']
    apply Finset.measurable_sum
    intro σ _
    apply Measurable.const_mul
    apply Finset.measurable_prod
    intro i _
    have hx : Measurable (fun z : Chamber n × Chamber n => z.1.val (σ i)) :=
      (measurable_pi_apply (σ i)).comp ((measurableEmbedding_chamber_val n).measurable.comp measurable_fst)
    have hy : Measurable (fun z : Chamber n × Chamber n => z.2.val i) :=
      (measurable_pi_apply i).comp ((measurableEmbedding_chamber_val n).measurable.comp measurable_snd)
    exact hp.comp (hx.prodMk hy)

lemma sigmaFinite_chamberVolume (n : ℕ) : SigmaFinite (chamberVolume n) := by
  apply SigmaFinite.of_map (chamberVolume n) (measurableEmbedding_chamber_val n).measurable.aemeasurable
  rw [chamberVolume_map_val]
  infer_instance

/-- Stationarity in Proposition 4.4, conditional only on the exact interior kernel
formula, scalar joint measurability and scalar speed reversibility. Closed-start
transition formulas are not assumed. -/
theorem isInvariant_finiteHPLaw_of_scalar_balance {n : ℕ} (s : ℂ) (hn : 0 < n)
    (hs : -(1 / 2 : ℝ) < s.re) (p : TransitionDensity)
    (P : MarkovSemigroup (Chamber n)) (hP : HasHPInteriorDensity s p P)
    (hp : ∀ t : Time, 0 < t → Measurable (fun z : ℝ × ℝ => p t z.1 z.2))
    (hscalar : ∀ t : Time, 0 < t → ∀ u v : ℝ,
      speed s n u * p t u v = speed s n v * p t v u) :
    IsInvariant P (finiteHPLaw s n hn hs) := by
  intro t
  obtain rfl | ht := eq_zero_or_pos t
  · rw [P.zero]
    exact Measure.id_comp
  let : IsMarkovKernel (P.kernel t) := P.isMarkov t
  let : SigmaFinite (chamberVolume n) := sigmaFinite_chamberVolume n
  apply invariant_withDensity_of_density_balance (chamberVolume n) (P.kernel t)
    (fun x => (hpNormalizer s n)⁻¹ * ENNReal.ofReal (hpWeight s n x))
    (fun x y => ENNReal.ofReal (hpDensity s p t x y))
  · exact measurable_const.mul (continuous_hpWeight s n).measurable.ennreal_ofReal
  · exact (measurable_hpDensity_of_scalar s p t (hp t ht)).ennreal_ofReal
  · intro x hx
    apply (hP t ht x _).2
    by_contra hstrict
    apply hx
    simp [hpWeight_eq_zero_of_not_strict s x hstrict]
  · intro x y
    simp only [mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (hpWeight_nonneg s n x),
      ← ENNReal.ofReal_mul (hpWeight_nonneg s n y)]
    exact congrArg ENNReal.ofReal (hpDensity_detailedBalance_all_of_scalar s p t (hscalar t ht) x y)

lemma kernel_comp_mono {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) {μ ν : Measure X} (hμν : μ ≤ ν) : κ ∘ₘ μ ≤ κ ∘ₘ ν := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.bind_apply hA κ.aemeasurable, Measure.bind_apply hA κ.aemeasurable]
  exact lintegral_mono' hμν le_rfl

/-- The positive and negative residual measures of two finite stationary measures
are stationary. This is the finite-measure version of total-variation contraction. -/
theorem invariant_sub_of_invariant {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : κ ∘ₘ μ = μ) (hν : κ ∘ₘ ν = ν) :
    κ ∘ₘ (μ - ν) = μ - ν := by
  have hle : μ ≤ (μ - ν) + ν := (Measure.sub_le_iff_le_add).mp le_rfl
  have htrans := kernel_comp_mono κ hle
  rw [Measure.comp_add, hμ, hν] at htrans
  have hres : μ - ν ≤ κ ∘ₘ (μ - ν) := Measure.sub_le_of_le_add htrans
  apply (Measure.eq_of_le_of_measure_univ_eq hres _).symm
  simp [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]

/-- Unsigned Hahn decomposition identifies the disjoint positive and negative residuals. -/
lemma mutuallySingular_sub_swap {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ - ν) ⟂ₘ (ν - μ) := by
  obtain ⟨A, hA⟩ := exists_isHahnDecomposition μ ν
  exact ⟨A, hA.measurableSet,
    Measure.sub_apply_eq_zero_of_restrict_le_restrict hA.le_on hA.measurableSet,
    Measure.sub_apply_eq_zero_of_restrict_le_restrict hA.ge_on_compl hA.measurableSet.compl⟩

/-- Positivity of transitions into every reference-positive measurable set forces
any nonzero stationary measure to dominate the reference measure in null sets. -/
theorem reference_absolutelyContinuous_invariant_of_reachability
    {X : Type*} [MeasurableSpace X] (κ : Kernel X X) (ρ ξ : Measure X)
    (S : Set X) (hS : MeasurableSet S) (hξ : κ ∘ₘ ξ = ξ) (hξ0 : ξ ≠ 0)
    (hentry : ∀ x, ∀ᵐ y ∂κ x, y ∈ S)
    (hreach : ∀ x ∈ S, ∀ A : Set X, MeasurableSet A → ρ A ≠ 0 → κ x A ≠ 0) :
    ρ ≪ ξ := by
  have hξS : ∀ᵐ x ∂ξ, x ∈ S := by
    rw [← hξ]
    exact Measure.ae_comp_of_ae_ae hS (Filter.Eventually.of_forall hentry)
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hξA
  have hzero : ∀ᵐ x ∂ξ, κ x A = 0 := by
    rw [← hξ, Measure.bind_apply hA κ.aemeasurable,
      lintegral_eq_zero_iff (κ.measurable_coe hA)] at hξA
    exact hξA
  have : (MeasureTheory.ae ξ).NeBot := ae_neBot.mpr hξ0
  obtain ⟨x, hxS, hxA⟩ := (hξS.and hzero).exists
  by_contra hρA
  exact hreach x hxS A hA hρA hxA

/-- Uniqueness of an invariant probability from positive transitions after entry
into a measurable state set. The argument uses stationary positive/negative residuals
and Hahn decomposition, rather than an unproved ergodic-decomposition theorem. -/
theorem invariant_probability_unique_of_reachability
    {X : Type*} [MeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ]
    (ρ : Measure X) (hρ : ρ ≠ 0) (S : Set X) (hS : MeasurableSet S)
    (hentry : ∀ x, ∀ᵐ y ∂κ x, y ∈ S)
    (hreach : ∀ x ∈ S, ∀ A : Set X, MeasurableSet A → ρ A ≠ 0 → κ x A ≠ 0)
    (μ ν : ProbabilityMeasure X)
    (hμ : κ ∘ₘ (μ : Measure X) = (μ : Measure X))
    (hν : κ ∘ₘ (ν : Measure X) = (ν : Measure X)) : μ = ν := by
  have hsub_eq (α β : ProbabilityMeasure X)
      (hz : (α : Measure X) - (β : Measure X) = 0) : α = β := by
    let : IsProbabilityMeasure (α : Measure X) := α.property
    let : IsProbabilityMeasure (β : Measure X) := β.property
    have hle : (α : Measure X) ≤ (β : Measure X) := by
      have ht : (α : Measure X) - (β : Measure X) ≤ 0 := hz.le
      simpa only [zero_add] using (Measure.sub_le_iff_le_add).mp ht
    apply Subtype.ext
    change (α : Measure X) = (β : Measure X)
    exact Measure.eq_of_le_of_measure_univ_eq hle (by simp)
  by_contra hne
  have hμν0 : (μ : Measure X) - (ν : Measure X) ≠ 0 := fun h => hne (hsub_eq μ ν h)
  have hνμ0 : (ν : Measure X) - (μ : Measure X) ≠ 0 := fun h => hne (hsub_eq ν μ h).symm
  have hρμν := reference_absolutelyContinuous_invariant_of_reachability κ ρ _ S hS
    (invariant_sub_of_invariant κ _ _ hμ hν) hμν0 hentry hreach
  have hρνμ := reference_absolutelyContinuous_invariant_of_reachability κ ρ _ S hS
    (invariant_sub_of_invariant κ _ _ hν hμ) hνμ0 hentry hreach
  exact hρ ((Measure.MutuallySingular.self_iff ρ).mp
    ((mutuallySingular_sub_swap (μ : Measure X) (ν : Measure X)).mono_ac hρμν hρνμ))

lemma measurableSet_strict (n : ℕ) : MeasurableSet {x : Chamber n | Strict x} := by
  change MeasurableSet {x : Chamber n | ∀ i j, i < j → x.val i < x.val j}
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_lt ((measurable_pi_apply i).comp (measurableEmbedding_chamber_val n).measurable)
    ((measurable_pi_apply j).comp (measurableEmbedding_chamber_val n).measurable)

lemma IsFiniteHPLaw.absolutelyContinuous {s : ℂ} {n : ℕ}
    {μ : ProbabilityMeasure (Chamber n)} (hμ : IsFiniteHPLaw s n μ) :
    (μ : Measure (Chamber n)) ≪ chamberVolume n := by
  rw [hμ.2.2]
  exact withDensity_absolutelyContinuous _ _

lemma IsFiniteHPLaw.strict_ae {s : ℂ} {n : ℕ}
    {μ : ProbabilityMeasure (Chamber n)} (hμ : IsFiniteHPLaw s n μ) :
    ∀ᵐ x ∂(μ : Measure (Chamber n)), Strict x := by
  rw [hμ.2.2]
  apply (ae_withDensity_iff (f := fun x : Chamber n =>
    (hpNormalizer s n)⁻¹ * ENNReal.ofReal (hpWeight s n x))
    (measurable_const.mul (continuous_hpWeight s n).measurable.ennreal_ofReal)).mpr
  filter_upwards [] with x hx
  by_contra hstrict
  apply hx
  simp [hpWeight_eq_zero_of_not_strict s x hstrict]

lemma withDensity_absolutelyContinuous_of_support {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (f g : X → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ᵐ x ∂ν, f x ≠ 0 → g x ≠ 0) :
    ν.withDensity f ≪ ν.withDensity g := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  rw [withDensity_apply _ hA, lintegral_eq_zero_iff hg] at hzero
  rw [withDensity_apply _ hA, lintegral_eq_zero_iff hf]
  filter_upwards [hzero, ae_restrict_of_ae hfg] with x hx hsupport
  by_contra hfx
  exact hsupport hfx hx

lemma hpDensity_pos_of_karlinMcGregor_pos {n : ℕ} (s : ℂ) (p : TransitionDensity)
    (t : Time) (x y : Chamber n) (hx : Strict x) (hy : Strict y)
    (hdet : 0 < karlinMcGregor p t x y) : 0 < hpDensity s p t x y := by
  exact mul_pos (mul_pos (Real.exp_pos _)
    (div_pos (vandermonde_pos_of_strict y hy) (vandermonde_pos_of_strict x hx))) hdet

/-- The finite invariant law is unique, conditional on scalar reversibility and
joint measurability, all-start entry at one positive time, and almost-everywhere
strict positivity of its killed determinant at that time. These are the analytic
inputs in the proof of Proposition 4.4, kept separate from its measure argument. -/
theorem isUniqueInvariant_finiteHPLaw_of_scalar_balance_and_positivity
    {n : ℕ} (s : ℂ) (hn : 0 < n) (hs : -(1 / 2 : ℝ) < s.re)
    (p : TransitionDensity) (P : MarkovSemigroup (Chamber n))
    (hP : HasHPInteriorDensity s p P)
    (hp : ∀ t : Time, 0 < t → Measurable (fun z : ℝ × ℝ => p t z.1 z.2))
    (hscalar : ∀ t : Time, 0 < t → ∀ u v : ℝ,
      speed s n u * p t u v = speed s n v * p t v u)
    (t₀ : Time) (ht₀ : 0 < t₀)
    (hentry : ∀ x, ∀ᵐ y ∂P.kernel t₀ x, Strict y)
    (hpositive : ∀ x : Chamber n, Strict x →
      ∀ᵐ y ∂chamberVolume n, Strict y → 0 < karlinMcGregor p t₀ x y) :
    IsUniqueInvariant P (finiteHPLaw s n hn hs) := by
  have hμ := isInvariant_finiteHPLaw_of_scalar_balance s hn hs p P hP hp hscalar
  refine ⟨hμ, ?_⟩
  intro ν hν
  let : IsMarkovKernel (P.kernel t₀) := P.isMarkov t₀
  apply invariant_probability_unique_of_reachability (P.kernel t₀)
    (finiteHPLaw s n hn hs : Measure (Chamber n)) (by exact NeZero.ne _)
    {x | Strict x} (measurableSet_strict n) hentry _ ν (finiteHPLaw s n hn hs) (hν t₀) (hμ t₀)
  intro x hx A hA hρA
  have hac : (finiteHPLaw s n hn hs : Measure (Chamber n)) ≪ P.kernel t₀ x := by
    rw [(hP t₀ ht₀ x hx).2]
    apply withDensity_absolutelyContinuous_of_support _ _ _
      (measurable_const.mul (continuous_hpWeight s n).measurable.ennreal_ofReal)
      ((measurable_hpDensity_of_scalar s p t₀ (hp t₀ ht₀)).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal
    filter_upwards [hpositive x hx] with y hy hwy
    have hys : Strict y := by
      by_contra hnot
      apply hwy
      simp [hpWeight_eq_zero_of_not_strict s y hnot]
    exact (ENNReal.ofReal_pos.mpr
      (hpDensity_pos_of_karlinMcGregor_pos s p t₀ x y hx hys (hy hys))).ne'
  exact fun hzero => hρA (hac hzero)

/-- The conclusion of Proposition 4.4 from its explicit scalar, entrance and
strict-positivity inputs. The finite normalization itself is unconditional. -/
theorem exists_finiteHPLaw_uniqueInvariant_of_scalar_balance_and_positivity
    {n : ℕ} (s : ℂ) (hn : 0 < n) (hs : -(1 / 2 : ℝ) < s.re)
    (p : TransitionDensity) (P : MarkovSemigroup (Chamber n))
    (hP : HasHPInteriorDensity s p P)
    (hp : ∀ t : Time, 0 < t → Measurable (fun z : ℝ × ℝ => p t z.1 z.2))
    (hscalar : ∀ t : Time, 0 < t → ∀ u v : ℝ,
      speed s n u * p t u v = speed s n v * p t v u)
    (t₀ : Time) (ht₀ : 0 < t₀)
    (hentry : ∀ x, ∀ᵐ y ∂P.kernel t₀ x, Strict y)
    (hpositive : ∀ x : Chamber n, Strict x →
      ∀ᵐ y ∂chamberVolume n, Strict y → 0 < karlinMcGregor p t₀ x y) :
    ∃ μ : ProbabilityMeasure (Chamber n), IsFiniteHPLaw s n μ ∧ IsUniqueInvariant P μ :=
  ⟨finiteHPLaw s n hn hs, isFiniteHPLaw_finiteHPLaw s n hn hs,
    isUniqueInvariant_finiteHPLaw_of_scalar_balance_and_positivity
      s hn hs p P hP hp hscalar t₀ ht₀ hentry hpositive⟩

universe u

/-- The remaining scalar facts needed to apply the checked finite invariant argument. -/
def ScalarInvariantInput : Prop :=
  ∀ (s : ℂ) (n : ℕ), 0 < n → -(1 / 2 : ℝ) < s.re →
    ∀ (T : MarkovSemigroup ℝ) (p : TransitionDensity),
      IsScalarDiffusion.{u} (drift s n) T p →
      (∀ t : Time, 0 < t → ∀ u v : ℝ, speed s n u * p t u v = speed s n v * p t v u) ∧
      ∃ t : Time, 0 < t ∧ ∀ x : Chamber n, Strict x →
        ∀ᵐ y ∂chamberVolume n, Strict y → 0 < karlinMcGregor p t x y

theorem proposition44_of_scalarInvariantInput (hScalar : ScalarInvariantInput.{u}) : Proposition44.{u} := by
  intro s n hn hs P hP
  obtain ⟨p, T, hT, hD, hR⟩ := hP
  obtain ⟨hB, t, ht, hPos⟩ := hScalar s n hn hs T p hT
  apply exists_finiteHPLaw_uniqueInvariant_of_scalar_balance_and_positivity
    s hn hs p P hD (fun u hu => (hT.2.1 u hu).measurable) hB t ht _ hPos
  intro x
  let _ := P.isMarkov t
  exact (mem_ae_iff_prob_eq_one (measurableSet_strict n)).mpr
    (strict_entry_of_realizesHPSDE hR ht x)

end HuaPickrell
