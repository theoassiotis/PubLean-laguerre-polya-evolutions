import ISDE.Intertwiners.HuaPickrellFiniteCorrelations
import ISDE.Intertwiners.HuaPickrellGaussianRemainder
import ISDE.Intertwiners.HuaPickrellPrincipalValue
import Mathlib.MeasureTheory.Integral.Prod

/-! The projection-kernel bound for the real Hua–Pickrell small-window
second moment in Qiu, arXiv:1410.1167v1, Lemma 2.7 and equation (39). -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace ISDE

open OrbitalBeta.Draft

private theorem sq_sum_eq_sum_sq_add_pairs {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 =
      (∑ i ∈ s, f i ^ 2) + 2 * ∑ t ∈ s.powersetCard 2, ∏ i ∈ t, f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show (∅ : Finset ι).powersetCard 2 = ∅ from Finset.powersetCard_eq_empty.mpr (by simp)]
    simp
  | @insert a s ha ih =>
    have hnot {t : Finset ι} (ht : t ∈ s.powersetCard 1) : a ∉ t :=
      fun hm => ha ((Finset.mem_powersetCard.mp ht).1 hm)
    have hinj : Set.InjOn (fun t : Finset ι => insert a t) (↑(s.powersetCard 1) : Set (Finset ι)) := by
      intro u hu v hv he
      have hp := congrArg (fun t : Finset ι => t.erase a) he
      simpa only [Finset.erase_insert (hnot hu), Finset.erase_insert (hnot hv)] using hp
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      apply Finset.disjoint_left.mpr
      intro t ht hu
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
      exact ha ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.powersetCard_succ_insert ha 1,
      Finset.sum_union hdisj, Finset.sum_image hinj, Finset.powersetCard_one, Finset.sum_map]
    have hcross : (∑ i ∈ s, ∏ j ∈ insert a ({i} : Finset ι), f j) =
        f a * ∑ i ∈ s, f i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hai : a ≠ i := fun h => ha (h.symm ▸ hi)
      rw [Finset.prod_insert (by simpa using hai), Finset.prod_singleton]
    change _ = _ + 2 * (_ + ∑ i ∈ s, ∏ j ∈ insert a ({i} : Finset ι), f j)
    rw [hcross]
    nlinarith only [ih]

private theorem integrable_sq_kernel_prod (K : ℝ → ℝ → ℝ)
    (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hDiag : Integrable (fun x => K x x))
    (hI : ∀ x, Integrable (fun y => (K x y) ^ 2))
    (hProj : ∀ x, (∫ y, (K x y) ^ 2) = K x x) :
    Integrable (fun p : ℝ × ℝ => (K p.1 p.2) ^ 2)
      ((volume : Measure ℝ).prod volume) := by
  apply (integrable_prod_iff (hK.pow_const 2).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall hI, ?_⟩
  have hnorm (x : ℝ) : (∫ y, ‖(K x y) ^ 2‖) = K x x := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (K x _))]
    exact hProj x
  simpa only [hnorm] using hDiag

private theorem norm_mul_bound {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hG : ∀ x, ‖g x‖ ≤ B) (x y : ℝ) : ‖g x * g y‖ ≤ B ^ 2 := by
  rw [norm_mul, pow_two]
  exact mul_le_mul (hG x) (hG y) (norm_nonneg _) hB

private theorem norm_sq_bound {g : ℝ → ℝ} {B : ℝ}
    (hG : ∀ x, ‖g x‖ ≤ B) (x : ℝ) : ‖g x ^ 2‖ ≤ B ^ 2 := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hG x) 2

private theorem integrable_weighted_kernel_sq (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (B : ℝ)
    (hg : Measurable g) (hB : 0 ≤ B) (hG : ∀ x, ‖g x‖ ≤ B)
    (hK : Integrable (fun p : ℝ × ℝ => (K p.1 p.2) ^ 2)
      ((volume : Measure ℝ).prod volume)) :
    Integrable (fun p : ℝ × ℝ => g p.1 * g p.2 * (K p.1 p.2) ^ 2)
      ((volume : Measure ℝ).prod volume) := by
  exact hK.bdd_mul ((hg.comp measurable_fst).mul (hg.comp measurable_snd)).aestronglyMeasurable
    (Eventually.of_forall fun p => norm_mul_bound hB hG p.1 p.2)

/-- Qiu's off-diagonal inequality. The projection and symmetry express the
two coordinate integrals of the square kernel as the same diagonal integral. -/
private theorem integral_neg_weighted_kernel_sq_le (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (B : ℝ)
    (hg : Measurable g) (hB : 0 ≤ B) (hG : ∀ x, ‖g x‖ ≤ B)
    (hK : Integrable (fun p : ℝ × ℝ => (K p.1 p.2) ^ 2)
      ((volume : Measure ℝ).prod volume))
    (hSymm : ∀ x y, K x y = K y x)
    (hProj : ∀ x, (∫ y, (K x y) ^ 2) = K x x) :
    -(∫ p : ℝ × ℝ, g p.1 * g p.2 * (K p.1 p.2) ^ 2 ∂(volume : Measure ℝ).prod volume) ≤
      ∫ x : ℝ, g x ^ 2 * K x x := by
  let μ₂ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let A : ℝ × ℝ → ℝ := fun p => g p.1 ^ 2 * (K p.1 p.2) ^ 2
  let D : ℝ × ℝ → ℝ := fun p => g p.2 ^ 2 * (K p.1 p.2) ^ 2
  let W : ℝ × ℝ → ℝ := fun p => g p.1 * g p.2 * (K p.1 p.2) ^ 2
  have hA : Integrable A μ₂ :=
    hK.bdd_mul ((hg.comp measurable_fst).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p => norm_sq_bound hG p.1)
  have hD : Integrable D μ₂ :=
    hK.bdd_mul ((hg.comp measurable_snd).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p => norm_sq_bound hG p.2)
  have hW : Integrable W μ₂ := integrable_weighted_kernel_sq K g B hg hB hG hK
  have hAI : (∫ p, A p ∂μ₂) = ∫ x : ℝ, g x ^ 2 * K x x := by
    rw [integral_prod A hA]
    apply integral_congr_ae
    filter_upwards with x
    change (∫ y, g x ^ 2 * (K x y) ^ 2) = _
    rw [integral_const_mul, hProj x]
  have hDA : (∫ p, D p ∂μ₂) = ∫ p, A p ∂μ₂ := by
    rw [← integral_prod_swap A]
    apply integral_congr_ae
    filter_upwards with p
    change g p.2 ^ 2 * (K p.1 p.2) ^ 2 = g p.2 ^ 2 * (K p.2 p.1) ^ 2
    rw [hSymm p.1 p.2]
  have hLe : ∀ p, -W p ≤ (A p + D p) / 2 := by
    intro p
    have hsum : -(g p.1 * g p.2) ≤ (g p.1 ^ 2 + g p.2 ^ 2) / 2 := by
      nlinarith [sq_nonneg (g p.1 + g p.2)]
    have hprod := mul_le_mul_of_nonneg_right hsum (sq_nonneg (K p.1 p.2))
    convert hprod using 1 <;> dsimp [W, A, D] <;> ring
  have h := integral_mono hW.neg ((hA.add hD).div_const 2) hLe
  change (∫ p, -W p ∂μ₂) ≤ ∫ p, (A p + D p) / 2 ∂μ₂ at h
  rw [integral_neg, integral_div, integral_add hA hD, hDA, hAI] at h
  linarith

/-- The scalar cutoff test in the raw finite eigenvalue coordinates. -/
private noncomputable def smallWindowTest (n : ℕ) (r x : ℝ) : ℝ :=
  if |x / (n + 1 : ℕ)| ≤ r then x / (n + 1 : ℕ) else 0

private theorem measurable_smallWindowTest (n : ℕ) (r : ℝ) :
    Measurable (smallWindowTest n r) := by
  unfold smallWindowTest
  have hg : Measurable (fun x : ℝ => x / (n + 1 : ℕ)) := measurable_id.div_const _
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hg) measurable_const)
    hg measurable_const

private theorem norm_smallWindowTest_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    ‖smallWindowTest n r x‖ ≤ r := by
  unfold smallWindowTest
  split
  · rename_i h
    simpa only [Real.norm_eq_abs] using h
  · simpa only [norm_zero] using hr

private theorem smallWindowTest_neg (n : ℕ) (r x : ℝ) :
    smallWindowTest n r (-x) = -smallWindowTest n r x := by
  simp only [smallWindowTest, neg_div, abs_neg]
  split <;> simp

private theorem smallSquare_eq_sum_sq_test (n : ℕ) (r : ℝ) (b : Row (n + 1)) :
    huaPickrellFiniteSmallSquare n r b = ∑ i : Fin (n + 1), (smallWindowTest n r (b.val i)) ^ 2 := by
  unfold huaPickrellFiniteSmallSquare
  apply Finset.sum_congr rfl
  intro i _
  unfold smallWindowTest
  split <;> simp

open CauchyMoments Polynomial

private theorem generalizedCauchyOnePointDensity_even (s : ℝ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s) (x : ℝ) :
    generalizedCauchyOnePointDensity s N hs (-x) = generalizedCauchyOnePointDensity s N hs x := by
  unfold generalizedCauchyOnePointDensity generalizedCauchyKernelPolynomial
  rw [cauchyWeight_neg, eval_finsetSum, eval_finsetSum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [eval_mul, eval_C, eval_pow]
  have hp : (generalizedCauchyFinitePolynomial s N hs j).eval (-x) =
      (-1 : ℝ) ^ j.val * (generalizedCauchyFinitePolynomial s N hs j).eval x := by
    have h := congrArg (fun p : ℝ[X] => p.eval x)
      (pseudoJacobiPolynomial_parity (s + (N : ℝ)) j.val (generalizedCauchyFinite_admissible s N hs j))
    simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_C, generalizedCauchyFinitePolynomial] using h
  rw [hp, mul_pow, ← pow_mul, Nat.mul_comm j.val 2, pow_mul]
  norm_num

private theorem integral_zero_of_odd {g : ℝ → ℝ} (hg : Function.Odd g) :
    (∫ x, g x) = 0 := by
  have hi := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding g
  have hneg : (fun x => g (-x)) = fun x => -(g x) := funext hg
  change (∫ x, g (-x)) = ∫ x, g x at hi
  rw [hneg, integral_neg] at hi
  linarith

/-- The two-point specialization of the finite correlation theorem in
ordinary product coordinates. The factorial factor restores ordered pairs. -/
private theorem integral_huaPickrellSignedRow_twoPoint (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    (g : ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B) :
    2 * (∫ b : Row N, (∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
      ∏ i ∈ t, g (b.val i)) ∂huaPickrellSignedRowMeasure (s : ℂ) N hs) =
      ∫ p : ℝ × ℝ, g p.1 * g p.2 *
        (huaPickrellFiniteKernel s N hs p.1 p.1 * huaPickrellFiniteKernel s N hs p.2 p.2 -
          (huaPickrellFiniteKernel s N hs p.1 p.2) ^ 2) ∂(volume : Measure ℝ).prod volume := by
  let K := huaPickrellFiniteKernel s N hs
  let F : ℝ × ℝ → ℝ := fun p =>
    g p.1 * g p.2 * (K p.1 p.1 * K p.2 p.2 - (K p.1 p.2) ^ 2)
  calc
    _ = ∫ y : Fin 2 → ℝ, (∏ i, g (y i)) * huaPickrellFiniteCorrelationDensity s N hs y := by
      have h := integral_huaPickrellSignedRow_factorial s N hs g hg B hB 2
      norm_num at h ⊢
      exact h
    _ = ∫ y : Fin 2 → ℝ, F (MeasurableEquiv.finTwoArrow y) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [Fin.prod_univ_two, huaPickrellFiniteCorrelationDensity, Matrix.det_fin_two]
      change _ = F (y 0, y 1)
      dsimp [F, K]
      rw [huaPickrellFiniteKernel_comm s N hs (y 1) (y 0), pow_two]
    _ = _ := (measurePreserving_finTwoArrow (volume : Measure ℝ)).integral_comp' F

private noncomputable def smallWindowPair (n : ℕ) (r : ℝ) (b : Row (n + 1)) : ℝ :=
  ∑ t ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard 2,
    ∏ i ∈ t, smallWindowTest n r (b.val i)

private theorem smallWindow_sq_eq_sum_sq_add_pairs (n : ℕ) (r : ℝ) (b : Row (n + 1)) :
    (huaPickrellFiniteSmallWindow r b) ^ 2 =
      huaPickrellFiniteSmallSquare n r b + 2 * smallWindowPair n r b := by
  rw [smallSquare_eq_sum_sq_test]
  exact sq_sum_eq_sum_sq_add_pairs Finset.univ (fun i => smallWindowTest n r (b.val i))

private theorem integrable_smallWindow_sq (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (μ : Measure (Row (n + 1))) [IsFiniteMeasure μ] :
    Integrable (fun b => (huaPickrellFiniteSmallWindow r b) ^ 2) μ := by
  apply Integrable.of_bound
    ((measurable_huaPickrellFiniteSmallWindow r n).pow_const 2).aestronglyMeasurable
    ((((n + 1 : ℕ) : ℝ) * r) ^ 2)
  filter_upwards with b
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  change ‖∑ i : Fin (n + 1), smallWindowTest n r (b.val i)‖ ≤ _
  calc
    _ ≤ ∑ i : Fin (n + 1), ‖smallWindowTest n r (b.val i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (n + 1), r := Finset.sum_le_sum fun i _ => norm_smallWindowTest_le n hr _
    _ = _ := by simp

private theorem integrable_smallSquare (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (μ : Measure (Row (n + 1))) [IsFiniteMeasure μ] :
    Integrable (huaPickrellFiniteSmallSquare n r) μ := by
  change Integrable (fun b => huaPickrellFiniteSmallSquare n r b) μ
  simp_rw [smallSquare_eq_sum_sq_test]
  apply integrable_finsetSum
  intro i _
  have hm : Measurable (fun b : Row (n + 1) => smallWindowTest n r (b.val i)) :=
    (measurable_smallWindowTest n r).comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  exact Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (r ^ 2)
    (Eventually.of_forall fun b => norm_sq_bound (norm_smallWindowTest_le n hr) (b.val i))

private theorem integrable_smallWindowPair (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (μ : Measure (Row (n + 1))) [IsFiniteMeasure μ] :
    Integrable (smallWindowPair n r) μ := by
  have hEQ (b : Row (n + 1)) : ((huaPickrellFiniteSmallWindow r b) ^ 2 -
      huaPickrellFiniteSmallSquare n r b) / 2 = smallWindowPair n r b := by
    rw [smallWindow_sq_eq_sum_sq_add_pairs]
    ring
  exact (((integrable_smallWindow_sq n hr μ).sub (integrable_smallSquare n hr μ)).div_const 2).congr
    (Eventually.of_forall hEQ)

/-- The exact finite bound in Qiu's Lemma 2.7. Real-parameter reflection
centers the clipped signed trace, and the projection bounds the pair term. -/
theorem lintegral_huaPickrellFiniteSmallWindow_sq_le
    (s : ℝ) (hs : (-1 / 2 : ℝ) < s) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ b, ENNReal.ofReal ((huaPickrellFiniteSmallWindow r b) ^ 2)
      ∂(huaPickrellSignedRow s hs n : Measure (Row (n + 1)))) ≤
      2 * ∫⁻ b, ENNReal.ofReal (huaPickrellFiniteSmallSquare n r b)
        ∂(huaPickrellSignedRow s hs n : Measure (Row (n + 1))) := by
  let N := n + 1
  let μ : Measure (Row N) := huaPickrellSignedRow s hs n
  let K := huaPickrellFiniteKernel s N hs
  let g := smallWindowTest n r
  have hg : Measurable g := measurable_smallWindowTest n r
  have hG : ∀ x, ‖g x‖ ≤ r := norm_smallWindowTest_le n hr
  have hDiag (x : ℝ) : K x x = generalizedCauchyOnePointDensity s N hs x :=
    huaPickrellFiniteKernel_diagonal s N hs x
  have hDInt : Integrable (fun x => K x x) := by
    simpa only [hDiag] using integrable_generalizedCauchyOnePointDensity s N hs
  have hDiagWeight : Integrable (fun x => g x * K x x) :=
    hDInt.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hG)
  have hMean : (∫ x, g x * K x x) = 0 := by
    apply integral_zero_of_odd
    intro x
    change g (-x) * K (-x) (-x) = -(g x * K x x)
    rw [show g (-x) = -g x from smallWindowTest_neg n r x, hDiag, hDiag,
      generalizedCauchyOnePointDensity_even, neg_mul]
  have hKInt := integrable_sq_kernel_prod K (continuous_huaPickrellFiniteKernel s N hs).measurable
    hDInt (integrable_huaPickrellFiniteKernel_sq s N hs) (integral_huaPickrellFiniteKernel_sq s N hs)
  have hOne : (∫ b, huaPickrellFiniteSmallSquare n r b ∂μ) = ∫ x : ℝ, g x ^ 2 * K x x := by
    simp_rw [smallSquare_eq_sum_sq_test, hDiag]
    exact integral_huaPickrellSignedRow_onePoint s N hs (fun x => g x ^ 2)
      (hg.pow_const 2) (r ^ 2) (norm_sq_bound hG)
  have hPair : 2 * (∫ b, smallWindowPair n r b ∂μ) =
      -(∫ p : ℝ × ℝ, g p.1 * g p.2 * (K p.1 p.2) ^ 2 ∂(volume : Measure ℝ).prod volume) := by
    rw [show 2 * (∫ b, smallWindowPair n r b ∂μ) =
      ∫ p : ℝ × ℝ, g p.1 * g p.2 * (K p.1 p.1 * K p.2 p.2 - (K p.1 p.2) ^ 2)
        ∂(volume : Measure ℝ).prod volume from
          integral_huaPickrellSignedRow_twoPoint s N hs g hg r hG]
    have hSplit (p : ℝ × ℝ) : g p.1 * g p.2 * (K p.1 p.1 * K p.2 p.2 - (K p.1 p.2) ^ 2) =
        (g p.1 * K p.1 p.1) * (g p.2 * K p.2 p.2) -
          g p.1 * g p.2 * (K p.1 p.2) ^ 2 := by ring
    simp_rw [hSplit]
    rw [integral_sub (hDiagWeight.mul_prod hDiagWeight)
      (integrable_weighted_kernel_sq K g r hg hr hG hKInt),
      integral_prod_mul (fun x : ℝ => g x * K x x) (fun x : ℝ => g x * K x x),
      hMean, zero_mul, zero_sub]
  have hPairLe := integral_neg_weighted_kernel_sq_le K g r hg hr hG hKInt
    (huaPickrellFiniteKernel_comm s N hs) (integral_huaPickrellFiniteKernel_sq s N hs)
  have hIntSmall := integrable_smallWindow_sq n hr μ
  have hIntSq := integrable_smallSquare n hr μ
  have hIntPair := integrable_smallWindowPair n hr μ
  have hsecond : (∫ b, (huaPickrellFiniteSmallWindow r b) ^ 2 ∂μ) ≤
      2 * ∫ b, huaPickrellFiniteSmallSquare n r b ∂μ := by
    simp_rw [smallWindow_sq_eq_sum_sq_add_pairs]
    rw [integral_add hIntSq (hIntPair.const_mul 2), integral_const_mul, hPair]
    linarith [hPairLe, hOne]
  have hSqNonneg (b : Row N) : 0 ≤ huaPickrellFiniteSmallSquare n r b := by
    rw [smallSquare_eq_sum_sq_test]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := ENNReal.ofReal_le_ofReal hsecond
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ofReal_integral_eq_lintegral_ofReal hIntSmall (Eventually.of_forall fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hIntSq (Eventually.of_forall hSqNonneg)] at h
  simpa only [ENNReal.ofReal_ofNat] using h

/-- For a real parameter, the uniform finite small-square estimate from Qiu's
Proposition 2.2 implies the principal-value identity by the exact projection
and factorial correlations of the finite signed rows. -/
theorem ae_huaPickrellBoundaryPrincipalValueExact_of_smallSquareBound
    (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (hSquare : HuaPickrellFiniteSmallSquareBound (s : ℂ) hs) :
    ∀ᵐ w ∂(huaPickrellBoundaryEquilibrium s hs : Measure Omega), HuaPickrellPrincipalValueExact w := by
  obtain ⟨C, _, hC⟩ := hSquare
  apply ae_huaPickrellBoundaryPrincipalValueExact_of_smallWindowL2 s hs (2 * C)
  intro r hr hr₁ n
  calc
    _ ≤ 2 * ∫⁻ b, ENNReal.ofReal (huaPickrellFiniteSmallSquare n r b)
        ∂(huaPickrellSignedRow s hs n : Measure (Row (n + 1))) :=
      lintegral_huaPickrellFiniteSmallWindow_sq_le s hs n hr.le
    _ ≤ 2 * ENNReal.ofReal (C * r) := by gcongr; exact hC n r hr hr₁.le
    _ = _ := by
      rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

end ISDE
