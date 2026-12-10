import ISDE.HuaPickrellEquilibriumLift
import ISDE.HuaPickrellBesselAnalysis
import OrbitalBeta.Foundations.OVPointConfiguration
import ISDE.Probability.DeterminantalMarked

/-! The local generating functional of a signed Hua–Pickrell determinantal law.
Each compact window away from zero has finitely many labels, counted with
multiplicity. Expanding the marked product gives the factorial series. -/

open Filter Function Finset MeasureTheory Set
open scoped ENNReal Topology

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations

noncomputable section

private theorem compact_window_away_zero {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) : ∃ ε > 0, ∀ x, |x| < ε → x ∉ K := by
  have hzero : (0 : ℝ) ∉ K := fun h => (hpunct h) rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hzero)
  exact ⟨ε, hε, fun x hx => hball (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx)⟩

theorem finite_huaPickrellActiveLabels {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) (ω : Omega) :
    {i : ℕ ⊕ ℕ | huaPickrellSignedPoint ω i ∈ K}.Finite := by
  obtain ⟨ε, hε, hnear⟩ := compact_window_away_zero hK hpunct
  let f := K.indicator (fun _ => (1 : ℕ))
  obtain ⟨m, hm⟩ := boundary_point_test_tail_zero ω f
    ⟨ε, hε, fun x hx => indicator_of_notMem (hnear x hx) _⟩
  apply ((Finset.range m).disjSum (Finset.range m)).finite_toSet.subset
  intro i hi
  cases i with
  | inl j =>
    have hj : ω.alphaPlus j ∈ K := hi
    have hlt : j < m := by
      by_contra! hge
      have h := (hm j hge).1
      simp [f, hj] at h
    simpa using hlt
  | inr j =>
    have hj : -ω.alphaMinus j ∈ K := hi
    have hlt : j < m := by
      by_contra! hge
      have h := (hm j hge).2
      simp [f, hj] at h
    simpa using hlt

/-- The labels lying in a compact window of the punctured line. -/
def huaPickrellActiveLabels {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) (ω : Omega) : Finset (ℕ ⊕ ℕ) :=
  (finite_huaPickrellActiveLabels hK hpunct ω).toFinset

@[simp] theorem mem_huaPickrellActiveLabels {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) (ω : Omega) (i : ℕ ⊕ ℕ) :
    i ∈ huaPickrellActiveLabels hK hpunct ω ↔ huaPickrellSignedPoint ω i ∈ K :=
  Set.Finite.mem_toFinset _

/-- The local product of the marked factors, counting labels separately. -/
def huaPickrellMarkedProduct {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) (q : ℝ → ℝ≥0∞) (ω : Omega) : ℝ≥0∞ :=
  ∏ i ∈ huaPickrellActiveLabels hK hpunct ω, (1 + q (huaPickrellSignedPoint ω i))

/-- The sum of a real test over a compact signed point window. -/
def huaPickrellPointTestSum {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) (f : ℝ → ℝ) (ω : Omega) : ℝ :=
  ∑ i ∈ huaPickrellActiveLabels hK hpunct ω, f (huaPickrellSignedPoint ω i)

def huaPickrellProductTest (q : ℝ → ℝ≥0∞) (k : ℕ) (y : Fin k → ℝ) : ℝ≥0∞ :=
  ∏ i, q (y i)

private theorem measurable_huaPickrellProductTest {q : ℝ → ℝ≥0∞} (hq : Measurable q) (k : ℕ) :
    Measurable (huaPickrellProductTest q k) :=
  Finset.measurable_fun_prod _ (fun i _ => hq.comp (measurable_pi_apply i))

private theorem huaPickrellFactorialStatistic_product_eq_tsum (q : ℝ → ℝ≥0∞)
    (hq0 : q 0 = 0) (ω : Omega) (k : ℕ) :
    huaPickrellFactorialStatistic (huaPickrellProductTest q k) ω =
      ∑' e : Fin k ↪ (ℕ ⊕ ℕ), ∏ i, q (huaPickrellSignedPoint ω (e i)) := by
  have hpun (y : Fin k → ℝ) :
      {z : Fin k → ℝ | ∀ i, z i ∈ huaPickrellPointSpace}.indicator
        (huaPickrellProductTest q k) y = huaPickrellProductTest q k y := by
    by_cases hy : y ∈ {z : Fin k → ℝ | ∀ i, z i ∈ huaPickrellPointSpace}
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      obtain ⟨i, hi⟩ := not_forall.mp hy
      have hzero : y i = 0 := not_ne_iff.mp hi
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (hzero ▸ hq0)).symm
  unfold huaPickrellFactorialStatistic
  simp_rw [hpun, huaPickrellProductTest]

private theorem huaPickrellFactorialStatistic_product_zero (q : ℝ → ℝ≥0∞) (ω : Omega) :
    huaPickrellFactorialStatistic (huaPickrellProductTest q 0) ω = 1 := by
  let : Unique (Fin 0 ↪ (ℕ ⊕ ℕ)) :=
    ⟨⟨Embedding.ofIsEmpty⟩, fun e => Embedding.ext fun i => Fin.elim0 i⟩
  simp [huaPickrellFactorialStatistic, huaPickrellProductTest]

/-- The pointwise product expansion counts each unordered marked subset
once, by dividing the ordered factorial sum by its number of orders. -/
theorem huaPickrellMarkedProduct_eq_tsum_factorial {K : Set ℝ}
    (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace) (q : ℝ → ℝ≥0∞)
    (hqSupport : ∀ x ∉ K, q x = 0) (ω : Omega) :
    huaPickrellMarkedProduct hK hpunct q ω =
      ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
        huaPickrellFactorialStatistic (huaPickrellProductTest q k) ω := by
  have hq0 : q 0 = 0 := hqSupport 0 (fun h => (hpunct h) rfl)
  simp_rw [huaPickrellFactorialStatistic_product_eq_tsum q hq0 ω]
  exact prod_one_add_eq_tsum_factorial (huaPickrellActiveLabels hK hpunct ω) _
    (fun i hi => hqSupport _ (mt (mem_huaPickrellActiveLabels hK hpunct ω i).mpr hi))

theorem measurable_huaPickrellMarkedProduct {K : Set ℝ}
    (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace) {q : ℝ → ℝ≥0∞}
    (hq : Measurable q) (hqSupport : ∀ x ∉ K, q x = 0) :
    Measurable (huaPickrellMarkedProduct hK hpunct q) := by
  simp_rw [funext (huaPickrellMarkedProduct_eq_tsum_factorial hK hpunct q hqSupport)]
  exact Measurable.tsum fun k => measurable_const.mul
    (measurable_huaPickrellFactorialStatistic (measurable_huaPickrellProductTest hq k))

theorem measurable_huaPickrellPointTestSum {K : Set ℝ}
    (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace) {f : ℝ → ℝ}
    (hf : Measurable f) (hfSupport : ∀ x ∉ K, f x = 0) :
    Measurable (huaPickrellPointTestSum hK hpunct f) := by
  have heq (ω : Omega) :
      huaPickrellPointTestSum hK hpunct f ω = ∑' i : ℕ ⊕ ℕ, f (huaPickrellSignedPoint ω i) :=
    (tsum_eq_sum fun i hi =>
      hfSupport _ (mt (mem_huaPickrellActiveLabels hK hpunct ω i).mpr hi)).symm
  rw [funext heq]
  exact Measurable.tsum fun i => hf.comp (measurable_huaPickrellSignedPoint i)

/-- The rank-zero term of the generating series is one for a probability
law. The term at positive rank is the determinant integral divided by
the number of orders of a tuple. -/
def huaPickrellDeterminantalMarkedTerm (s : ℝ) (q : ℝ → ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => 1
  | k + 1 =>
    ((k + 1).factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ y : Fin (k + 1) → ℝ,
        (∏ i, q (y i)) * ENNReal.ofReal (huaPickrellCorrelation s y)
        ∂volume.restrict {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ huaPickrellPointSpace}

private theorem huaPickrellDeterminantalMarkedTerm_eq (s : ℝ) (q : ℝ → ℝ≥0∞) (k : ℕ) :
    huaPickrellDeterminantalMarkedTerm s q k =
      determinantalMarkedTerm (huaPickrellBesselKernel s) huaPickrellPointSpace q k := by
  cases k <;> rfl

/-- The exact factorial series for the marked product. Locality leaves
finitely many factors in each configuration. -/
theorem IsHuaPickrellDeterminantal.lintegral_markedProduct {s : ℝ} {μ : Measure Omega}
    [IsProbabilityMeasure μ] (h : IsHuaPickrellDeterminantal s μ) {K : Set ℝ}
    (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace) {q : ℝ → ℝ≥0∞}
    (hq : Measurable q) (hqSupport : ∀ x ∉ K, q x = 0) :
    (∫⁻ ω, huaPickrellMarkedProduct hK hpunct q ω ∂μ) =
      ∑' k, huaPickrellDeterminantalMarkedTerm s q k := by
  have hm (k : ℕ) : Measurable
      (huaPickrellFactorialStatistic (huaPickrellProductTest q k)) :=
    measurable_huaPickrellFactorialStatistic (measurable_huaPickrellProductTest hq k)
  have hm' (k : ℕ) : Measurable (fun ω =>
      (k.factorial : ℝ≥0∞)⁻¹ * huaPickrellFactorialStatistic (huaPickrellProductTest q k) ω) :=
    measurable_const.mul (hm k)
  simp_rw [huaPickrellMarkedProduct_eq_tsum_factorial hK hpunct q hqSupport]
  rw [lintegral_tsum (fun k => (hm' k).aemeasurable)]
  apply tsum_congr
  intro k
  cases k with
  | zero =>
    simp [huaPickrellFactorialStatistic_product_zero, huaPickrellDeterminantalMarkedTerm]
  | succ k =>
    rw [lintegral_const_mul _ (hm (k + 1))]
    exact congrArg (((k + 1).factorial : ℝ≥0∞)⁻¹ * ·)
      ((h k).2 _ (measurable_huaPickrellProductTest hq (k + 1)))

private def huaPickrellExponentialMark (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (t * f x) - 1)

private theorem measurable_huaPickrellExponentialMark (t : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (huaPickrellExponentialMark t f) :=
  ((Real.continuous_exp.measurable.comp (hf.const_mul t)).sub measurable_const).ennreal_ofReal

private theorem huaPickrellMarkedProduct_exp {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) {f : ℝ → ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 ≤ t) (ω : Omega) :
    huaPickrellMarkedProduct hK hpunct (huaPickrellExponentialMark t f) ω =
      ENNReal.ofReal (Real.exp (t * huaPickrellPointTestSum hK hpunct f ω)) := by
  have hpoint (x : ℝ) : (1 : ℝ≥0∞) + huaPickrellExponentialMark t f x =
      ENNReal.ofReal (Real.exp (t * f x)) := by
    have hx : 0 ≤ Real.exp (t * f x) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht (hf₀ x)))
    rw [huaPickrellExponentialMark, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hx,
      add_sub_cancel]
  simp_rw [huaPickrellMarkedProduct, hpoint, huaPickrellPointTestSum, Finset.mul_sum, Real.exp_sum]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

/-- Equal determinantal correlation laws have the same positive
exponential moments for compactly supported nonnegative tests. This
identity initially takes values in the extended nonnegative reals. -/
theorem lintegral_huaPickrellPointTestSum_exp_eq {s : ℝ} {μ ν : Measure Omega}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsHuaPickrellDeterminantal s μ) (hν : IsHuaPickrellDeterminantal s ν)
    {K : Set ℝ} (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace)
    {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hfSupport : ∀ x ∉ K, f x = 0) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (t * huaPickrellPointTestSum hK hpunct f ω)) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * huaPickrellPointTestSum hK hpunct f ω)) ∂ν := by
  have hq := measurable_huaPickrellExponentialMark t hf
  have hqSupport (x : ℝ) (hx : x ∉ K) : huaPickrellExponentialMark t f x = 0 := by
    simp [huaPickrellExponentialMark, hfSupport x hx]
  simp_rw [← huaPickrellMarkedProduct_exp hK hpunct hf₀ ht]
  rw [hμ.lintegral_markedProduct hK hpunct hq hqSupport,
    hν.lintegral_markedProduct hK hpunct hq hqSupport]

private theorem exists_compact_huaPickrellBesselKernel_bound (s : ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, |huaPickrellBesselKernel s x y| ≤ C := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ => |huaPickrellBesselKernel s p.1 p.2|) (K ×ˢ K) :=
    ((continuousOn_huaPickrellBesselKernel s).mono (fun _ hp => ⟨hpunct hp.1, hpunct hp.2⟩)).abs
  obtain ⟨C, hC⟩ := ((hK.prod hK).image_of_continuousOn hcont).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun x hx y hy =>
    (hC (Set.mem_image_of_mem _ (show (x, y) ∈ K ×ˢ K from ⟨hx, hy⟩))).trans (le_max_left _ _)⟩

/-- For a bounded nonnegative test, the factorial series is finite on a
right neighborhood of zero. The radius can be chosen using the volume of
the compact window and a uniform bound on the kernel there. -/
theorem IsHuaPickrellDeterminantal.exists_pos_lintegral_pointTestSum_exp_lt_top
    {s : ℝ} {μ : Measure Omega} [IsProbabilityMeasure μ] (h : IsHuaPickrellDeterminantal s μ)
    {K : Set ℝ} (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace)
    {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hfSupport : ∀ x ∉ K, f x = 0) (D : ℝ) (hD : ∀ x, f x ≤ D) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t * huaPickrellPointTestSum hK hpunct f ω)) ∂μ) < ∞ := by
  obtain ⟨C, hC, hKernel⟩ := exists_compact_huaPickrellBesselKernel_bound s hK hpunct
  obtain ⟨δ, hδ, hfin⟩ := exists_pos_tsum_determinantalMarkedTerm_exp_lt_top
    (huaPickrellBesselKernel s) huaPickrellPointSpace hK hC hKernel hf₀ hfSupport hD
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  let q := huaPickrellExponentialMark t f
  have hq : Measurable q := measurable_huaPickrellExponentialMark t hf
  have hqSupport (x : ℝ) (hx : x ∉ K) : q x = 0 := by
    simp [q, huaPickrellExponentialMark, hfSupport x hx]
  simp_rw [← huaPickrellMarkedProduct_exp hK hpunct hf₀ ht]
  rw [h.lintegral_markedProduct hK hpunct hq hqSupport]
  simp only [huaPickrellDeterminantalMarkedTerm_eq]
  exact hfin t ht htδ

/-- The finite real-valued exponential moments agree on a right
neighborhood of zero for any two probability laws with these correlations. -/
theorem integral_huaPickrellPointTestSum_exp_eq_nhds_right
    {s : ℝ} {μ ν : Measure Omega} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsHuaPickrellDeterminantal s μ) (hν : IsHuaPickrellDeterminantal s ν)
    {K : Set ℝ} (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace)
    {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hfSupport : ∀ x ∉ K, f x = 0) (D : ℝ) (hD : ∀ x, f x ≤ D) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ →
      let F : Omega → ℝ := fun ω => Real.exp (t * huaPickrellPointTestSum hK hpunct f ω)
      Integrable F μ ∧ Integrable F ν ∧ (∫ ω, F ω ∂μ) = ∫ ω, F ω ∂ν := by
  obtain ⟨δ, hδ, hfin⟩ := hμ.exists_pos_lintegral_pointTestSum_exp_lt_top
    hK hpunct hf hf₀ hfSupport D hD
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  dsimp only
  let F : Omega → ℝ := fun ω => Real.exp (t * huaPickrellPointTestSum hK hpunct f ω)
  have hF : Measurable F := Real.continuous_exp.measurable.comp
    ((measurable_huaPickrellPointTestSum hK hpunct hf hfSupport).const_mul t)
  have hF₀ (ω : Omega) : 0 ≤ F ω := (Real.exp_pos _).le
  have hEq := lintegral_huaPickrellPointTestSum_exp_eq hμ hν hK hpunct hf hf₀ hfSupport ht
  change (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) = _ at hEq
  have hIntμ : Integrable F μ := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF₀)).mpr (hfin t ht htδ)⟩
  have hIntν : Integrable F ν := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF₀)).mpr
      (hEq ▸ hfin t ht htδ)⟩
  refine ⟨hIntμ, hIntν, ?_⟩
  change (∫ ω, F ω ∂μ) = ∫ ω, F ω ∂ν
  have hμ₀ := Eventually.of_forall (f := ae μ) hF₀
  have hν₀ := Eventually.of_forall (f := ae ν) hF₀
  rw [← ofReal_integral_eq_lintegral_ofReal hIntμ hμ₀,
    ← ofReal_integral_eq_lintegral_ofReal hIntν hν₀] at hEq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg hF₀) (integral_nonneg hF₀)).mp hEq

end

end ISDE
