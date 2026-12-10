import ISDE.InverseWishartNativeKernel
import ISDE.ParticleCounts
import ISDE.Probability.DeterminantalMarked
import ISDE.Probability.MomentGeneratingFunctionUniqueness
import ISDE.Probability.PositiveCountEncoding

/-! The inverse-Bessel correlation functions determine the ordered positive
particle law. Compact-window exponential marks determine joint count laws. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENat ENNReal Topology

namespace ISDE

private theorem finite_labels_in_compact {K : Set ℝ} (hK : IsCompact K)
    (hKpos : K ⊆ Ioi 0) {x : WPlus} (hx : Tendsto x.val atTop (𝓝 0)) :
    {i | x.val i ∈ K}.Finite := by
  have hzero : (0 : ℝ) ∈ Kᶜ := fun h => (lt_irrefl (0 : ℝ)) (hKpos h)
  have hkeys : ∀ᶠ i in atTop, x.val i ∈ Kᶜ :=
    hx.eventually (hK.isClosed.isOpen_compl.mem_nhds hzero)
  obtain ⟨n, hn⟩ := eventually_atTop.mp hkeys
  exact (Finset.range n).finite_toSet.subset fun i hi => by
    simpa only [Finset.mem_coe, Finset.mem_range] using
      (not_le.mp fun hni => hn i hni hi)

private noncomputable def pointTestSum (f : ℝ → ℝ) (x : WPlus) : ℝ :=
  ∑' i : ℕ, f (x.val i)

private theorem measurable_pointTestSum {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (pointTestSum f) :=
  Measurable.tsum fun i => hf.comp ((measurable_pi_apply i).comp measurable_subtype_coe)

private theorem pointTestSum_eq_sum {K : Set ℝ} {x : WPlus}
    (hS : {i | x.val i ∈ K}.Finite) {f : ℝ → ℝ} (hfSupport : ∀ z ∉ K, f z = 0) :
    pointTestSum f x = ∑ i ∈ hS.toFinset, f (x.val i) :=
  tsum_eq_sum fun i hi => hfSupport (x.val i) (mt (Set.Finite.mem_toFinset hS).mpr hi)

private noncomputable def markedFactorialStatistic
    (q : ℝ → ℝ≥0∞) (k : ℕ) (x : WPlus) : ℝ≥0∞ :=
  ∑' e : Fin k ↪ ℕ, ∏ i, q (x.val (e i))

private theorem measurable_markedFactorialStatistic {q : ℝ → ℝ≥0∞}
    (hq : Measurable q) (k : ℕ) : Measurable (markedFactorialStatistic q k) := by
  let : Countable (Fin k ↪ ℕ) := Function.Embedding.coe_injective.countable
  exact Measurable.tsum fun e => Finset.measurable_fun_prod _ fun i _ =>
    hq.comp ((measurable_pi_apply (e i)).comp measurable_subtype_coe)

private theorem markedFactorialStatistic_zero (q : ℝ → ℝ≥0∞) (x : WPlus) :
    markedFactorialStatistic q 0 x = 1 := by
  let : Unique (Fin 0 ↪ ℕ) :=
    ⟨⟨Embedding.ofIsEmpty⟩, fun e => Embedding.ext fun i => Fin.elim0 i⟩
  simp [markedFactorialStatistic]

private theorem lintegral_pointTestSum_exp_eq_series {c η : ℝ} {μ : ProbabilityMeasure WPlus}
    (hμ : IsInverseBesselAt c η μ) {K : Set ℝ} (hK : IsCompact K) (hKpos : K ⊆ Ioi 0)
    {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (hfSupport : ∀ z ∉ K, f z = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t * pointTestSum f x)) ∂μ.toMeasure) =
      ∑' k, determinantalMarkedTerm (inverseBesselKernelAt c η) (Ioi 0)
        (fun z => ENNReal.ofReal (Real.exp (t * f z) - 1)) k := by
  let q (z : ℝ) := ENNReal.ofReal (Real.exp (t * f z) - 1)
  have hq : Measurable q :=
    ((Real.continuous_exp.measurable.comp (hf.const_mul t)).sub measurable_const).ennreal_ofReal
  have hterm (k : ℕ) : Measurable (fun x : WPlus =>
      (k.factorial : ℝ≥0∞)⁻¹ * markedFactorialStatistic q k x) :=
    measurable_const.mul (measurable_markedFactorialStatistic hq k)
  calc
    _ = ∫⁻ x, ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ * markedFactorialStatistic q k x
        ∂μ.toMeasure := by
      apply lintegral_congr_ae
      filter_upwards [hμ.1] with x hx
      have hS := finite_labels_in_compact hK hKpos hx.2
      have hqSupport : ∀ i ∉ hS.toFinset, q (x.val i) = 0 := fun i hi => by
        simp [q, hfSupport _ (mt (Set.Finite.mem_toFinset hS).mpr hi)]
      have hmarked (z : ℝ) : (1 : ℝ≥0∞) + q z =
          ENNReal.ofReal (Real.exp (t * f z)) := by
        have hz : 0 ≤ Real.exp (t * f z) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht (hf₀ z)))
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hz, add_sub_cancel]
      change _ = ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
        ∑' e : Fin k ↪ ℕ, ∏ i, q (x.val (e i))
      rw [← prod_one_add_eq_tsum_factorial _ _ hqSupport]
      simp_rw [hmarked]
      rw [pointTestSum_eq_sum hS hfSupport, Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    _ = ∑' k : ℕ, ∫⁻ x, (k.factorial : ℝ≥0∞)⁻¹ * markedFactorialStatistic q k x
        ∂μ.toMeasure :=
      lintegral_tsum (fun k => (hterm k).aemeasurable)
    _ = _ := by
      apply tsum_congr
      intro k
      cases k with
      | zero => simp [markedFactorialStatistic_zero, determinantalMarkedTerm]
      | succ k =>
        rw [lintegral_const_mul _ (measurable_markedFactorialStatistic hq (k + 1))]
        have hp : Measurable (fun y : Fin (k + 1) → ℝ => ∏ i, q (y i)) :=
          Finset.measurable_fun_prod _ (fun i _ => hq.comp (measurable_pi_apply i))
        exact congrArg (((k + 1).factorial : ℝ≥0∞)⁻¹ * ·) ((hμ.2 k).2 _ hp)

private theorem map_pointTestSum_eq_of_isInverseBesselAt {c η : ℝ}
    {μ ν : ProbabilityMeasure WPlus}
    (hμ : IsInverseBesselAt c η μ) (hν : IsInverseBesselAt c η ν)
    {K : Set ℝ} (hK : IsCompact K) (hKpos : K ⊆ Ioi 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hKernel : ∀ x ∈ K, ∀ y ∈ K, |inverseBesselKernelAt c η x y| ≤ C)
    {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (hfSupport : ∀ z ∉ K, f z = 0)
    {D : ℝ} (hD : ∀ x, f x ≤ D) :
    μ.toMeasure.map (pointTestSum f) = ν.toMeasure.map (pointTestSum f) := by
  obtain ⟨δ, hδ, hfin⟩ := exists_pos_tsum_determinantalMarkedTerm_exp_lt_top
    (inverseBesselKernelAt c η) (Ioi 0) hK hC hKernel hf₀ hfSupport hD
  let Y := pointTestSum f
  let F (t : ℝ) (x : WPlus) := Real.exp (t * Y x)
  have hY : Measurable Y := measurable_pointTestSum hf
  have hF (t : ℝ) : Measurable (F t) :=
    Real.continuous_exp.measurable.comp (hY.const_mul t)
  have hF₀ (t : ℝ) (x : WPlus) : 0 ≤ F t x := (Real.exp_pos _).le
  have hpos (m : ProbabilityMeasure WPlus) (hm : IsInverseBesselAt c η m)
      (t : ℝ) (ht : 0 ≤ t) (htδ : t < δ) :
      Integrable (F t) m.toMeasure := by
    refine ⟨(hF t).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (hF₀ t))).mpr ?_⟩
    change (∫⁻ x, ENNReal.ofReal (Real.exp (t * pointTestSum f x)) ∂m.toMeasure) < ⊤
    rw [lintegral_pointTestSum_exp_eq_series hm hK hKpos hf hf₀ hfSupport ht]
    exact hfin t ht htδ
  have hInt (m : ProbabilityMeasure WPlus) (hm : IsInverseBesselAt c η m) :
      Ioo (-δ) δ ⊆ integrableExpSet Y m.toMeasure := by
    intro t ht
    change Integrable (F t) m.toMeasure
    rcases le_or_gt t 0 with h | h
    · exact (integrable_const (1 : ℝ)).mono_nonneg
        (hF t).aestronglyMeasurable (ae_of_all _ (hF₀ t))
        (ae_of_all _ fun x => Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg h (tsum_nonneg fun i => hf₀ (x.val i))))
    · exact hpos m hm t h.le ht.2
  apply map_eq_of_mgf_eq_on_positive_interval hY.aemeasurable hY.aemeasurable hδ
    (hInt μ hμ) (hInt ν hν)
  intro t ht
  have ht₀ : 0 ≤ t := ht.1.le
  have he :
      (∫⁻ x, ENNReal.ofReal (F t x) ∂μ.toMeasure) =
        ∫⁻ x, ENNReal.ofReal (F t x) ∂ν.toMeasure :=
    (lintegral_pointTestSum_exp_eq_series hμ hK hKpos hf hf₀ hfSupport ht₀).trans
      (lintegral_pointTestSum_exp_eq_series hν hK hKpos hf hf₀ hfSupport ht₀).symm
  rw [← ofReal_integral_eq_lintegral_ofReal (hpos μ hμ t ht₀ ht.2) (ae_of_all _ (hF₀ t)),
    ← ofReal_integral_eq_lintegral_ofReal (hpos ν hν t ht₀ ht.2) (ae_of_all _ (hF₀ t))] at he
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (hF₀ t)) (integral_nonneg (hF₀ t))).mp he

/-- The correlation functions identify the full ordered law whenever the
inverse-Bessel kernel is bounded on compact positive windows. -/
private theorem eq_of_isInverseBesselAt_of_locallyBounded {c η : ℝ}
    {μ ν : ProbabilityMeasure WPlus}
    (hKernel : ∀ {K : Set ℝ}, IsCompact K → K ⊆ Ioi 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, |inverseBesselKernelAt c η x y| ≤ C)
    (hμ : IsInverseBesselAt c η μ) (hν : IsInverseBesselAt c η ν) : μ = ν := by
  classical
  apply eq_of_joint_countParticlesIoc
  intro I N
  obtain ⟨w, hw, henc⟩ := exists_pos_natWeightedSum_map_injective_fintype I
  let window (p : I) := Ioc (p.val.val : ℝ) (N : ℝ)
  let closedWindow (p : I) := Icc (p.val.val : ℝ) (N : ℝ)
  let K : Set ℝ := ⋃ p : I, closedWindow p
  have hK : IsCompact K := isCompact_iUnion fun _ => isCompact_Icc
  have hr (p : I) : 0 < (p.val.val : ℝ) := by exact_mod_cast p.val.property
  have hKpos : K ⊆ Ioi 0 := iUnion_subset fun p _ hz => (hr p).trans_le hz.1
  have hsub (p : I) : window p ⊆ K :=
    Ioc_subset_Icc_self.trans (subset_iUnion closedWindow p)
  let f (z : ℝ) := ∑ p : I, (window p).indicator (fun _ => w p) z
  have hf : Measurable f := Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.indicator measurableSet_Ioc
  have hf₀ : ∀ z, 0 ≤ f z := fun z => Finset.sum_nonneg fun p _ =>
    indicator_nonneg (fun _ _ => (hw p).le) _
  have hfSupport : ∀ z ∉ K, f z = 0 := fun z hz =>
    Finset.sum_eq_zero fun p _ => indicator_of_notMem (fun h => hz (hsub p h)) _
  have hD : ∀ z, f z ≤ ∑ p : I, w p := fun z => Finset.sum_le_sum fun p _ =>
    indicator_le_self' (fun _ _ => (hw p).le) z
  obtain ⟨C, hC, hKC⟩ := hKernel hK hKpos
  have hMap := map_pointTestSum_eq_of_isInverseBesselAt hμ hν hK hKpos hC hKC
    hf hf₀ hfSupport hD
  let count (x : WPlus) (p : I) := countParticlesIoc (p.val.val : ℝ) (N : ℝ) x
  let countNat (x : WPlus) (p : I) := (count x p).toNat
  let enc (m : I → ℕ) := ∑ p : I, w p * (m p : ℝ)
  have hcount (x : WPlus) (hS : {i | x.val i ∈ K}.Finite) (p : I) :
      count x p = ((hS.toFinset.filter (fun i => x.val i ∈ window p)).card : ℕ∞) := by
    rw [← encard_coe_eq_coe_finsetCard]
    change {i | x.val i ∈ window p}.encard =
      (↑(hS.toFinset.filter (fun i => x.val i ∈ window p)) : Set ℕ).encard
    congr 1
    ext i
    simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨hsub p h, h⟩, And.right⟩
  have hYEq (x : WPlus) (hx : Tendsto x.val atTop (𝓝 0)) :
      pointTestSum f x = enc (countNat x) := by
    have hS := finite_labels_in_compact hK hKpos hx
    rw [pointTestSum_eq_sum hS hfSupport]
    unfold f enc
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    unfold countNat
    rw [hcount x hS p, ENat.toNat_natCast]
    simp only [indicator]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcountNat : Measurable countNat := Measurable.of_eval fun p =>
    (measurable_of_countable ENat.toNat).comp (measurable_countParticlesIoc (p.val.val : ℝ) (N : ℝ))
  rw [Measure.map_congr (hμ.1.mono fun x hx => hYEq x hx.2),
    Measure.map_congr (hν.1.mono fun x hx => hYEq x hx.2)] at hMap
  change μ.toMeasure.map (enc ∘ countNat) = ν.toMeasure.map (enc ∘ countNat) at hMap
  have henc' : MeasurableEmbedding enc := henc
  rw [← Measure.map_map henc'.measurable hcountNat, ← Measure.map_map henc'.measurable hcountNat] at hMap
  have hNat := henc'.map_injective hMap
  let castVec (v : I → ℕ) := fun p => (v p : ℕ∞)
  have hcast : Measurable castVec := measurable_of_countable _
  have hrestore (x : WPlus) (hx : Tendsto x.val atTop (𝓝 0)) :
      castVec (countNat x) = count x := by
    have hS := finite_labels_in_compact hK hKpos hx
    funext p
    dsimp [castVec, countNat]
    rw [hcount x hS p, ENat.toNat_natCast]
  apply ProbabilityMeasure.toMeasure_injective
  change μ.toMeasure.map count = ν.toMeasure.map count
  rw [← Measure.map_congr (hμ.1.mono fun x hx => hrestore x hx.2),
    ← Measure.map_congr (hν.1.mono fun x hx => hrestore x hx.2)]
  change μ.toMeasure.map (castVec ∘ countNat) = ν.toMeasure.map (castVec ∘ countNat)
  rw [← Measure.map_map hcast hcountNat, ← Measure.map_map hcast hcountNat, hNat]

/-- The scale-explicit inverse-Bessel factorial correlations determine the
ordered particle law throughout the positive-scale parameter range. -/
theorem eq_of_isInverseBesselAt {c η : ℝ} (hc : 0 < c) (hη : -1 < η)
    {μ ν : ProbabilityMeasure WPlus} (hμ : IsInverseBesselAt c η μ)
    (hν : IsInverseBesselAt c η ν) : μ = ν := by
  apply eq_of_isInverseBesselAt_of_locallyBounded _ hμ hν
  intro K hK hKpos
  have hcont := (continuousOn_inverseBesselKernelAt c η hc hη).mono
    (show K ×ˢ K ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} from
      fun _ hp => ⟨hKpos hp.1, hKpos hp.2⟩)
  obtain ⟨B, hB⟩ := (hK.prod hK).exists_bound_of_continuousOn hcont
  exact ⟨max B 0, le_max_right _ _, fun x hx y hy =>
    (Real.norm_eq_abs _ ▸ hB (x, y) ⟨hx, hy⟩).trans (le_max_left _ _)⟩



theorem eq_of_isInverseBessel {η : ℝ} (hη : -1 < η)
    {μ ν : ProbabilityMeasure WPlus} (hμ : IsInverseBessel η μ)
    (hν : IsInverseBessel η ν) : μ = ν :=
  eq_of_isInverseBesselAt (c := 4) (by norm_num) hη
    ((isInverseBesselAt_four_iff η μ).mpr hμ) ((isInverseBesselAt_four_iff η ν).mpr hν)

end ISDE
