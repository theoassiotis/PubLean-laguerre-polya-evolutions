import GLNSpde.Draft.Conditional
import GLNSpde.Entire.HuaPickrellSquareMassProbability
import GLNSpde.Entire.RiderValkoISDESDE
import GLNSpde.Finite.ZeroTailReduction
import ISDE.Characteristic.StoppedDiagonalItoMaximal
import MatrixBougerol.ContinuousLocalItoLocality
import LaguerreEvolution.Internal.LaguerreTraceMomentLimit

/-! The actual finite-prefix noise in (72)–(73) of arXiv:2605.06429v1.
The stopped finite-driver estimate is imported from the pinned ISDE
formalisation. The rank-uniform energy is bounded by half of δ². -/

noncomputable section

open Set Filter Finset MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped BigOperators NNReal ENNReal Topology

namespace GLNSpde
open Draft

private theorem continuous_hpSquareMassNoiseDelta :
    Continuous (fun v : Upsilon => v.val.2.2.2) := continuous_subtype_val.snd.snd.snd

private theorem continuous_hpSquareMassNoiseCoeff (i : ℕ) :
    Continuous (fun v : Upsilon => (Real.sqrt 2 / 2) * (v.val.1 i)^2) :=
  (((continuous_apply i).comp continuous_subtype_val.fst).pow 2).const_mul _

/-- For a positive prefix, the noise in (72) uses the coefficient
`sqrt 2 / 2 * yᵢ²` on the original coordinate driver. -/
def hpSquarePrefixNoiseCoeff {Ω : Type} (X : Ω → Path Upsilon) (K : ℕ) (i : Fin K)
    (t : Time) (ω : Ω) : ℝ :=
  (Real.sqrt 2 / 2) * ((X ω t).val.1 i.val)^2

/-- The total fourth power of a positive prefix is bounded by δ². -/
theorem hpPositivePrefixFourthSum_le_delta_sq (K : ℕ) (v : Upsilon) :
    (∑ i ∈ range K, v.val.1 i ^ 4) ≤ v.val.2.2.2 ^ 2 := by
  have hQ : 0 ≤ hpPositivePrefixSquareSum K v :=
    sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ∑ i ∈ range K, hpPositivePrefixSquareSum K v * v.val.1 i ^ 2 := by
      apply sum_le_sum
      intro i hi
      have h := single_le_sum (f := fun j => v.val.1 j ^ 2) (fun _ _ => sq_nonneg _) hi
      calc
        _ = v.val.1 i ^ 2 * v.val.1 i ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = hpPositivePrefixSquareSum K v ^ 2 := by
      rw [← mul_sum, pow_two]
      rfl
    _ ≤ _ := pow_le_pow_left₀ hQ (hpPositivePrefixSquareSum_le K v) _

theorem hpSquarePrefixNoise_energy_le {Ω : Type} (X : Ω → Path Upsilon)
    (K : ℕ) (t : Time) (ω : Ω) :
    (∑ i : Fin K, hpSquarePrefixNoiseCoeff X K i t ω ^ 2) ≤ (X ω t).val.2.2.2 ^ 2 / 2 := by
  have hsqrt : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  calc
    _ = ∑ i : Fin K, (1 / 2 : ℝ) * ((X ω t).val.1 i.val) ^ 4 := by
      apply sum_congr rfl
      intro i _
      rw [hpSquarePrefixNoiseCoeff, mul_pow, div_pow, hsqrt]
      ring
    _ = (1 / 2 : ℝ) * ∑ i ∈ range K, ((X ω t).val.1 i) ^ 4 := by
      rw [← mul_sum]
      exact congrArg ((1 / 2 : ℝ) * ·) (Fin.sum_univ_eq_sum_range
        (fun j => ((X ω t).val.1 j) ^ 4) K)
    _ ≤ _ := by linarith only [hpPositivePrefixFourthSum_le_delta_sq K (X ω t)]

private theorem hpSquarePrefixNoiseCoeff_bound {Ω : Type} (X : Ω → Path Upsilon)
    (K : ℕ) (i : Fin K) (t : Time) (ω : Ω) :
    ‖hpSquarePrefixNoiseCoeff X K i t ω‖ ≤ (X ω t).val.2.2.2 := by
  have hs : 0 ≤ Real.sqrt 2 / 2 := div_nonneg (Real.sqrt_nonneg 2) (by norm_num)
  have hs' : Real.sqrt 2 / 2 ≤ 1 := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hq : ((X ω t).val.1 i.val)^2 ≤ hpPositivePrefixSquareSum K (X ω t) :=
    single_le_sum (fun _ _ => sq_nonneg _) (mem_range.mpr i.isLt)
  rw [hpSquarePrefixNoiseCoeff, Real.norm_of_nonneg (mul_nonneg hs (sq_nonneg _))]
  calc
    _ ≤ (1 : ℝ) * ((X ω t).val.1 i.val)^2 := mul_le_mul_of_nonneg_right hs' (sq_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using hq.trans (hpPositivePrefixSquareSum_le K (X ω t))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]



def hpSquarePrefixBasis {F : Filtration Time (inferInstance : MeasurableSpace Ω)}
    {B : ZeroIndex → Ω → Path ℝ} (hB : isBrownianFamily P F B) (K : ℕ) :
    SourceBrownianBasis K Ω P :=
  riderValkoSourceBasis (isBrownianFamily_precomp hB (fun i : Fin K => Sum.inr i.val)
    (fun _ _ h => Fin.ext (Sum.inr.inj h)))

theorem hpSquareMassPath_eval_measurable
    {F : Filtration Time (inferInstance : MeasurableSpace Ω)} (X : Ω → Path Upsilon)
    (hXa : ∀ t, @Measurable Ω Upsilon (F t) (borel Upsilon) (fun ω => X ω t)) (t : Time) :
    Measurable[F t] (fun ω => X ω t) := by
  have h : (inferInstance : MeasurableSpace Upsilon) = borel Upsilon := BorelSpace.measurable_eq
  exact (congrArg (fun m => @Measurable Ω Upsilon (F t) m (fun ω => X ω t)) h).mpr (hXa t)

private theorem hpSquarePrefixNoise_adapted
    {F : Filtration Time (inferInstance : MeasurableSpace Ω)} (X : Ω → Path Upsilon)
    (hXa : ∀ t, @Measurable Ω Upsilon (F t) (borel Upsilon) (fun ω => X ω t))
    (K : ℕ) (i : Fin K) :
    StronglyAdapted F (hpSquarePrefixNoiseCoeff X K i) :=
  fun t => (continuous_hpSquareMassNoiseCoeff i.val).measurable.comp
    (hpSquareMassPath_eval_measurable X hXa t) |>.stronglyMeasurable

omit [IsProbabilityMeasure P] in
private theorem hpSquarePrefixNoise_continuous (X : Ω → Path Upsilon) (K : ℕ) (i : Fin K) :
    ∀ᵐ ω ∂P, Continuous (fun t => hpSquarePrefixNoiseCoeff X K i t ω) :=
  ae_of_all _ fun ω => (continuous_hpSquareMassNoiseCoeff i.val).comp (X ω).continuous

/-- The finite sum of the actual prefix integrals in (73). -/
def hpSquarePrefixMartingale
    {F : Filtration Time (inferInstance : MeasurableSpace Ω)}
    {B : ZeroIndex → Ω → Path ℝ} (hB : isBrownianFamily P F B) (X : Ω → Path Upsilon)
    (hXa : ∀ t, @Measurable Ω Upsilon (F t) (borel Upsilon) (fun ω => X ω t))
    (K : ℕ) (t : Time) (ω : Ω) : ℝ :=
  ∑ i : Fin K, ISDE.Finite.diagonalCoordinateIto (hpSquarePrefixBasis hB K) (hpSquarePrefixNoiseCoeff X K)
    (hpSquarePrefixNoise_adapted X hXa K) (hpSquarePrefixNoise_continuous X K) i t ω

private def hpSquareMassExitSensor (X : Ω → Path Upsilon) (R : ℝ) (t : Time) (ω : Ω) : ℝ :=
  R - (X ω t).val.2.2.2

omit [MeasurableSpace Ω] in
private theorem continuous_hpSquareMassExitSensor (X : Ω → Path Upsilon) (R : ℝ) (ω : Ω) :
    Continuous (fun t => hpSquareMassExitSensor X R t ω) :=
  continuous_const.sub (continuous_hpSquareMassNoiseDelta.comp (X ω).continuous)

/-- Uniform stopped maximal estimate on the event that the initial
square mass is below the cap. Masking the integrands by this initial
event makes the estimate valid for arbitrary initial laws. -/
theorem hpSquarePrefixMartingale_stopped_maximal_on_initial_cap_le
    {F : Filtration Time (inferInstance : MeasurableSpace Ω)}
    {B : ZeroIndex → Ω → Path ℝ} (hB : isBrownianFamily P F B) (X : Ω → Path Upsilon)
    (hXa : ∀ t, @Measurable Ω Upsilon (F t) (borel Upsilon) (fun ω => X ω t))
    (K : ℕ) (T R : Time) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | (X ω 0).val.2.2.2 ≤ R ∧
        ∃ t ≤ T, ε < ‖hpSquarePrefixMartingale hB X hXa K
          (min t (boundedClosedExitTime (hpSquareMassExitSensor X R) T ω)) ω‖} ≤
      (T : ℝ) * ((R : ℝ) ^ 2 / 2) / ε ^ 2 := by
  classical
  let q := hpSquareMassExitSensor X R
  let D := hpSquarePrefixBasis hB K
  let L := hpSquarePrefixNoiseCoeff X K
  let A (i : Fin K) (t : Time) (ω : Ω) :=
    if (X ω 0).val.2.2.2 ≤ (R : ℝ) then L i t ω else 0
  have hqa : StronglyAdapted F q := fun t =>
    stronglyMeasurable_const.sub
      ((continuous_hpSquareMassNoiseDelta.measurable.comp
        (hpSquareMassPath_eval_measurable X hXa t)).stronglyMeasurable)
  have hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω) :=
    ae_of_all _ (continuous_hpSquareMassExitSensor X R)
  have hinit_meas : MeasurableSet[F 0] {ω | (X ω 0).val.2.2.2 ≤ R} :=
    (continuous_hpSquareMassNoiseDelta.measurable.comp
      (hpSquareMassPath_eval_measurable X hXa 0)) measurableSet_Iic
  have hAa (i : Fin K) : StronglyAdapted D.filtration (A i) := by
    intro t
    exact ((hpSquarePrefixNoise_adapted X hXa K i t).measurable.ite
      (F.mono (zero_le : (0 : Time) ≤ t) _ hinit_meas) measurable_const).stronglyMeasurable
  have hAc (i : Fin K) : ∀ᵐ ω ∂P, Continuous (fun t => A i t ω) := by
    filter_upwards [hpSquarePrefixNoise_continuous (P := P) X K i] with ω hω
    by_cases hc : (X ω 0).val.2.2.2 ≤ (R : ℝ)
    · simpa only [A, ite_eq_left hc] using hω
    · simpa only [A, ite_eq_right hc] using (continuous_const : Continuous (fun _ : Time => (0 : ℝ)))
  have hCap (ω : Ω) (hω : (X ω 0).val.2.2.2 ≤ (R : ℝ)) (r : Time)
      (hr : r ≤ boundedClosedExitTime q T ω) : (X ω r).val.2.2.2 ≤ R :=
    sub_nonneg.mp (boundedClosedExitTime_nonneg_through q T ω
      (continuous_hpSquareMassExitSensor X R ω) (sub_nonneg.mpr hω) r hr)
  have hCoeff : ∀ᵐ ω ∂P, ∀ r ≤ boundedClosedExitTime q T ω, ∀ i,
      ‖A i r ω‖ ≤ (R : ℝ) := ae_of_all _ fun ω r hr i => by
    by_cases hh : (X ω 0).val.2.2.2 ≤ (R : ℝ)
    · simp only [A, ite_eq_left hh]
      exact (hpSquarePrefixNoiseCoeff_bound X K i r ω).trans (hCap ω hh r hr)
    · simp [A, hh, R.coe_nonneg]
  have hEnergy : ∀ᵐ ω ∂P, ∀ r ≤ boundedClosedExitTime q T ω,
      (∑ i, A i r ω ^ 2) ≤ (R : ℝ)^2 / 2 := ae_of_all _ fun ω r hr => by
    by_cases hh : (X ω 0).val.2.2.2 ≤ (R : ℝ)
    · simp only [A, ite_eq_left hh]
      exact (hpSquarePrefixNoise_energy_le X K r ω).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀
          ((hpSquareMassExcess_nonneg (X ω r)).trans (hpSquareMassExcess_le (X ω r)))
          (hCap ω hh r hr) _) (by norm_num))
    · simp only [A, ite_eq_right hh, zero_pow (Nat.succ_ne_zero 1), sum_const_zero]
      positivity
  let J := ISDE.Finite.diagonalCoordinateIto D A hAa hAc
  have hJL (i : Fin K) :=
    MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_prefix_locality
      (D.brownian i) D.filtration (D.adapted i) (D.independent i) (L i) (A i)
      (hpSquarePrefixNoise_adapted X hXa K i) (hAa i) (hpSquarePrefixNoise_continuous X K i) (hAc i)
  let S : Set Ω := {ω | ∃ t ≤ T, ε < ‖∑ i, J i (min t (boundedClosedExitTime q T ω)) ω‖}
  have hsub : ∀ᵐ ω ∂P,
      ((X ω 0).val.2.2.2 ≤ R ∧
        ∃ t ≤ T, ε < ‖hpSquarePrefixMartingale hB X hXa K
          (min t (boundedClosedExitTime q T ω)) ω‖) → ω ∈ S := by
    filter_upwards [ae_all_iff.mpr hJL] with ω hω
    rintro ⟨hc, t, ht, hT⟩
    have he : hpSquarePrefixMartingale hB X hXa K
        (min t (boundedClosedExitTime q T ω)) ω =
        ∑ i, J i (min t (boundedClosedExitTime q T ω)) ω := by
      unfold hpSquarePrefixMartingale
      apply sum_congr rfl
      intro i _
      exact hω i T (fun r _ => (ite_eq_left hc).symm) _ ((min_le_left _ _).trans ht)
    exact ⟨t, ht, he ▸ hT⟩
  calc
    _ ≤ P.real S := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ _ := ISDE.Finite.diagonalCoordinateIto_stopped_maximal_probability_le
      D A hAa hAc q hqa hqc T R _ (by positivity) hCoeff hEnergy hε

private theorem hpSquareMass_exitProbability_tendsto_zero
    (X : Ω → Path Upsilon) (hXm : Measurable X) (T : Time) :
    Tendsto (fun R : ℕ => P.real {ω | ∃ t ≤ T, (R : ℝ) ≤ (X ω t).val.2.2.2}) atTop (𝓝 0) := by
  let E (R : ℕ) : Set Ω := {ω | ∃ t ≤ T, (R : ℝ) ≤ (X ω t).val.2.2.2}
  have hEm (R : ℕ) : MeasurableSet (E R) := by
    let G : Set (Path Upsilon) :=
      {p | MapsTo p (Icc 0 T) {v | v.val.2.2.2 < (R : ℝ)}}
    have hG : IsOpen G := ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc
      (isOpen_lt continuous_hpSquareMassNoiseDelta continuous_const)
    have hEq : E R = (X ⁻¹' G)ᶜ := by
      ext ω
      change (∃ t ≤ T, (R : ℝ) ≤ (X ω t).val.2.2.2) ↔
        ¬ MapsTo (X ω) (Icc 0 T) {v | v.val.2.2.2 < (R : ℝ)}
      constructor
      · rintro ⟨t, ht, hδ⟩ h
        exact (not_lt_of_ge hδ) (h ⟨zero_le, ht⟩)
      · intro hn
        by_contra h
        exact hn (fun t ht => lt_of_not_ge (fun hg => h ⟨t, ht.2, hg⟩))
    rw [hEq]
    exact (hG.measurableSet.preimage hXm).compl
  have hE : Antitone E := by
    intro r s hrs ω
    rintro ⟨t, ht, hδ⟩
    exact ⟨t, ht, (Nat.cast_le.mpr hrs).trans hδ⟩
  have hI : (⋂ R : ℕ, E R) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hw
    obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, le_rfl, zero_le⟩ : (Icc 0 T).Nonempty)
      (continuous_hpSquareMassNoiseDelta.comp (X ω).continuous).continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt ((X ω t).val.2.2.2)
    obtain ⟨u, hu, hNu⟩ := hw N
    exact (not_lt_of_ge (hNu.trans (ht ⟨zero_le, hu⟩))) hN
  have hp : Tendsto (fun R : ℕ => P (E R)) atTop (𝓝 0) := by
    change Tendsto ((⇑P) ∘ E) atTop (𝓝 0)
    simpa only [hI, measure_empty] using
      (tendsto_measure_iInter_atTop (μ := P) (fun R => (hEm R).nullMeasurableSet)
        hE ⟨0, measure_ne_top _ _⟩)
  exact ((ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hp)

private theorem hpNoise_rankBound_tendsto_zero (c : ℝ) :
    Tendsto (fun K : ℕ => c * (1 / (K : ℝ)) ^ 2) atTop (𝓝 0) := by
  simpa only [zero_pow (Nat.succ_ne_zero 1), mul_zero] using
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul c

/-- The actual normalized prefix martingale vanishes in probability.
The cap exit probabilities tend to zero by compact-time continuity of δ. -/
theorem hpSquarePrefixMartingale_normalized_tendstoInMeasure
    {F : Filtration Time (inferInstance : MeasurableSpace Ω)}
    {B : ZeroIndex → Ω → Path ℝ} (hB : isBrownianFamily P F B) (X : Ω → Path Upsilon)
    (hXm : Measurable X)
    (hXa : ∀ t, @Measurable Ω Upsilon (F t) (borel Upsilon) (fun ω => X ω t))
    (T : Time) :
    TendstoInMeasure P (fun (K : ℕ) ω => hpSquarePrefixMartingale hB X hXa K T ω / (K : ℝ))
      atTop (fun _ => 0) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr ?_
  intro ε hε
  refine tendsto_order.mpr ⟨fun d hd => Eventually.of_forall (fun _ => hd.trans_le measureReal_nonneg), ?_⟩
  intro d hd
  let E (R : ℕ) : Set Ω := {ω | ∃ t ≤ T, (R : ℝ) ≤ (X ω t).val.2.2.2}
  obtain ⟨R, hRsmall⟩ :=
    ((hpSquareMass_exitProbability_tendsto_zero (P := P) X hXm T).eventually_lt_const
      (half_pos hd)).exists
  change P.real (E R) < d / 2 at hRsmall
  let S : Time := (R : Time)
  let C : ℝ := (T : ℝ) * ((S : ℝ) ^ 2 / 2) / (ε / 2) ^ 2
  have hCool := (hpNoise_rankBound_tendsto_zero C).eventually_lt_const (half_pos hd)
  filter_upwards [hCool, eventually_ge_atTop (1 : ℕ)] with K hKsmall hKpos
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hKpos)
  let q := hpSquareMassExitSensor X S
  let H : Set Ω := {ω | (X ω 0).val.2.2.2 ≤ S ∧ ∃ t ≤ T,
      ε * (K : ℝ) / 2 < ‖hpSquarePrefixMartingale hB X hXa K
        (min t (boundedClosedExitTime q T ω)) ω‖}
  have hSub : {ω | ε ≤ ‖hpSquarePrefixMartingale hB X hXa K T ω / (K : ℝ) - (0 : ℝ)‖} ⊆
      E R ∪ H := by
    intro ω hw
    by_cases hω : ω ∈ E R
    · exact Or.inl hω
    have hq : boundedClosedExitTime q T ω = T := by
      apply boundedClosedExitTime_eq_cap_of_positive q T ω (continuous_hpSquareMassExitSensor X S ω)
      intro t ht
      apply sub_pos.mpr
      simp only [S, NNReal.coe_natCast]
      exact lt_of_not_ge (fun h => hω ⟨t, ht, h⟩)
    have h0 : (X ω 0).val.2.2.2 ≤ (S : ℝ) := by
      simp only [S, NNReal.coe_natCast]
      exact (lt_of_not_ge (fun h => hω ⟨0, zero_le, h⟩)).le
    refine Or.inr ⟨h0, T, le_rfl, ?_⟩
    change ε ≤ ‖hpSquarePrefixMartingale hB X hXa K T ω / (K : ℝ) - (0 : ℝ)‖ at hw
    rw [sub_zero, norm_div, Real.norm_of_nonneg hk.le] at hw
    have h := (le_div_iff₀ hk).mp hw
    rw [hq, min_self]
    exact (half_lt_self (mul_pos hε hk)).trans_le h
  have hStop : P.real H ≤ C * (1 / (K : ℝ)) ^ 2 := by
    have ht := hpSquarePrefixMartingale_stopped_maximal_on_initial_cap_le hB X hXa K T S
      (show 0 < ε * (K : ℝ) / 2 by positivity)
    refine ht.trans_eq ?_
    dsimp only [C]
    field_simp
  refine ((measureReal_mono hSub).trans (measureReal_union_le (E R) H)).trans_lt ?_
  linarith only [hRsmall, hStop, hKsmall]

end GLNSpde
