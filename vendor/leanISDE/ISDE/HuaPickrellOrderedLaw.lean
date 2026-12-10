import ISDE.HuaPickrellParticleLawUniqueness

/-! The ordered point law of Definition 5.2 without an enhanced-state
premise. A finite local squared intensity puts any such law in the
square-summable rows, where the checked determinacy result applies. -/

open Filter Function MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations

def huaPickrellOrderedSignedPoint (w : WPlus × WPlus) : ℕ ⊕ ℕ → ℝ :=
  Sum.elim w.1.val (fun i => -w.2.val i)

noncomputable def huaPickrellOrderedFactorialStatistic {k : ℕ}
    (f : (Fin k → ℝ) → ℝ≥0∞) (w : WPlus × WPlus) : ℝ≥0∞ :=
  ∑' e : Fin k ↪ (ℕ ⊕ ℕ),
    {y : Fin k → ℝ | ∀ i, y i ∈ huaPickrellPointSpace}.indicator f
      (fun i => huaPickrellOrderedSignedPoint w (e i))

/-- An ordered signed particle law with exactly the correlations of the
corrected kernel. No square-summability assumption is imposed. -/
def IsHuaPickrellOrderedDeterminantal (s : ℝ) (ν : ProbabilityMeasure (WPlus × WPlus)) : Prop :=
  ∀ k : ℕ,
    let v := volume.restrict {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ huaPickrellPointSpace}
    (∀ᵐ y ∂v, 0 ≤ huaPickrellCorrelation s y) ∧
    ∀ f : (Fin (k + 1) → ℝ) → ℝ≥0∞, Measurable f →
      (∫⁻ w, huaPickrellOrderedFactorialStatistic f w ∂ν.toMeasure) =
        ∫⁻ y, f y * ENNReal.ofReal (huaPickrellCorrelation s y) ∂v

private theorem measurable_orderedPlus (i : ℕ) :
    Measurable (fun w : WPlus × WPlus => w.1.val i) :=
  (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst)

private theorem measurable_orderedMinus (i : ℕ) :
    Measurable (fun w : WPlus × WPlus => w.2.val i) :=
  (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd)

private theorem measurable_orderedSignedPoint (i : ℕ ⊕ ℕ) :
    Measurable (fun w => huaPickrellOrderedSignedPoint w i) := by
  cases i with
  | inl i => exact measurable_orderedPlus i
  | inr i => exact (measurable_orderedMinus i).neg

private theorem measurable_orderedFactorialStatistic {k : ℕ} {f : (Fin k → ℝ) → ℝ≥0∞}
    (hf : Measurable f) : Measurable (huaPickrellOrderedFactorialStatistic f) := by
  let : Countable (Fin k ↪ (ℕ ⊕ ℕ)) := Function.Embedding.coe_injective.countable
  apply Measurable.tsum
  intro e
  have hP : MeasurableSet {y : Fin k → ℝ | ∀ i, y i ∈ huaPickrellPointSpace} := by
    rw [show {y : Fin k → ℝ | ∀ i, y i ∈ huaPickrellPointSpace} =
      ⋂ i, (fun y : Fin k → ℝ => y i) ⁻¹' huaPickrellPointSpace by ext y; simp]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_huaPickrellPointSpace
  exact (hf.indicator hP).comp
    (measurable_pi_iff.mpr fun i => measurable_orderedSignedPoint (e i))

theorem isHuaPickrellOrderedDeterminantal_map_orderedRows {s : ℝ} {μ : ProbabilityMeasure Omega}
    (h : IsHuaPickrellDeterminantal s μ.toMeasure) :
    IsHuaPickrellOrderedDeterminantal s (μ.map huaPickrellOrderedRows) := by
  intro k
  refine ⟨(h k).1, fun f hf => ?_⟩
  rw [ProbabilityMeasure.toMeasure_map,
    lintegral_map (measurable_orderedFactorialStatistic hf) measurable_huaPickrellOrderedRows]
  exact (h k).2 f hf

private def squareRows : Set (WPlus × WPlus) :=
  {w | Summable (fun i => (w.1.val i)^2) ∧ Summable (fun i => (w.2.val i)^2)}

private theorem tsum_ofReal_ne_top_iff_summable_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑' i, ENNReal.ofReal (f i)) ≠ ∞ ↔ Summable f := by
  let g (i : ℕ) : ℝ≥0 := ⟨f i, hf i⟩
  have he (i : ℕ) : ENNReal.ofReal (f i) = (g i : ℝ≥0∞) :=
    show ENNReal.ofReal (g i : ℝ) = (g i : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal
  simp_rw [he, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  rfl

private theorem measurableSet_squareRows : MeasurableSet squareRows := by
  have hp : Measurable (fun w : WPlus × WPlus => ∑' i, ENNReal.ofReal ((w.1.val i)^2)) :=
    Measurable.tsum fun i => ((measurable_orderedPlus i).pow_const 2).ennreal_ofReal
  have hm : Measurable (fun w : WPlus × WPlus => ∑' i, ENNReal.ofReal ((w.2.val i)^2)) :=
    Measurable.tsum fun i => ((measurable_orderedMinus i).pow_const 2).ennreal_ofReal
  have he : squareRows =
      {w : WPlus × WPlus | (∑' i, ENNReal.ofReal ((w.1.val i)^2)) ≠ ∞} ∩
      {w : WPlus × WPlus | (∑' i, ENNReal.ofReal ((w.2.val i)^2)) ≠ ∞} := by
    ext w
    simp only [squareRows, mem_ofPred_eq, mem_inter_iff,
      tsum_ofReal_ne_top_iff_summable_nonneg (fun _ => sq_nonneg _)]
  rw [he]
  exact ((measurableSet_eq_fun hp measurable_const).compl).inter
    ((measurableSet_eq_fun hm measurable_const).compl)

open scoped Classical in
private noncomputable def squareRowsLift (w : WPlus × WPlus) : Omega :=
  if h : w ∈ squareRows then
    { alphaPlus := w.1.val
      alphaMinus := w.2.val
      gamma1 := 0
      gamma2 := 0
      plus_nonneg := w.1.property.2
      minus_nonneg := w.2.property.2
      plus_antitone := w.1.property.1
      minus_antitone := w.2.property.1
      plus_sq_summable := h.1
      minus_sq_summable := h.2
      gamma2_nonneg := le_rfl }
  else omegaZero

private theorem measurable_squareRowsLift : Measurable squareRowsLift := by
  classical
  rw [measurable_omega_iff_deltaCoordinates]
  let D (w : WPlus × WPlus) :=
    (w.1.val, w.2.val, (0 : ℝ),
      (∑' i, (w.1.val i)^2) + ∑' i, (w.2.val i)^2)
  have hD : Measurable D := (measurable_subtype_coe.comp measurable_fst).prodMk
    ((measurable_subtype_coe.comp measurable_snd).prodMk
      (measurable_const.prodMk
        ((Measurable.tsum fun i => (measurable_orderedPlus i).pow_const 2).add
          (Measurable.tsum fun i => (measurable_orderedMinus i).pow_const 2))))
  have he : Omega.deltaCoordinates ∘ squareRowsLift =
      squareRows.piecewise D (fun _ => Omega.deltaCoordinates omegaZero) := by
    funext w
    by_cases hw : w ∈ squareRows
    · simp [squareRowsLift, hw, D, Omega.deltaCoordinates, Omega.delta]
    · simp [squareRowsLift, hw]
  rw [he]
  exact hD.piecewise measurableSet_squareRows measurable_const

private theorem orderedRows_squareRowsLift {w : WPlus × WPlus} (hw : w ∈ squareRows) :
    huaPickrellOrderedRows (squareRowsLift w) = w := by
  rw [squareRowsLift, dite_eq_left hw]
  exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private theorem isDeterminantal_squareRowsLift {s : ℝ} {ν : ProbabilityMeasure (WPlus × WPlus)}
    (h : IsHuaPickrellOrderedDeterminantal s ν)
    (hsq : ∀ᵐ w ∂ν.toMeasure, w ∈ squareRows) :
    IsHuaPickrellDeterminantal s (ν.map squareRowsLift).toMeasure := by
  intro k
  refine ⟨(h k).1, fun f hf => ?_⟩
  rw [ProbabilityMeasure.toMeasure_map,
    lintegral_map (measurable_huaPickrellFactorialStatistic hf) measurable_squareRowsLift,
    ← (h k).2 f hf]
  apply lintegral_congr_ae
  filter_upwards [hsq] with w hw
  change huaPickrellOrderedFactorialStatistic f (huaPickrellOrderedRows (squareRowsLift w)) =
    huaPickrellOrderedFactorialStatistic f w
  rw [orderedRows_squareRowsLift hw]

/-- The integrability input for lifting an arbitrary ordered configuration
law. It is local at every upper radius and includes the accumulation
near zero. -/
def HuaPickrellLocalSquareIntensityFinite (s : ℝ) : Prop :=
  ∀ N : ℕ, (∫⁻ x in {x : ℝ | x ≠ 0 ∧ |x| ≤ (N : ℝ)},
      ENNReal.ofReal (x^2) * ENNReal.ofReal (huaPickrellBesselKernel s x x)) ≠ ∞

theorem huaPickrellLocalSquareIntensityFinite_of_diagonal_upper {s ε C : ℝ} (hε : 0 < ε)
    (hUpper : ∀ x : ℝ, 0 < |x| → |x| ≤ ε → huaPickrellBesselKernel s x x ≤ C / x^2) :
    HuaPickrellLocalSquareIntensityFinite s := by
  intro N
  let A : Set ℝ := {x | x ≠ 0 ∧ |x| ≤ (N : ℝ)}
  let K := Icc (-(N : ℝ)) (N : ℝ) ∩ {x : ℝ | ε ≤ |x|}
  have hK : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  let H (x : ℝ) := x^2 * huaPickrellBesselKernel s x x
  have hc : ContinuousOn H K := by
    apply ContinuousOn.mul (continuous_id.pow 2).continuousOn
    apply (continuousOn_huaPickrellBesselKernel s).comp
      (continuous_id.prodMk continuous_id).continuousOn
    intro x hx
    have hx' : x ≠ 0 := abs_pos.mp (hε.trans_le hx.2)
    exact ⟨hx', hx'⟩
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc
  let R := max C M
  have hA : MeasurableSet A :=
    measurableSet_huaPickrellPointSpace.inter (measurableSet_le continuous_abs.measurable measurable_const)
  have hAfinite : volume A ≠ ∞ := ne_top_of_le_ne_top
    (isCompact_Icc.measure_ne_top (μ := (volume : Measure ℝ)))
    (measure_mono (fun _ hx => abs_le.mp hx.2))
  have hbound : ∀ᵐ x ∂volume.restrict A,
      ENNReal.ofReal (x^2) * ENNReal.ofReal (huaPickrellBesselKernel s x x) ≤ ENNReal.ofReal R := by
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_mono
    by_cases h : |x| ≤ ε
    · have hxne : x ^ 2 ≠ 0 := pow_ne_zero _ hx.1
      calc
        _ ≤ x^2 * (C / x^2) :=
          mul_le_mul_of_nonneg_left (hUpper x (abs_pos.mpr hx.1) h) (sq_nonneg _)
        _ = C := by field_simp [hx.1]
        _ ≤ R := le_max_left _ _
    · have hx' : x ∈ K := ⟨abs_le.mp hx.2, le_of_not_ge h⟩
      exact (hM (mem_image_of_mem _ hx')).trans (le_max_right _ _)
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal R * volume A)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfinite)
  exact (lintegral_mono_ae hbound).trans_eq (by rw [lintegral_const, Measure.restrict_apply_univ])

private theorem ae_mem_squareRows_of_orderedDeterminantal
    {s : ℝ} {ν : ProbabilityMeasure (WPlus × WPlus)} (h : IsHuaPickrellOrderedDeterminantal s ν)
    (hFinite : HuaPickrellLocalSquareIntensityFinite s) :
    ∀ᵐ w ∂ν.toMeasure, w ∈ squareRows := by
  have hs (N : ℕ) : ∀ᵐ w ∂ν.toMeasure,
      huaPickrellOrderedFactorialStatistic (k := 1)
        (fun y => ({x : ℝ | |x| ≤ (N : ℝ)}.indicator (fun x => ENNReal.ofReal (x^2))) (y 0)) w ≠ ∞ := by
    let A : Set ℝ := {x | |x| ≤ (N : ℝ)}
    let f (y : Fin 1 → ℝ) := A.indicator (fun x => ENNReal.ofReal (x^2)) (y 0)
    have hA : MeasurableSet A := measurableSet_le continuous_abs.measurable measurable_const
    have hf : Measurable f := ((continuous_id.pow 2).measurable.ennreal_ofReal.indicator hA).comp
      (measurable_pi_apply 0)
    have hh : (∫⁻ w, huaPickrellOrderedFactorialStatistic f w ∂ν.toMeasure) ≠ ∞ := by
      rw [(h 0).2 f hf]
      let e := MeasurableEquiv.funUnique (Fin 1) ℝ
      have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
      let B : Set ℝ := {x | x ≠ 0}
      have hB : MeasurableSet B := measurableSet_huaPickrellPointSpace
      have hpre : {y : Fin 1 → ℝ | ∀ i, y i ∈ huaPickrellPointSpace} = e ⁻¹' B := by
        ext y
        simp only [mem_ofPred_eq, mem_preimage, B, huaPickrellPointSpace]
        constructor
        · intro hy
          exact hy 0
        · intro hy i
          exact Subsingleton.elim (0 : Fin 1) i ▸ hy
      rw [hpre]
      have hmap : MeasurePreserving e (volume.restrict (e ⁻¹' B)) (volume.restrict B) :=
        he.restrict_preimage hB
      have htest (y : Fin 1 → ℝ) : f y * ENNReal.ofReal (huaPickrellCorrelation s y) =
          A.indicator (fun x => ENNReal.ofReal (x^2) *
            ENNReal.ofReal (huaPickrellBesselKernel s x x)) (e y) := by
        have hdet : huaPickrellCorrelation s y = huaPickrellBesselKernel s (y 0) (y 0) := by
          exact Matrix.det_fin_one (fun i j => huaPickrellBesselKernel s (y i) (y j))
        change A.indicator (fun x => ENNReal.ofReal (x^2)) (y 0) * _ = _
        rw [hdet]
        by_cases hy : y 0 ∈ A
        · rw [indicator_of_mem hy, indicator_of_mem (show e y ∈ A from hy)]
          rfl
        · rw [indicator_of_notMem hy, indicator_of_notMem (show e y ∉ A from hy), zero_mul]
      simp_rw [htest]
      rw [hmap.lintegral_comp_emb e.measurableEmbedding, lintegral_indicator hA,
        Measure.restrict_restrict hA]
      rw [show A ∩ B = {x : ℝ | x ≠ 0 ∧ |x| ≤ (N : ℝ)} by ext x; simp [A, B, and_comm]]
      exact hFinite N
    exact ae_lt_top' (measurable_orderedFactorialStatistic hf).aemeasurable hh |>.mono
      fun _ hw => hw.ne
  filter_upwards [ae_all_iff.mpr hs] with w hw
  obtain ⟨N, hN⟩ := exists_nat_ge (max (w.1.val 0) (w.2.val 0))
  let f (y : Fin 1 → ℝ) := {x : ℝ | |x| ≤ (N : ℝ)}.indicator
    (fun x => ENNReal.ofReal (x^2)) (y 0)
  have hterm (e : Fin 1 ↪ (ℕ ⊕ ℕ)) :
      ({y : Fin 1 → ℝ | ∀ i, y i ∈ huaPickrellPointSpace}.indicator f
        (fun i => huaPickrellOrderedSignedPoint w (e i))) =
        ENNReal.ofReal ((huaPickrellOrderedSignedPoint w (e 0))^2) := by
    let x := huaPickrellOrderedSignedPoint w (e 0)
    have hbound : |x| ≤ (N : ℝ) := by
      unfold x
      cases h : e 0 with
      | inl j =>
        rw [huaPickrellOrderedSignedPoint, Sum.elim_inl, abs_of_nonneg (w.1.property.2 j)]
        exact (w.1.property.1 (Nat.zero_le j)).trans ((le_max_left _ _).trans hN)
      | inr j =>
        rw [huaPickrellOrderedSignedPoint, Sum.elim_inr, abs_neg, abs_of_nonneg (w.2.property.2 j)]
        exact (w.2.property.1 (Nat.zero_le j)).trans ((le_max_right _ _).trans hN)
    by_cases hx : x = 0
    · have hy : (fun i => huaPickrellOrderedSignedPoint w (e i)) ∉
          {y : Fin 1 → ℝ | ∀ i, y i ∈ huaPickrellPointSpace} := fun hy => hy 0 hx
      rw [indicator_of_notMem hy]
      change 0 = ENNReal.ofReal (x^2)
      simp [hx]
    · have hy : (fun i => huaPickrellOrderedSignedPoint w (e i)) ∈
          {y : Fin 1 → ℝ | ∀ i, y i ∈ huaPickrellPointSpace} :=
        fun i => Subsingleton.elim (0 : Fin 1) i ▸ hx
      rw [indicator_of_mem hy]
      exact indicator_of_mem (show x ∈ {x : ℝ | |x| ≤ (N : ℝ)} from hbound) _
  have hsum := hw N
  change huaPickrellOrderedFactorialStatistic f w ≠ ∞ at hsum
  unfold huaPickrellOrderedFactorialStatistic at hsum
  simp only [hterm] at hsum
  let E := Function.Embedding.oneEmbeddingEquiv (one := Fin 1) (α := ℕ ⊕ ℕ)
  have he := E.tsum_eq (fun i => ENNReal.ofReal ((huaPickrellOrderedSignedPoint w i)^2))
  change (∑' e : Fin 1 ↪ (ℕ ⊕ ℕ), ENNReal.ofReal ((huaPickrellOrderedSignedPoint w (e 0))^2)) =
    ∑' i, ENNReal.ofReal ((huaPickrellOrderedSignedPoint w i)^2) at he
  rw [he] at hsum
  have hp := ne_top_of_le_ne_top hsum
    (ENNReal.tsum_comp_le_tsum_of_injective Sum.inl_injective
      (fun i => ENNReal.ofReal ((huaPickrellOrderedSignedPoint w i)^2)))
  have hm := ne_top_of_le_ne_top hsum
    (ENNReal.tsum_comp_le_tsum_of_injective Sum.inr_injective
      (fun i => ENNReal.ofReal ((huaPickrellOrderedSignedPoint w i)^2)))
  exact ⟨(tsum_ofReal_ne_top_iff_summable_nonneg (fun _ => sq_nonneg _)).mp hp,
    (tsum_ofReal_ne_top_iff_summable_nonneg (fun _ => sq_nonneg _)).mp (by
      simpa only [huaPickrellOrderedSignedPoint, Sum.elim_inr, neg_sq] using hm)⟩

/-- The corrected kernel determines a unique probability on the ordered
rows, with no assumed enhanced state or square-summability premise. -/
theorem huaPickrellOrderedDeterminantal_unique {s : ℝ}
    {μ ν : ProbabilityMeasure (WPlus × WPlus)}
    (hμ : IsHuaPickrellOrderedDeterminantal s μ)
    (hν : IsHuaPickrellOrderedDeterminantal s ν)
    (hFinite : HuaPickrellLocalSquareIntensityFinite s) :
    μ = ν := by
  have hμsq := ae_mem_squareRows_of_orderedDeterminantal hμ hFinite
  have hνsq := ae_mem_squareRows_of_orderedDeterminantal hν hFinite
  have he (m : ProbabilityMeasure (WPlus × WPlus))
      (hm : ∀ᵐ w ∂m.toMeasure, w ∈ squareRows) :
      (m.map squareRowsLift).map huaPickrellOrderedRows = m := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_huaPickrellOrderedRows measurable_squareRowsLift]
    have hcongr : huaPickrellOrderedRows ∘ squareRowsLift =ᵐ[m.toMeasure] id :=
      hm.mono fun _ hw => orderedRows_squareRowsLift hw
    rw [Measure.map_congr hcongr, Measure.map_id]
  rw [← he μ hμsq, ← he ν hνsq]
  exact huaPickrellOrderedRows_map_eq_of_isDeterminantal
    (isDeterminantal_squareRowsLift hμ hμsq) (isDeterminantal_squareRowsLift hν hνsq)

end ISDE
