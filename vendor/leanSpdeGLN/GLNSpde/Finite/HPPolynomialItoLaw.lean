module

public import GLNSpde.Finite.HPPolynomialItoOccupation
public import GLNSpde.Entire.GLResidual
public import GLNSpde.Stochastic.AmplitudeExit
public import GLNSpde.Stochastic.LocalItoMartingale

/-! The corrected finite Cauchy polynomial residual and bracket on the
actual finite particle path law. The finite Cauchy weak equation is the
only process input. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Interval
open MatrixBougerol.ComplexItoProduct

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The source reverse polynomial from a row in the signed ordered chamber. -/
noncomputable def hpPolynomialValue (n : ℕ) (z : ℂ) : C(W n, ℂ) where
  toFun x := reversePolynomial (scaledRow x.1) z
  continuous_toFun := by
    have hs : Continuous (fun x : W n => scaledRow x.1) :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).div_const _
    exact continuous_reversePolynomial.comp (hs.prodMk continuous_const)

noncomputable def hpPolynomialDriftValue (n : ℕ) (s z : ℂ) : C(W n, ℂ) :=
  ⟨fun x => finiteHPDriftProposed n s (reversePolynomial (scaledRow x.1)) z,
    (continuous_hpPolynomial_drift s z).comp continuous_subtype_val⟩

/-- The finite Cauchy bracket includes the additive correction outside the
divided difference. -/
noncomputable def hpPolynomialBracketValue (n : ℕ) (z w : ℂ) : C(W n, ℂ) where
  toFun x := 2 * covariationDensity (reversePolynomial (scaledRow x.1)) z w +
    finiteHPBracketError (scaledRow x.1) z w
  continuous_toFun := by
    have he : (fun x : W n => 2 * covariationDensity (reversePolynomial (scaledRow x.1)) z w +
        finiteHPBracketError (scaledRow x.1) z w) =
        (fun x => ∑ j, hpPolynomialCoefficient x.1 j z * hpPolynomialCoefficient x.1 j w) :=
      funext fun x => (hp_polynomial_covariation_raw x.1 z w).symm
    rw [he]
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_hpPolynomialCoefficient z j).comp continuous_subtype_val).mul
        ((continuous_hpPolynomialCoefficient w j).comp continuous_subtype_val)

/-- The canonical scalar evaluation of the finite entire-polynomial residual. -/
noncomputable def hpPolynomialResidual {n : ℕ} (s z : ℂ) (t : Time) (p : Path (W n)) : ℂ :=
  hpPolynomialValue n z (p t) - hpPolynomialValue n z (p 0) -
    timeIntegral (fun r => hpPolynomialDriftValue n s z (p r)) t

theorem hpPolynomialResidual_zero {n : ℕ} (s z : ℂ) (p : Path (W n)) :
    hpPolynomialResidual s z 0 p = 0 := by simp [hpPolynomialResidual, timeIntegral]

theorem continuous_hpPolynomialResidual {n : ℕ} (s z : ℂ) :
    Continuous (fun q : Path (W n) × Time => hpPolynomialResidual s z q.2 q.1) := by
  unfold hpPolynomialResidual
  have he (g : Path (W n) × Time → Time) (hg : Continuous g) :
      Continuous (fun q : Path (W n) × Time => hpPolynomialValue n z (q.1 (g q))) :=
    (hpPolynomialValue n z).continuous.comp (continuous_eval.comp (continuous_fst.prodMk hg))
  exact ((he _ continuous_snd).sub (he _ continuous_const)).sub
    (continuous_path_timeIntegral (hpPolynomialDriftValue n s z).continuous)

theorem continuous_hpPolynomialResidual_path {n : ℕ} (s z : ℂ) (p : Path (W n)) :
    Continuous (fun t => hpPolynomialResidual s z t p) :=
  Continuous.comp (g := fun q : Path (W n) × Time => hpPolynomialResidual s z q.2 q.1)
    (f := fun t : Time => (p, t)) (continuous_hpPolynomialResidual (n := n) s z)
    (continuous_const.prodMk continuous_id)

theorem measurable_hpPolynomialResidual {n : ℕ} (s z : ℂ) (t : Time) :
    Measurable[pathFiltration t] (hpPolynomialResidual (n := n) s z t) :=
  (((hpPolynomialValue n z).continuous.measurable.comp (pathFiltration_measurable_eval t t le_rfl)).sub
    ((hpPolynomialValue n z).continuous.measurable.comp (pathFiltration_measurable_eval 0 t bot_le))).sub
      (pathFiltration_measurable_timeIntegral (hpPolynomialDriftValue n s z).continuous t)

/-- The finite compensated complex bilinear bracket. -/
noncomputable def hpPolynomialCompensatedBracket {n : ℕ} (s z w : ℂ) (t : Time) (p : Path (W n)) : ℂ :=
  hpPolynomialResidual s z t p * hpPolynomialResidual s w t p -
    timeIntegral (fun r => hpPolynomialBracketValue n z w (p r)) t

theorem hpPolynomialCompensatedBracket_zero {n : ℕ} (s z w : ℂ) (p : Path (W n)) :
    hpPolynomialCompensatedBracket s z w 0 p = 0 := by
  simp [hpPolynomialCompensatedBracket, hpPolynomialResidual_zero, timeIntegral]

theorem continuous_hpPolynomialCompensatedBracket {n : ℕ} (s z w : ℂ) :
    Continuous (fun q : Path (W n) × Time => hpPolynomialCompensatedBracket s z w q.2 q.1) :=
  ((continuous_hpPolynomialResidual s z).mul (continuous_hpPolynomialResidual s w)).sub
    (continuous_path_timeIntegral (hpPolynomialBracketValue n z w).continuous)

theorem continuous_hpPolynomialCompensatedBracket_path {n : ℕ} (s z w : ℂ) (p : Path (W n)) :
    Continuous (fun t => hpPolynomialCompensatedBracket s z w t p) :=
  Continuous.comp (g := fun q : Path (W n) × Time => hpPolynomialCompensatedBracket s z w q.2 q.1)
    (f := fun t : Time => (p, t)) (continuous_hpPolynomialCompensatedBracket (n := n) s z w)
    (continuous_const.prodMk continuous_id)

theorem measurable_hpPolynomialCompensatedBracket {n : ℕ} (s z w : ℂ) (t : Time) :
    Measurable[pathFiltration t] (hpPolynomialCompensatedBracket (n := n) s z w t) :=
  ((measurable_hpPolynomialResidual s z t).mul (measurable_hpPolynomialResidual s w t)).sub
    (pathFiltration_measurable_timeIntegral (hpPolynomialBracketValue n z w).continuous t)

/-- The norm of the full finite row supplies a canonical finite-rank clock. -/
noncomputable def hpParticleStop {n : ℕ} (k : ℕ) (p : Path (W n)) : Time :=
  amplitudeExit ((⟨fun x : W n => ‖x.1‖, continuous_subtype_val.norm⟩ : C(W n, ℝ)).comp p) k

theorem isStoppingTime_hpParticleStop {n : ℕ} (k : ℕ) :
    IsStoppingTime pathFiltration (fun p : Path (W n) => (hpParticleStop k p : WithTop Time)) :=
  isStoppingTime_amplitudeExit _ (fun t =>
    (continuous_subtype_val.norm : Continuous (fun x : W n => ‖x.1‖)).measurable.comp
      (pathFiltration_measurable_eval t t le_rfl)) k

theorem monotone_hpParticleStop {n : ℕ} (p : Path (W n)) : Monotone (hpParticleStop · p) :=
  amplitudeExit_mono _

theorem eventually_le_hpParticleStop {n : ℕ} (p : Path (W n)) (T : Time) :
    ∀ᶠ k in atTop, T ≤ hpParticleStop k p := amplitudeExit_eventually_ge _ T

/-- Fixed-rank compact localization bounds both the polynomial residual and
all its real-driver amplitudes. No sign condition is imposed on the row. -/
theorem hpPolynomial_prefix_bound (n k : ℕ) (s z : ℂ) :
    ∃ C : ℝ≥0, ∀ (p : Path (W n)), 0 < hpParticleStop k p → ∀ t ≤ hpParticleStop k p,
      ‖hpPolynomialResidual s z t p‖ ≤ (C : ℝ) ∧
        ∀ j, ‖hpPolynomialCoefficient (p t).1 j z‖ ≤ (C : ℝ) := by
  let box := Metric.closedBall (0 : Fin n → ℝ) (k : ℝ)
  let g (x : Fin n → ℝ) := ‖reversePolynomial (scaledRow x) z‖ +
    ‖finiteHPDriftProposed n s (reversePolynomial (scaledRow x)) z‖ +
      ∑ j, ‖hpPolynomialCoefficient x j z‖
  have hp : Continuous (fun x : Fin n → ℝ => reversePolynomial (scaledRow x) z) :=
    continuous_reversePolynomial.comp ((continuous_pi fun i => (continuous_apply i).div_const _).prodMk
      continuous_const)
  have hc : Continuous g :=
    (hp.norm.add (continuous_hpPolynomial_drift s z).norm).add
      (continuous_finsetSum _ fun j _ => (continuous_hpPolynomialCoefficient z j).norm)
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (k : ℝ)).exists_bound_of_continuousOn hc.continuousOn
  let D' : ℝ≥0 := D.toNNReal
  have hg (x : Fin n → ℝ) (hx : x ∈ box) : g x ≤ (D' : ℝ) :=
    (Real.le_norm_self _).trans ((hD x hx).trans (Real.le_coe_toNNReal _))
  have hsum (x : Fin n → ℝ) : 0 ≤ ∑ j, ‖hpPolynomialCoefficient x j z‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hP (x : Fin n → ℝ) (hx : x ∈ box) : ‖reversePolynomial (scaledRow x) z‖ ≤ (D' : ℝ) := by
    dsimp only [g] at hg
    linarith only [hg x hx, norm_nonneg (finiteHPDriftProposed n s (reversePolynomial (scaledRow x)) z), hsum x]
  have hDr (x : Fin n → ℝ) (hx : x ∈ box) :
      ‖finiteHPDriftProposed n s (reversePolynomial (scaledRow x)) z‖ ≤ (D' : ℝ) := by
    dsimp only [g] at hg
    linarith only [hg x hx, norm_nonneg (reversePolynomial (scaledRow x) z), hsum x]
  have hN (x : Fin n → ℝ) (hx : x ∈ box) (j : Fin n) :
      ‖hpPolynomialCoefficient x j z‖ ≤ (D' : ℝ) := by
    have hh := Finset.single_le_sum (fun j _ => norm_nonneg (hpPolynomialCoefficient x j z))
      (Finset.mem_univ j)
    dsimp only [g] at hg
    linarith only [hg x hx, norm_nonneg (reversePolynomial (scaledRow x) z),
      norm_nonneg (finiteHPDriftProposed n s (reversePolynomial (scaledRow x)) z), hh]
  refine ⟨(2 + (k : ℝ≥0)) * D', ?_⟩
  intro p hpos t ht
  have hx (r : Time) (hr : r ≤ t) : (p r).1 ∈ box := by
    have hb := amplitudeExit_through
      ((⟨fun x : W n => ‖x.1‖, continuous_subtype_val.norm⟩ : C(W n, ℝ)).comp p) k hpos (hr.trans ht)
    change ‖(p r).1 - 0‖ ≤ (k : ℝ)
    simp only [sub_zero]
    change ‖‖(p r).1‖‖ ≤ (k : ℝ) at hb
    simpa only [norm_norm] using hb
  have hI : ‖timeIntegral (fun r => hpPolynomialDriftValue n s z (p r)) t‖ ≤ (t : ℝ) * (D' : ℝ) := by
    unfold timeIntegral
    have hb : ∀ r ∈ Ι (0 : ℝ) (t : ℝ), ‖hpPolynomialDriftValue n s z (p r.toNNReal)‖ ≤ (D' : ℝ) := by
      intro r hr
      rw [uIoc_of_le t.coe_nonneg] at hr
      exact hDr _ (hx _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))
    simpa only [sub_zero, abs_of_nonneg t.coe_nonneg, mul_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb
  have ht' : (t : ℝ) ≤ (k : ℝ) := by
    have h := ht.trans (amplitudeExit_le
      ((⟨fun x : W n => ‖x.1‖, continuous_subtype_val.norm⟩ : C(W n, ℝ)).comp p) k)
    exact_mod_cast h
  have hDle : (D' : ℝ) ≤ (↑((2 + (k : ℝ≥0)) * D') : ℝ) := by
    push_cast
    nlinarith [D'.coe_nonneg, Nat.cast_nonneg (α := ℝ) k]
  constructor
  · unfold hpPolynomialResidual
    calc
      _ ≤ ‖hpPolynomialValue n z (p t) - hpPolynomialValue n z (p 0)‖ +
          ‖timeIntegral (fun r => hpPolynomialDriftValue n s z (p r)) t‖ := norm_sub_le _ _
      _ ≤ (D' : ℝ) + (D' : ℝ) + (t : ℝ) * (D' : ℝ) :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add (hP _ (hx _ le_rfl)) (hP _ (hx _ bot_le)))) hI
      _ ≤ _ := by
        push_cast
        have hmul := mul_le_mul_of_nonneg_right ht' D'.coe_nonneg
        linarith only [hmul]
  · exact fun j => (hN _ (hx _ le_rfl) j).trans hDle

private theorem hp_norm_complexProjection_le (q : Bool) (u : ℂ) : ‖complexProjection q u‖ ≤ ‖u‖ := by
  cases q
  · simpa [complexProjection] using Complex.abs_re_le_norm u
  · simpa [complexProjection] using Complex.abs_im_le_norm u

/-- The corrected finite Cauchy equation and bracket are actual local
martingales in the whole particle path filtration. The weak equation
supplies the time-null collision property through its nondegenerate noise. -/
theorem finiteHPPolynomial_martingales_of_realization {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (s : ℂ) (hn : n ≠ 0) (P : ProbabilityMeasure Ω) (F : Filtration Time mΩ)
    (Y : Ω → Path (W n)) (B : Fin n → Ω → Path ℝ) (hY : Measurable Y)
    (hYa : ∀ t, @Measurable Ω (W n) (F t) (borel (W n)) (fun ω => Y ω t))
    (hB : isBrownianFamily (P : Measure Ω) F B)
    (hint : ∀ᵐ ω ∂(P : Measure Ω), ∀ i (T : Time),
      IntervalIntegrable (fun r : ℝ => hpFiniteDrift s (Y ω r.toNNReal).1 i) volume 0 (T : ℝ))
    (hSDE : ∀ i T, TendstoInMeasure (P : Measure Ω)
      (fun k => itoSum (fun t ω => hpFiniteDiffusion (Y ω t).1 i) (fun t ω => B i ω t) T k) atTop
      (fun ω => (Y ω T).1 i - (Y ω 0).1 i -
        timeIntegral (fun t => hpFiniteDrift s (Y ω t).1 i) T)) :
    (∀ z, isComplexLocalMartingale ((P : Measure Ω).map Y) pathFiltration (hpPolynomialResidual s z)) ∧
      ∀ z w, isComplexLocalMartingale ((P : Measure Ω).map Y) pathFiltration
        (hpPolynomialCompensatedBracket s z w) := by
  have hYat (t : Time) : Measurable[F t] (fun ω => Y ω t) := by
    rw [BorelSpace.measurable_eq (α := W n)]
    exact hYa t
  have hFil : ∀ t, (@pathFiltration (W n) _ _ _ t).comap Y ≤ F t :=
    pathFiltration_comap_le F Y hYat
  let X : Process Ω (Fin n → ℝ) := fun t ω => (Y ω t).1
  have hXa : StronglyAdapted F X := fun t =>
    (continuous_subtype_val.measurable.comp (hYat t)).stronglyMeasurable
  have hXc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => X t ω) :=
    Eventually.of_forall fun ω => continuous_subtype_val.comp (Y ω).continuous
  have ha (i : Fin n) : ∀ᵐ ω ∂(P : Measure Ω), ∀ a b : ℝ,
      IntervalIntegrable (fun r : ℝ => hpFiniteDrift s (X r.toNNReal ω) i) volume a b := by
    filter_upwards [hint] with ω hω
    exact intervalIntegrable_timeExtension (g := fun t => hpFiniteDrift s (X t ω) i) (hω i)
  have hXI := hpSDE_canonical_residual s X hB hXa hXc hSDE
  have hsep (T : Time) := finiteHP_ties_time_null hB s X hXa hXc ha hXI T
  let K (z : ℂ) (j : Fin n) : Process Ω ℂ := fun t ω => hpPolynomialCoefficient (X t ω) j z
  have hKa (z : ℂ) (j : Fin n) : StronglyAdapted F (K z j) := fun t =>
    (continuous_hpPolynomialCoefficient z j).comp_stronglyMeasurable (hXa t)
  have hKc (z : ℂ) (j : Fin n) : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => K z j t ω) :=
    hXc.mono fun _ hc => (continuous_hpPolynomialCoefficient z j).comp hc
  let R (z : ℂ) : Process (Path (W n)) ℂ := hpPolynomialResidual s z
  let M (z : ℂ) : Process Ω ℂ := fun t ω => R z t (Y ω)
  have hRa (z : ℂ) : StronglyAdapted pathFiltration (R z) :=
    fun t => (measurable_hpPolynomialResidual s z t).stronglyMeasurable
  have hMa (z : ℂ) : StronglyAdapted F (M z) := fun t =>
    (hRa z t).comp_measurable (measurable_iff_comap_le.mpr (hFil t))
  have hMc (z : ℂ) : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => M z t ω) := by
    apply Eventually.of_forall
    intro ω
    change Continuous (fun t => hpPolynomialResidual s z t (Y ω))
    exact continuous_hpPolynomialResidual_path s z (Y ω)
  have hM0 (z : ℂ) (ω : Ω) : M z 0 ω = 0 := hpPolynomialResidual_zero s z (Y ω)
  have hRep (z : ℂ) (q : Bool) (T : Time) : complexCoordinate (M z) q T =ᵐ[(P : Measure Ω)]
      fun ω => ∑ j, driverIto hB j (complexCoordinate (K z j) q) (complexCoordinate_adapted (hKa z j) q)
        (complexCoordinate_continuous (hKc z j) q) T ω := by
    have h := finiteHPPolynomial_ito_fixedTime s hn X hB hXa hXc ha hXI
      (complexProjection q) z T (hsep T)
    have hnoise (j : Fin n) : complexCoordinate (K z j) q =
        hpPolynomialNoise X (complexProjection q) z j := by
      funext t ω
      rw [complexCoordinate_eq_projection]
      rfl
    filter_upwards [h] with ω hω
    rw [complexCoordinate_eq_projection]
    change complexProjection q (hpPolynomialResidual s z T (Y ω)) = _
    simp only [hpPolynomialResidual, hpPolynomialValue, hpPolynomialDriftValue, ContinuousMap.coe_mk,
      timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg]
    simpa only [hnoise] using hω
  have hLocal (z : ℂ) (q : Bool) : isLocalMartingale ((P : Measure Ω).map Y) pathFiltration
      (fun t p => complexProjection q (R z t p)) := by
    refine isLocalMartingale_map_of_finite_ito hY hFil hB id
      (fun j => complexCoordinate (K z j) q)
      (fun j => complexCoordinate_adapted (hKa z j) q)
      (fun j => complexCoordinate_continuous (hKc z j) q)
      _ (fun t => (complexProjection q).continuous.comp_stronglyMeasurable (hRa z t))
      (fun p => (complexProjection q).continuous.comp (continuous_hpPolynomialResidual_path s z p))
      (fun p => by simp [R, hpPolynomialResidual_zero])
      (fun t => (hRep z q t).mono fun ω h => by
        simpa only [complexCoordinate_eq_projection, M, id_eq] using h)
      hpParticleStop isStoppingTime_hpParticleStop monotone_hpParticleStop (fun p k => eventually_le_hpParticleStop p (k : Time)) ?_
    intro k
    obtain ⟨C, hC⟩ := hpPolynomial_prefix_bound n k s z
    refine ⟨⌈(C : ℝ)⌉₊, Eventually.of_forall fun ω hp j t ht => ?_⟩
    rw [complexCoordinate_eq_projection]
    exact (hp_norm_complexProjection_le q _).trans (((hC (Y ω) hp t ht).2 j).trans (Nat.le_ceil _))
  have hBracket (z w : ℂ) (q : Bool) : isLocalMartingale ((P : Measure Ω).map Y) pathFiltration
      (fun t p => complexProjection q (hpPolynomialCompensatedBracket s z w t p)) := by
    let A (j : Fin n ⊕ Fin n) : Process Ω ℂ :=
      j.elim (fun a t ω => M z t ω * K w a t ω) (fun a t ω => K z a t ω * M w t ω)
    have hAa (j : Fin n ⊕ Fin n) : StronglyAdapted F (A j) := by
      cases j with
      | inl a => exact fun t => (hMa z t).mul (hKa w a t)
      | inr a => exact fun t => (hKa z a t).mul (hMa w t)
    have hAc (j : Fin n ⊕ Fin n) : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => A j t ω) := by
      cases j with
      | inl a => exact ((hMc z).and (hKc w a)).mono (fun _ h => h.1.mul h.2)
      | inr a => exact ((hKc z a).and (hMc w)).mono (fun _ h => h.1.mul h.2)
    have h := complex_compensatedProduct_ito hB (M z) (M w) (hMa z) (hMa w) (hMc z) (hMc w)
      (hM0 z) (hM0 w) (K z) (K w) (hKa z) (hKa w) (hKc z) (hKc w) (hRep z) (hRep w) q
    refine isLocalMartingale_map_of_finite_ito hY hFil hB (Sum.elim id id)
      (fun j => complexCoordinate (A j) q)
      (fun j => complexCoordinate_adapted (hAa j) q)
      (fun j => complexCoordinate_continuous (hAc j) q)
      _ (fun t => ((complexProjection q).continuous.measurable.comp
        (measurable_hpPolynomialCompensatedBracket s z w t)).stronglyMeasurable)
      (fun p => (complexProjection q).continuous.comp (continuous_hpPolynomialCompensatedBracket_path s z w p))
      (fun p => by simp [hpPolynomialCompensatedBracket_zero])
      ?_ hpParticleStop isStoppingTime_hpParticleStop monotone_hpParticleStop (fun p k => eventually_le_hpParticleStop p (k : Time)) ?_
    · intro T
      filter_upwards [h] with ω hω
      have he (t : Time) : hpPolynomialBracketValue n z w (Y ω t) =
          ∑ j, K z j t ω * K w j t ω := (hp_polynomial_covariation_raw (X t ω) z w).symm
      simpa only [hpPolynomialCompensatedBracket, he, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, A, id_eq] using hω T
    · intro k
      obtain ⟨C, hC⟩ := hpPolynomial_prefix_bound n k s z
      obtain ⟨D, hD⟩ := hpPolynomial_prefix_bound n k s w
      refine ⟨⌈(C : ℝ) * (D : ℝ)⌉₊, Eventually.of_forall fun ω hp j t ht => ?_⟩
      rw [complexCoordinate_eq_projection]
      apply (hp_norm_complexProjection_le q _).trans
      refine le_trans ?_ (Nat.le_ceil ((C : ℝ) * (D : ℝ)))
      cases j with
      | inl a =>
        change ‖M z t ω * K w a t ω‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul ((hC (Y ω) hp t ht).1) ((hD (Y ω) hp t ht).2 a)
          (norm_nonneg _) C.coe_nonneg
      | inr a =>
        change ‖K z a t ω * M w t ω‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul ((hC (Y ω) hp t ht).2 a) ((hD (Y ω) hp t ht).1)
          (norm_nonneg _) C.coe_nonneg
  constructor
  · intro z
    simpa only [isComplexLocalMartingale, complexProjection, Bool.false_eq_true, ite_false, ite_true,
      Complex.reCLM_apply, Complex.imCLM_apply, R] using And.intro (hLocal z false) (hLocal z true)
  · intro z w
    simpa only [isComplexLocalMartingale, complexProjection, Bool.false_eq_true, ite_false, ite_true,
      Complex.reCLM_apply, Complex.imCLM_apply] using And.intro (hBracket z w false) (hBracket z w true)

/-- The exact finite Cauchy polynomial martingales, for any supplied weak
solution of (14), with no separate collision or entrance assumption. -/
theorem finiteHPPolynomialLaw_martingales {n : ℕ} (s : ℂ) (hn : n ≠ 0) (μ : PathLaw (W n))
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => hpFiniteDiffusion x.1 i)
      (fun x i => hpFiniteDrift s x.1 i)) :
    (∀ z, isComplexLocalMartingale (μ : Measure (Path (W n))) pathFiltration (hpPolynomialResidual s z)) ∧
      ∀ z w, isComplexLocalMartingale (μ : Measure (Path (W n))) pathFiltration
        (hpPolynomialCompensatedBracket s z w) := by
  obtain ⟨Ω, mΩ, P, F, Y, B, hY, hYlaw, hYa, _, hB, hint, hSDE⟩ := hSDE
  let : MeasurableSpace Ω := mΩ
  rw [← hYlaw]
  apply finiteHPPolynomial_martingales_of_realization s hn P F Y B hY hYa hB _ hSDE
  exact hint.mono fun _ h i T => h i (T : ℝ)

end GLNSpde
