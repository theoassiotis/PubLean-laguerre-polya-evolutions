module

public import GLNSpde.Finite.ZeroTailMaximalResidual
public import GLNSpde.Stochastic.BoundedStoppingDensity

/-! Quantitative maximal bounds for discounted terminal blocks of the
finite GL particle system (7), for every nonnegative initial tail. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open LaguerreGeneral.Internal MatrixBougerol.DeterministicExponentialIto

namespace GLNSpde

open Draft

/-- The original unscaled tail mass, discounted by its linear drift. -/
noncomputable def glDiscountedTailMass (θ : ℝ) {n : ℕ} (k : ℕ) (p : Path (WPlus n)) : Path ℝ :=
  ⟨fun t => Real.exp (-(θ / 2) * (t : ℝ)) * glTailMass k (p t).val, by
    exact (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (continuous_finsetSum _ fun i _ => (continuous_apply i).comp
        (continuous_subtype_val.comp p.continuous))⟩

theorem glDiscountedTailMass_nonneg (θ : ℝ) {n : ℕ} (k : ℕ) (p : Path (WPlus n)) (t : Time) :
    0 ≤ glDiscountedTailMass θ k p t :=
  mul_nonneg (Real.exp_nonneg _) (glTailMass_nonneg k (p t))

@[simp] theorem glDiscountedTailMass_zero (θ : ℝ) {n : ℕ} (k : ℕ) (p : Path (WPlus n)) :
    glDiscountedTailMass θ k p 0 = glTailMass k (p 0).val := by
  change Real.exp (-(θ / 2) * ((0 : Time) : ℝ)) * _ = _
  simp

theorem continuous_glDiscountedTailMass (θ : ℝ) (n k : ℕ) :
    Continuous (glDiscountedTailMass θ k : Path (WPlus n) → Path ℝ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : Path (WPlus n) × Time =>
    Real.exp (-(θ / 2) * (q.2 : ℝ)) * glTailMass k (q.1 q.2).val)
  exact (Real.continuous_exp.comp (continuous_const.mul (NNReal.continuous_coe.comp continuous_snd))).mul
    (continuous_finsetSum _ fun i _ => (continuous_apply i).comp
      (continuous_subtype_val.comp continuous_eval))

private theorem tail_martingale_sum {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ} {n : ℕ}
    (I : Fin n → Process Ω ℝ) (hI : ∀ j, Martingale (I j) F P) :
    Martingale (fun t ω => ∑ j, I j t ω) F P := by
  classical
  have h (s : Finset (Fin n)) : Martingale (fun t ω => ∑ j ∈ s, I j t ω) F P := by
    induction s using Finset.induction_on with
    | empty =>
      convert martingale_zero ℝ F P using 1
      funext t ω
      simp only [Finset.sum_empty, Pi.zero_apply]
    | insert i s hi ih =>
      convert (hI i).add ih using 1
      funext t ω
      simp only [Finset.sum_insert hi, Pi.add_apply]
  exact h Finset.univ

/-- A nonnegative path dominated by a finite local-integral equation has
its usual maximal bound when each noise amplitude is bounded by a fixed nonnegative multiple of itself. -/
theorem path_maximal_of_finiteIto_domination_mul
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {n : ℕ} {B : Fin n → Ω → Path ℝ}
    (hB : isBrownianFamily P F B) (Z : Ω → Path ℝ)
    (hZa : ∀ t, Measurable[F t] (fun ω => Z ω t)) (hZnonneg : ∀ ω t, 0 ≤ Z ω t)
    (c : ℝ) (hc : 0 ≤ c) (hZ0 : ∀ᵐ ω ∂P, Z ω 0 = c)
    (d : ℝ) (hd : 0 ≤ d)
    (K : Fin n → Process Ω ℝ) (hKa : ∀ j, StronglyAdapted F (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hdom : ∀ᵐ ω ∂P, ∀ t, Z ω t ≤ c + ∑ j, driverIto hB j (K j) (hKa j) (hKc j) t ω)
    (hKbound : ∀ᵐ ω ∂P, ∀ j t, ‖K j t ω‖ ≤ d * Z ω t)
    (T : Time) {a : ℝ} (ha : 0 < a) :
    a * P.real {ω | a ≤ prefixNorm T (Z ω)} ≤ c := by
  let A := {ω | a ≤ prefixNorm T (Z ω)}
  change a * P.real A ≤ c
  by_cases hca : c ≤ a
  · let τ (ω : Ω) := boundedLevelExit a T (Z ω)
    let σ (ω : Ω) : WithTop Time := τ ω
    let V (ω : Ω) := Z ω (τ ω)
    have hσ : IsStoppingTime F σ := isStoppingTime_boundedLevelExit Z hZa a T
    have hσT (ω : Ω) : σ ω ≤ T := WithTop.coe_le_coe.mpr (boundedLevelExit_le a T (Z ω))
    have hVbound : ∀ᵐ ω ∂P, ‖V ω‖ ≤ a := by
      filter_upwards [hZ0] with ω hω
      have h0 : ‖Z ω 0‖ ≤ a := by rw [hω, Real.norm_of_nonneg hc]; exact hca
      exact boundedLevelExit_through h0 le_rfl
    have hVm : StronglyMeasurable V := by
      have hZsa : StronglyAdapted F (fun t ω => Z ω t) := fun t => (hZa t).stronglyMeasurable
      have hprog := hZsa.isStronglyProgressive_of_continuous
        (fun ω => (Z ω).continuous)
      have he : stoppedValue (fun t ω => Z ω t) σ = V := by
        funext ω
        simp only [stoppedValue, σ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, V]
      rw [← he]
      exact (stronglyMeasurable_stoppedValue_of_le hprog hσ hσT).mono (F.le T)
    have hVi : Integrable V P := (integrable_const a).mono' hVm.aestronglyMeasurable hVbound
    have hspec (j : Fin n) := continuousLocalIto_spec (hB.2.2.1 j) F
      (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j)
      (K j) (hKa j) (hKc j)
    choose I hI hprefix using fun j => (hspec j).2.2
    let N : ℕ := ⌈d * a⌉₊
    let M : Process Ω ℝ := fun t ω => ∑ j, I j N t ω
    have hMm : Martingale M F P := tail_martingale_sum (fun j => I j N) (fun j => (hI j N).2.1)
    have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
      filter_upwards [ae_all_iff.mpr fun j => (hI j N).2.2.1] with ω hω
      exact continuous_finsetSum _ fun j _ => hω j
    have hM0 : M 0 =ᵐ[P] 0 := by
      have hz (j : Fin n) : I j N 0 =ᵐ[P] 0 := by
        obtain ⟨L, hL, hIL⟩ := (hI j N).2.2.2.2 0
        exact hIL.trans (ito_terminal_cutoff_zero (hB.2.2.1 j).toIsPreBrownianReal F
          (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j) _ L hL)
      filter_upwards [ae_all_iff.mpr hz] with ω hω
      exact Finset.sum_eq_zero fun j _ => hω j
    have hstop : ∀ᵐ ω ∂P, M (τ ω) ω = ∑ j, driverIto hB j (K j) (hKa j) (hKc j) (τ ω) ω := by
      filter_upwards [hZ0, hKbound, ae_all_iff.mpr hprefix] with ω h0 hb hp
      have hstart : ‖Z ω 0‖ ≤ a := by rw [h0, Real.norm_of_nonneg hc]; exact hca
      apply Finset.sum_congr rfl
      intro j _
      have hnoise (t : Time) (ht : t ≤ τ ω) : ‖K j t ω‖ ≤ (N : ℝ) :=
        (hb j t).trans ((mul_le_mul_of_nonneg_left
          ((Real.le_norm_self _).trans (boundedLevelExit_through hstart ht)) hd).trans
            (Nat.le_ceil (d * a)))
      exact (hp j (τ ω) N hnoise _ le_rfl).symm
    obtain ⟨hMi, hmeanM⟩ := continuous_martingale_bounded_stopped_mean F M hMm hMc σ hσ T hσT
    have hMV : stoppedValue M σ = fun ω => M (τ ω) ω := by
      funext ω
      simp only [stoppedValue, σ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [hMV] at hMi hmeanM
    rw [integral_congr_ae hM0] at hmeanM
    simp only [Pi.zero_apply, integral_zero] at hmeanM
    have hmean : (∫ ω, V ω ∂P) ≤ c := by
      have hcompare : V ≤ᵐ[P] fun ω => c + M (τ ω) ω := by
        filter_upwards [hdom, hstop] with ω hd hs
        exact (hd (τ ω)).trans_eq (by rw [hs])
      have h := integral_mono_ae hVi ((integrable_const c).add hMi) hcompare
      change (∫ ω, V ω ∂P) ≤ ∫ ω, c + M (τ ω) ω ∂P at h
      rw [integral_add (integrable_const c) hMi, integral_const, hmeanM, add_zero,
        probReal_univ, smul_eq_mul, one_mul] at h
      exact h
    have hsubset : A ⊆ {ω | a ≤ V ω} := by
      intro ω hω
      change a ≤ Z ω (τ ω)
      have hτT : τ ω ≤ T := boundedLevelExit_le a T (Z ω)
      have hbnd : a ≤ ‖Z ω (τ ω)‖ := by
        by_cases hlt : τ ω < T
        · exact boundedLevelExit_touch hlt
        · have he : τ ω = T := hτT.antisymm (le_of_not_gt hlt)
          have hr : ∃ r ≤ T, a ≤ ‖Z ω r‖ := by
            by_contra! hh
            exact (not_lt_of_ge hω) (prefixNorm_lt_iff.mpr hh)
          obtain ⟨r, hrT, hr⟩ := hr
          have hTr : T ≤ r := le_of_not_gt (fun hlt =>
            (not_lt_of_ge hr) (boundedLevelExit_before (he.symm ▸ hlt)))
          rw [he, ← hrT.antisymm hTr]
          exact hr
      rwa [Real.norm_of_nonneg (hZnonneg ω _)] at hbnd
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsubset) ha.le).trans
      ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => hZnonneg ω _) hVi a).trans hmean)
  · have hm : P.real A ≤ 1 := by
      have h : P.real A ≤ P.real univ := measureReal_mono (subset_univ A)
      rwa [probReal_univ] at h
    exact (mul_le_mul_of_nonneg_left hm ha.le).trans (by simpa using le_of_not_ge hca)

/-- A nonnegative path dominated by a finite local-integral equation has
its usual maximal bound when its noise amplitudes are bounded by itself. -/
theorem path_maximal_of_finiteIto_domination
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {n : ℕ} {B : Fin n → Ω → Path ℝ}
    (hB : isBrownianFamily P F B) (Z : Ω → Path ℝ)
    (hZa : ∀ t, Measurable[F t] (fun ω => Z ω t)) (hZnonneg : ∀ ω t, 0 ≤ Z ω t)
    (c : ℝ) (hc : 0 ≤ c) (hZ0 : ∀ᵐ ω ∂P, Z ω 0 = c)
    (K : Fin n → Process Ω ℝ) (hKa : ∀ j, StronglyAdapted F (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hdom : ∀ᵐ ω ∂P, ∀ t, Z ω t ≤ c + ∑ j, driverIto hB j (K j) (hKa j) (hKc j) t ω)
    (hKbound : ∀ᵐ ω ∂P, ∀ j t, ‖K j t ω‖ ≤ Z ω t)
    (T : Time) {a : ℝ} (ha : 0 < a) :
    a * P.real {ω | a ≤ prefixNorm T (Z ω)} ≤ c := by
  apply path_maximal_of_finiteIto_domination_mul hB Z hZa hZnonneg c hc hZ0
    1 zero_le_one K hKa hKc hdom ?_ T ha
  simpa only [one_mul] using hKbound

/-- At every rank and every tail cutoff, the maximal discounted tail
mass has the initial-tail-mass bound. All real drift parameters and all
nonnegative starting rows are allowed. -/
theorem finiteGL_discountedTailMass_maximal (θ : ℝ) {n : ℕ} (μ : PathLaw (WPlus n))
    (x : WPlus n) (hstart : startsAt μ x)
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => x.1 i) (fun x i => glFiniteDrift θ x.1 i))
    (k : ℕ) (T : Time) {a : ℝ} (ha : 0 < a) :
    a * (μ : Measure (Path (WPlus n))).real
      {p | a ≤ prefixNorm T (glDiscountedTailMass θ k p)} ≤ glTailMass k x.val := by
  obtain ⟨Ω, mΩ, P, F, Y, B, hY, hYlaw, hYa, _, hB, hint, hSDE⟩ := hSDE
  let : MeasurableSpace Ω := mΩ
  let X : Process Ω (Fin n → ℝ) := fun t ω => (Y ω t).val
  let S : Process Ω ℝ := fun t ω => glTailMass k (X t ω)
  let b : Process Ω ℝ := fun t ω => ∑ i ∈ glTailIndices n k, glFiniteDrift θ (X t ω) i
  let K (j : Fin n) : Process Ω ℝ := glTailDiffusion k X j
  let Z : Ω → Path ℝ := fun ω => glDiscountedTailMass θ k (Y ω)
  let c := glTailMass k x.val
  have hc : 0 ≤ c := glTailMass_nonneg k x
  have hXa : StronglyAdapted F X := by
    intro t
    have hYt : Measurable[F t] (fun ω => Y ω t) := by
      rw [BorelSpace.measurable_eq (α := WPlus n)]
      exact hYa t
    exact (measurable_subtype_coe.comp hYt).stronglyMeasurable
  have hXc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => X t ω) :=
    ae_of_all _ fun ω => continuous_subtype_val.comp (Y ω).continuous
  have hSa : StronglyAdapted F S := fun t =>
    Finset.stronglyMeasurable_fun_sum _ fun i _ => (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hSc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => S t ω) :=
    hXc.mono fun _ hc => continuous_finsetSum _ fun i _ => (continuous_apply i).comp hc
  have hb : ∀ᵐ ω ∂(P : Measure Ω), ∀ s t,
      IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t := by
    filter_upwards [hint] with ω hi s t
    have hh := IntervalIntegrable.sum (glTailIndices n k) (fun i _ =>
      intervalIntegrable_timeExtension (g := fun t => glFiniteDrift θ (X t ω) i)
        (fun T : Time => hi i T) s t)
    change IntervalIntegrable (fun r => ∑ i ∈ glTailIndices n k,
      glFiniteDrift θ (X r.toNNReal ω) i) volume s t
    convert hh using 1
    funext r
    exact (Finset.sum_apply (M := fun _ : ℝ => ℝ) r (glTailIndices n k)
      (fun i => fun u => glFiniteDrift θ (X u.toNNReal ω) i)).symm
  have hKa (j : Fin n) : StronglyAdapted F (K j) := glTailDiffusion_adapted k X hXa j
  have hKc (j : Fin n) : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => K j t ω) :=
    glTailDiffusion_continuous k X hXc j
  have hSI := finiteGLTail_residual θ k Y hB hint hSDE X rfl hXa hXc
  have hdisc := discounted_scalar_residual (θ / 2) hB S b hSa hSc hb K hKa hKc hSI
  let H := fun j => expScale (-(θ / 2)) (K j)
  let hHa := fun j => expScale_adapted F (-(θ / 2)) (K j) (hKa j)
  let hHc := fun j => expScale_continuous (-(θ / 2)) (K j) (hKc j)
  have hYstart : ∀ᵐ ω ∂(P : Measure Ω), Y ω 0 = x := by
    have h : ∀ᵐ p ∂(μ : Measure (Path (WPlus n))), p 0 = x := hstart
    rw [← hYlaw] at h
    exact ae_of_ae_map hY.aemeasurable h
  have hS0 : ∀ᵐ ω ∂(P : Measure Ω), S 0 ω = c := by
    filter_upwards [hYstart] with ω hω
    change glTailMass k (Y ω 0).val = c
    rw [hω]
  have hI : ∀ ω (T : Time), (∫ r in Ioc (0 : ℝ) (T : ℝ),
      Real.exp (-(θ / 2) * r.toNNReal) *
        (b r.toNNReal ω - θ / 2 * S r.toNNReal ω)) ≤ 0 := by
    intro ω T
    exact integral_nonpos fun r => mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      (sub_nonpos.mpr (sum_glFiniteDrift_tail_le θ k (Y ω r.toNNReal)))
  have hdom : ∀ᵐ ω ∂(P : Measure Ω), ∀ t,
      Z ω t ≤ c + ∑ j, driverIto hB j (H j) (hHa j) (hHc j) t ω := by
    filter_upwards [hdisc, hS0] with ω hd h0 t
    have h := hd t
    rw [h0] at h
    change Z ω t - c = _ at h
    linarith only [h, hI ω t]
  have hZa (t : Time) : Measurable[F t] (fun ω => Z ω t) :=
    (hSa t).measurable.const_mul _
  have hZ0 : ∀ᵐ ω ∂(P : Measure Ω), Z ω 0 = c := by
    filter_upwards [hS0] with ω hω
    exact (glDiscountedTailMass_zero θ k (Y ω)).trans hω
  have hHbound : ∀ᵐ ω ∂(P : Measure Ω), ∀ j t, ‖H j t ω‖ ≤ Z ω t := by
    apply ae_of_all
    intro ω j t
    change ‖Real.exp (-(θ / 2) * (t : ℝ)) * (if k ≤ j.val then X t ω j else 0)‖ ≤ Z ω t
    by_cases hj : k ≤ j.val
    · rw [ite_eq_left hj, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) ((Y ω t).property.2 j))]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (fun i _ => (Y ω t).property.2 i) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
        (Real.exp_nonneg _)
    · simpa only [ite_eq_right hj, mul_zero, norm_zero] using
        glDiscountedTailMass_nonneg θ k (Y ω) t
  have hresult := path_maximal_of_finiteIto_domination hB Z hZa
    (fun ω t => glDiscountedTailMass_nonneg θ k (Y ω) t) c hc hZ0 H hHa hHc hdom hHbound T ha
  have hA : MeasurableSet {p : Path (WPlus n) | a ≤ prefixNorm T (glDiscountedTailMass θ k p)} :=
    measurableSet_le measurable_const
      ((continuous_prefixNorm T).comp (continuous_glDiscountedTailMass θ n k)).measurable
  rw [← hYlaw, Measure.real, Measure.map_apply hY hA]
  exact hresult

/-- Probability form of the discounted tail maximal estimate. -/
theorem finiteGL_discountedTailMass_maximal_le (θ : ℝ) {n : ℕ} (μ : PathLaw (WPlus n))
    (x : WPlus n) (hstart : startsAt μ x)
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => x.1 i) (fun x i => glFiniteDrift θ x.1 i))
    (k : ℕ) (T : Time) {a : ℝ} (ha : 0 < a) :
    (μ : Measure (Path (WPlus n))).real
      {p | a ≤ prefixNorm T (glDiscountedTailMass θ k p)} ≤ glTailMass k x.val / a := by
  apply (le_div_iff₀ ha).mpr
  simpa only [mul_comm] using finiteGL_discountedTailMass_maximal θ μ x hstart hSDE k T ha

end GLNSpde
