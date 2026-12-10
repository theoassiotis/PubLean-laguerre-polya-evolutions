module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryReflectedScale
public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountData
public import InterlacingDiffusions.Reflection.BoundaryIntegral

/-! Finite-horizon positive-discount Dynkin for the actual fixed-wall
scale diffusion and reflecting boundary traces. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l x u C c : ℝ}
  (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

local notation "s" => scalarScalePrimitive a b c 1

/-- The literal discounted generator integral in scale coordinates. -/
def scaleDiscountGeneratorIntegral (rate : ℝ) (ψ : ℝ → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.exp (-rate * r) *
    ((1 / 2 : ℝ) * deriv (deriv ψ) (F.reflected.path r.toNNReal ω) *
      F.model.noise (F.reflected.path r.toNNReal ω)^2 - rate * ψ (F.reflected.path r.toNNReal ω))

/-- The actual reflected scale path satisfies the discounted Dynkin identity.
The Stieltjes boundary terms vanish on their actual contact sets. -/
theorem scale_discounted_dynkin_cap (hWalls : s l < s u) {rate : ℝ} (hRate : 0 < rate)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (D₁ D₂ : ℝ≥0) (hD₁ : ∀ z, ‖deriv ψ z‖ ≤ (D₁ : ℝ))
    (hD₂ : ∀ z, ‖deriv (deriv ψ) z‖ ≤ (D₂ : ℝ))
    (hLeft : deriv ψ (s l) = 0) (hRight : deriv ψ (s u) = 0) (T : ℝ≥0) :
    Integrable (fun ω => Real.exp (-rate * (T : ℝ)) * ψ (F.reflected.path T ω)) P ∧
      Integrable (F.scaleDiscountGeneratorIntegral rate ψ T) P ∧
      (∫ ω, Real.exp (-rate * (T : ℝ)) * ψ (F.reflected.path T ω) ∂P) - ψ (s x) =
        ∫ ω, F.scaleDiscountGeneratorIntegral rate ψ T ω ∂P := by
  let Y := F.reflected.path
  let K : ℝ≥0 → Ω → ℝ := fun t ω => F.model.noise (Y t ω)
  have hY := F.scale_path_regular hWalls
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    hY.mono fun _ hw => F.model.lip.continuous.comp hw.1
  have hKa : StronglyAdapted ℱ K :=
    fun t => F.model.lip.continuous.comp_stronglyMeasurable (F.reflected.adapted t)
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (F.model.D : ℝ) :=
    Eventually.of_forall fun ω t => F.model.bound (Y t ω)
  obtain ⟨N, hNa, _, hNc, _, hNI⟩ := exists_global_bounded_ito_terminal hB ℱ hBa hind
    K hKa hKc F.model.D hKb
  obtain ⟨n, hn⟩ := scalarConstantWall_clock_covers (Ω := Ω) hWalls
    (compactWallNormBound (s l) (s u)) T
  let S := F.reflected.prefix_data n
  let W (t : ℝ≥0) (ω : Ω) : ℝ := s x + N t ω + (S.lowerPush ω t - S.upperPush ω t)
  have hWa : StronglyAdapted ℱ W :=
    fun t => (stronglyMeasurable_const.add (hNa t)).add (S.regulator_adapted t)
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [hNc, S.continuous_lower, S.continuous_upper] with ω hN hL hU
    exact (continuous_const.add hN).add (hL.sub hU)
  have hN₀ : N 0 =ᵐ[P] (fun _ => 0) := by
    obtain ⟨H, hH, hNH⟩ := hNI 0
    exact hNH.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind _ H hH)
  have hW₀ : W 0 =ᵐ[P] (fun _ => s x) := by
    filter_upwards [hN₀, S.lower_zero, S.upper_zero] with ω hN hL hU
    simp only [W, hN, hL, hU, add_zero, sub_self]
  have hAgree : ∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω = Y t ω :=
    (F.reflected.path_agreement n).mono fun ω hω t ht => hω t (ht.trans (hn ω))
  have hlocal := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind S.noise
    S.noise_adapted S.noise_continuous K hKa hKc F.model.D hKb N hNc hNI
  have hWP : ∀ᵐ ω ∂P, ∀ t ≤ T, W t ω = Y t ω := by
    filter_upwards [S.integral_equation, S.noise_prefix, S.drift_prefix, hAgree, hlocal] with
      ω hEquation hNoise hDrift hEq hLoc t ht
    have hK (r : ℝ≥0) (hr : r ≤ T) : S.noise r ω = K r ω := by
      change S.noise r ω = F.model.noise (Y r ω)
      rw [hNoise r (hr.trans (hn ω)), hEq r hr]
    have hD : (∫ r in Ioc (0 : ℝ) (t : ℝ), S.drift r.toNNReal ω) = 0 := by
      refine Eq.trans ?_ (integral_zero (μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))) ℝ ℝ)
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      exact hDrift r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (ht.trans (hn ω)))
    have he := hEquation t (ht.trans (hn ω))
    have hY₀ : Y 0 ω = s x := F.reflected.initial ω
    rw [hD, hEq t ht, hEq 0 bot_le, hY₀, hLoc T hK t ht] at he
    dsimp only [W]
    linarith only [he]
  let V := scalarVectorPath W
  let KV := scalarVectorPath K
  let Z : ℝ≥0 → Ω → Unit → ℝ := fun _ _ _ => 0
  let jL : Unit → Ω → StieltjesFunction ℝ≥0 := fun _ => S.lowerPush
  let jU : Unit → Ω → StieltjesFunction ℝ≥0 := fun _ => S.upperPush
  have hVI (i : Unit) (t : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun r ω => KV r ω i) t ∧
      (fun ω => V t ω i - V 0 ω i - (∫ r in Ioc (0 : ℝ) (t : ℝ), Z r.toNNReal ω i) -
        (jL i ω t - jU i ω t)) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
    obtain ⟨H, hH, hNH⟩ := hNI t
    refine ⟨H, hH, ?_⟩
    filter_upwards [hW₀, hNH] with ω hw hn'
    change W t ω - W 0 ω - (∫ _ in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ)) -
      (S.lowerPush ω t - S.upperPush ω t) = _
    rw [hw, integral_zero, ← hn']
    simp only [W]
    ring
  let J := discountedScalarJets rate ψ hψ
  have hE (t : ℝ≥0) : Real.exp (-rate * (t : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hRate.le) t.coe_nonneg)
  have hD₁' : ∀ᵐ ω ∂P, ∀ t i, ‖c12LinearWeight J V i t ω‖ ≤ (D₁ : ℝ) := by
    apply Eventually.of_forall
    intro ω t i
    cases i
    change ‖J.partial () (t : ℝ) (V t ω)‖ ≤ (D₁ : ℝ)
    rw [discountedScalarJets_partial, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hE t)).trans (hD₁ _)
  have hD₂' : ∀ᵐ ω ∂P, ∀ t i j, ‖c12QuadraticWeight J V i j t ω‖ ≤ (D₂ : ℝ) := by
    apply Eventually.of_forall
    intro ω t i j
    cases i
    cases j
    change ‖J.secondPartial () () (t : ℝ) (V t ω)‖ ≤ (D₂ : ℝ)
    rw [discountedScalarJets_secondPartial, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hE t)).trans (hD₂ _)
  obtain ⟨M, hM, hIto⟩ := timeDependent_ito_C12_bounded_finiteVariation_continuous
    (fun _ : Unit => B) (fun _ => hB) ℱ (fun _ => hBa) (fun _ => hind)
    (fun i j hij => False.elim (hij (Subsingleton.elim _ _)))
    (fun i j hij => False.elim (hij (Subsingleton.elim _ _)))
    V Z KV (scalarVectorPath_adapted ℱ W hWa) (hWc.mono fun _ hw => continuous_pi fun _ => hw)
    (fun _ => Eventually.of_forall fun _ _ _ => intervalIntegrable_const)
    (fun _ => hKa) (fun _ => hKc) (fun _ => F.model.D) (fun _ => hKb)
    jL jU (fun _ => S.continuous_lower) (fun _ => S.continuous_upper) hVI
    (discountedScalarTest rate ψ) J D₁ D₂ hD₁' hD₂'
  have hMean : (∫ ω, M () T ω ∂P) = 0 :=
    ito_terminal_characterization_zero_mean hB.toIsPreBrownianReal ℱ hBa hind
      (fun t ω => c12LinearWeight J V () t ω * KV t ω ()) (M ())
      (hM ()).2.1 (hM ()).2.2.2.2 T
  have hFormula : ∀ᵐ ω ∂P, Real.exp (-rate * (T : ℝ)) * ψ (Y T ω) - ψ (s x) =
      M () T ω + F.scaleDiscountGeneratorIntegral rate ψ T ω := by
    filter_upwards [hIto, hW₀, hWP, hY, S.lower_contact, S.upper_contact, hAgree] with
      ω hItoω hw₀ hw hy hLc hUc hSy
    have hL : (∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J V () t ω ∂(S.lowerPush ω).measure) = 0 := by
      refine Eq.trans ?_ (integral_zero (μ := (S.lowerPush ω).measure.restrict
        (Icc (0 : ℝ≥0) T)) ℝ≥0 ℝ)
      apply integral_congr_ae
      have hRestr := ae_restrict_of_ae_restrict_of_subset
        (show Icc (0 : ℝ≥0) T ⊆ Iic _ from fun _ hz => hz.2.trans (hn ω)) hLc
      filter_upwards [hRestr, ae_restrict_mem measurableSet_Icc] with t hc ht
      change J.partial () (t : ℝ) (V t ω) = 0
      rw [discountedScalarJets_partial]
      change Real.exp (-rate * (t : ℝ)) * deriv ψ (W t ω) = 0
      change S.path t ω = s l at hc
      rw [hw t ht.2, ← hSy t ht.2, hc, hLeft, mul_zero]
    have hU : (∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J V () t ω ∂(S.upperPush ω).measure) = 0 := by
      refine Eq.trans ?_ (integral_zero (μ := (S.upperPush ω).measure.restrict
        (Icc (0 : ℝ≥0) T)) ℝ≥0 ℝ)
      apply integral_congr_ae
      have hRestr := ae_restrict_of_ae_restrict_of_subset
        (show Icc (0 : ℝ≥0) T ⊆ Iic _ from fun _ hz => hz.2.trans (hn ω)) hUc
      filter_upwards [hRestr, ae_restrict_mem measurableSet_Icc] with t hc ht
      change J.partial () (t : ℝ) (V t ω) = 0
      rw [discountedScalarJets_partial]
      change Real.exp (-rate * (t : ℝ)) * deriv ψ (W t ω) = 0
      change S.path t ω = s u at hc
      rw [hw t ht.2, ← hSy t ht.2, hc, hRight, mul_zero]
    let g₀ (r : ℝ) := (-rate) * Real.exp (-rate * r) * ψ (Y r.toNNReal ω)
    let g₂ (r : ℝ) := Real.exp (-rate * r) * deriv (deriv ψ) (Y r.toNNReal ω) *
      K r.toNNReal ω ^ 2
    have hi₀ : IntegrableOn g₀ (Ioc 0 (T : ℝ)) := by
      have h : Continuous g₀ :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          ((hψ.continuous.comp hy.1).comp continuous_real_toNNReal)
      exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hψ₂ : Continuous (deriv (deriv ψ)) :=
      ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) ψ from hψ)).2.2).continuous_deriv (by norm_num)
    have hi₂ : IntegrableOn g₂ (Ioc 0 (T : ℝ)) := by
      have h : Continuous g₂ :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((hψ₂.comp hy.1).comp continuous_real_toNNReal)).mul
          (((F.model.lip.continuous.comp hy.1).comp continuous_real_toNNReal).pow 2)
      exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have ht₀ : (∫ r in Ioc 0 (T : ℝ), c12TimeWeight J V r.toNNReal ω) =
        ∫ r in Ioc 0 (T : ℝ), g₀ r := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      change (-rate) * Real.exp (-rate * (r.toNNReal : ℝ)) * ψ (W r.toNNReal ω) = g₀ r
      rw [Real.coe_toNNReal _ hr.1.le, hw _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
    have ht₂ : (∫ r in Ioc 0 (T : ℝ),
        c12QuadraticWeight J V () () r.toNNReal ω * KV r.toNNReal ω () ^ 2) =
        ∫ r in Ioc 0 (T : ℝ), g₂ r := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      change J.secondPartial () () (r.toNNReal : ℝ) (V r.toNNReal ω) * KV r.toNNReal ω () ^ 2 =
        g₂ r
      rw [discountedScalarJets_secondPartial, Real.coe_toNNReal _ hr.1.le]
      change Real.exp (-rate * r) * deriv (deriv ψ) (W r.toNNReal ω) * K r.toNNReal ω ^ 2 = g₂ r
      rw [hw _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
    have hGen : F.scaleDiscountGeneratorIntegral rate ψ T ω =
        (∫ r in Ioc 0 (T : ℝ), g₀ r) + (1 / 2 : ℝ) * ∫ r in Ioc 0 (T : ℝ), g₂ r := by
      rw [← integral_const_mul, ← integral_add hi₀ (hi₂.const_mul _)]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      change Real.exp (-rate * r) *
        ((1 / 2 : ℝ) * deriv (deriv ψ) (Y r.toNNReal ω) * K r.toNNReal ω ^ 2 -
          rate * ψ (Y r.toNNReal ω)) = g₀ r + (1 / 2 : ℝ) * g₂ r
      dsimp only [g₀, g₂]
      ring
    have hi := hItoω T
    simp only [Fintype.sum_unique, Z, mul_zero, integral_zero, add_zero] at hi
    change Real.exp (-rate * (T : ℝ)) * ψ (W T ω) -
      Real.exp (-rate * ((0 : ℝ≥0) : ℝ)) * ψ (W 0 ω) =
        M () T ω + (∫ r in Ioc 0 (T : ℝ), c12TimeWeight J V r.toNNReal ω) +
          ((∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J V () t ω ∂(S.lowerPush ω).measure) -
            (∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J V () t ω ∂(S.upperPush ω).measure)) +
          (1 / 2 : ℝ) * ∫ r in Ioc 0 (T : ℝ),
            c12QuadraticWeight J V () () r.toNNReal ω * KV r.toNNReal ω () ^ 2 at hi
    rw [hw T le_rfl, hw₀, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul,
      hL, hU, sub_self, add_zero, ht₀, ht₂] at hi
    linarith only [hi, hGen]
  have hTermI : Integrable (fun ω => Real.exp (-rate * (T : ℝ)) * ψ (Y T ω)) P := by
    obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (s l) (s u))).exists_bound_of_continuousOn
      hψ.continuous.continuousOn
    apply (integrable_const (Real.exp (-rate * (T : ℝ)) * D)).mono'
    · exact ((hψ.continuous.measurable.comp (((F.reflected.adapted T).mono (ℱ.le T)).measurable)).const_mul
        (Real.exp (-rate * (T : ℝ)))).aestronglyMeasurable
    · filter_upwards [hY] with ω hh
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hD _ (hh.2 T)) (Real.exp_nonneg _)
  have hGenEq : F.scaleDiscountGeneratorIntegral rate ψ T =ᵐ[P]
      fun ω => Real.exp (-rate * (T : ℝ)) * ψ (Y T ω) - ψ (s x) - M () T ω := by
    filter_upwards [hFormula] with ω hω
    linarith only [hω]
  have hMi : Integrable (M () T) P := (hM ()).2.1.integrable T
  have hi := (hTermI.sub (integrable_const (ψ (s x)))).sub hMi
  refine ⟨hTermI, hi.congr hGenEq.symm, ?_⟩
  have hsub := integral_sub (hTermI.sub (integrable_const (ψ (s x)))) hMi
  have hsub₂ := integral_sub hTermI (integrable_const (ψ (s x)))
  simp only [Pi.sub_apply] at hsub hsub₂
  rw [integral_congr_ae hGenEq, hsub, hsub₂, hMean]
  simp
  rfl

end InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily
