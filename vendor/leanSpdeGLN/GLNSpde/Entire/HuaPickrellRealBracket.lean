import GLNSpde.Entire.HPLimitSPDE
import GLNSpde.Entire.ContourDerivativeMartingale
import GLNSpde.Stochastic.ComplexCompensator
import ISDE.Probability.GoodHittingLevels

/-! The bilinear complex bracket of the Hua–Pickrell SPDE determines
its real covariance matrix because signed Laguerre–Pólya paths have real
conjugation symmetry. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate NNReal Topology

namespace GLNSpde

open Draft LaguerreGeneral.Internal
open MatrixBougerol.CharacteristicIncrementLaw

private theorem canonicalFactor_conj (a : ℝ) (z : ℂ) :
    canonicalFactor a (conj z) = conj (canonicalFactor a z) := by
  simp only [canonicalFactor, map_mul, map_sub, map_one, Complex.conj_ofReal, ← Complex.exp_conj]

private theorem signedProduct_conj (c : ℝ) (v : Upsilon) (z : ℂ) :
    signedProduct c v (conj z) = conj (signedProduct c v z) := by
  have hconj : Topology.IsClosedEmbedding (starRingEnd ℂ) :=
    Complex.conjCLE.toHomeomorph.isClosedEmbedding
  have hprod (a : ℕ → ℝ) :
      (∏' i, canonicalFactor (a i) (conj z)) = conj (∏' i, canonicalFactor (a i) z) := by
    rw [hconj.map_tprod (fun i => canonicalFactor (a i) z)]
    exact tprod_congr fun i => canonicalFactor_conj (a i) z
  simp only [signedProduct, map_mul, ← Complex.exp_conj, map_sub, map_neg,
    Complex.conj_ofReal, map_pow, hprod]

/-- The canonical product of every signed LP function commutes with
complex conjugation. -/
theorem signedLP_eval_conj {c : ℝ} (f : LP c) (z : ℂ) :
    f.1.1 (conj z) = conj (f.1.1 z) := by
  obtain ⟨v, hv⟩ := f.property
  rw [hv, hv]
  exact signedProduct_conj c v z

private theorem deriv_conj_of_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    deriv f (conj z) = conj (deriv f z) := by
  have hC : Tendsto (starRingEnd ℂ) (𝓝[≠] conj z) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hT : Tendsto (starRingEnd ℂ) (𝓝[≠] conj z) (𝓝 (conj (conj z))) :=
        (Complex.continuous_conj.continuousAt (x := conj z)).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [Complex.conj_conj] using hT
    · filter_upwards [self_mem_nhdsWithin] with w hw
      change conj w ≠ z
      intro he
      apply hw
      exact mem_singleton_iff.mpr
        (by simpa only [Complex.conj_conj] using congrArg (starRingEnd ℂ) he)
  apply HasDerivAt.deriv
  rw [hasDerivAt_iff_tendsto_slope]
  have hT : Tendsto (fun w => conj (slope f z (conj w))) (𝓝[≠] conj z)
      (𝓝 (conj (deriv f z))) :=
    Complex.continuous_conj.continuousAt.tendsto.comp ((hf z).hasDerivAt.tendsto_slope.comp hC)
  convert hT using 1
  ext w
  simp only [slope_def_field, h w, h z, map_div₀, map_sub, Complex.conj_conj]

/-- Both spectral derivatives used in the drift retain real symmetry. -/
theorem signedLP_deriv_conj {c : ℝ} (f : LP c) (z : ℂ) :
    deriv f.1.1 (conj z) = conj (deriv f.1.1 z) :=
  deriv_conj_of_conj f.1.2 (signedLP_eval_conj f) z

theorem signedLP_deriv₂_conj {c : ℝ} (f : LP c) (z : ℂ) :
    deriv₂ f.1.1 (conj z) = conj (deriv₂ f.1.1 z) :=
  deriv_conj_of_conj (differentiable_deriv_entire f.1) (signedLP_deriv_conj f) z

theorem hpDrift_signedLP_conj {c : ℝ} (s : ℂ) (f : LP c) (z : ℂ) :
    hpDrift s f.1.1 (conj z) = conj (hpDrift s f.1.1 z) := by
  simp only [hpDrift, map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat,
    Complex.conj_ofReal, signedLP_eval_conj, signedLP_deriv_conj, signedLP_deriv₂_conj]

/-- The canonical residual is real-symmetric for every sample, spectral
point and time. -/
theorem hpResidualPath_eval_conj (s : ℂ) (p : Path (LP (1/2))) (t : Time) (z : ℂ) :
    (hpResidualPath s p t).1 (conj z) = conj ((hpResidualPath s p t).1 z) := by
  simp only [hpResidualPath_eval, signedLP_eval_conj, map_sub]
  congr 1
  unfold timeIntegral
  rw [← intervalIntegral.intervalIntegral_conj]
  exact intervalIntegral.integral_congr fun r _ => hpDrift_signedLP_conj s (p r.toNNReal) z

/-- In the exact SPDE predicate the supplied noise path agrees with the
canonical residual on a single event for every time and spectral point. -/
theorem ae_hpSPDENoise_eq_residual {s : ℂ} {μ : PathLaw (LP (1/2))}
    {M : Path (LP (1/2)) → Path Entire}
    (h : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M) :
    ∀ᵐ p ∂(μ : Measure (Path (LP (1/2)))), ∀ t z,
      (M p t).1 z = (hpResidualPath s p t).1 z := by
  filter_upwards [h.2.1] with p hp t z
  rw [hpResidualPath_eval, hp t z]
  ring

theorem ae_hpSPDENoise_eval_conj {s : ℂ} {μ : PathLaw (LP (1/2))}
    {M : Path (LP (1/2)) → Path Entire}
    (h : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M) :
    ∀ᵐ p ∂(μ : Measure (Path (LP (1/2)))), ∀ t z, (M p t).1 (conj z) = conj ((M p t).1 z) := by
  filter_upwards [ae_hpSPDENoise_eq_residual h] with p hp t z
  rw [hp t z, hp t (conj z), hpResidualPath_eval_conj]

/-- The original SPDE local-martingale assertions transferred to the
canonical, exactly adapted noise and compensated product. -/
theorem hpResidual_localMartingales_of_isSPDEMartingale {s : ℂ} {μ : PathLaw (LP (1/2))}
    {M : Path (LP (1/2)) → Path Entire}
    (h : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M) :
    (∀ z, isComplexLocalMartingale (μ : Measure (Path (LP (1/2)))) pathFiltration
      (fun t p => (hpResidualPath s p t).1 z)) ∧
    ∀ z w, isComplexLocalMartingale (μ : Measure (Path (LP (1/2)))) pathFiltration
      (hpCompensatedBracket s z w) := by
  constructor
  · intro z
    exact hp_isComplexLocalMartingale_congr (h.2.2.1 z) (measurable_hpResidual_eval s z)
      (continuous_hpResidual_path s z)
      ((ae_hpSPDENoise_eq_residual h).mono fun _ hp t => hp t z)
  · intro z w
    apply hp_isComplexLocalMartingale_congr (h.2.2.2 z w) (measurable_hpCompensatedBracket s z w)
      (continuous_hpCompensatedBracket_path s z w)
    filter_upwards [ae_hpSPDENoise_eq_residual h] with p hp t
    rw [hpCompensatedBracket_eval, hp t z, hp t w]
    norm_num

private def hpBracketExtractor (i j : Bool) : (ℂ × ℂ) →L[ℝ] ℝ :=
  let L := complexProjection (xor i j)
  let u := L.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let v := L.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  (1 / 2 : ℝ) • (if j then (if i then v - u else u - v) else u + v)

private theorem hpBracketExtractor_product (i j : Bool) (u v : ℂ) :
    hpBracketExtractor i j (u * v, u * conj v) =
      complexProjection i u * complexProjection j v := by
  cases i <;> cases j <;>
    simp [hpBracketExtractor, complexProjection, Complex.mul_re, Complex.mul_im] <;> ring

private theorem martingale_hpBracketExtractor {Ω : Type} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m}
    {X Y : Process Ω ℂ} (hX : Martingale X F P) (hY : Martingale Y F P)
    (i j : Bool) :
    Martingale (fun t p => hpBracketExtractor i j (X t p, Y t p)) F P := by
  let L := complexProjection (xor i j)
  have h₁ := martingale_continuousLinearMap F _ hX L
  have h₂ := martingale_continuousLinearMap F _ hY L
  cases i <;> cases j
  · exact (h₁.add h₂).smul (1 / 2)
  · exact (h₁.sub h₂).smul (1 / 2)
  · exact (h₁.add h₂).smul (1 / 2)
  · exact (h₂.sub h₁).smul (1 / 2)

private def hpComplexBracketDensity (z w : ℂ) (f : LP (1/2)) : ℂ :=
  2 * covariationDensity f.1.1 z w

private theorem continuous_hpComplexBracketDensity (z w : ℂ) :
    Continuous (hpComplexBracketDensity z w) := by
  have he : (fun f : LP (1/2) => hpAugBracketValue z w (0, f)) =
      hpComplexBracketDensity z w := funext (hpAugBracketValue_zero z w)
  rw [← he]
  exact (continuous_hpAugBracketValue z w).comp (continuous_const.prodMk continuous_id)

/-- Real covariance densities from the bilinear spectral bracket. False
selects the real component, true the imaginary component. The two complex
entries are evaluated at (z,w) and (z,conj w). -/
def huaPickrellRealCovariationDensity (i j : Bool) (z w : ℂ) (f : LP (1/2)) : ℝ :=
  hpBracketExtractor i j (hpComplexBracketDensity z w f, hpComplexBracketDensity z (conj w) f)

/-- The ordinary real covariance matrix obtained by polarization, with
the scale two inherited from the exact Hua–Pickrell SPDE. -/
theorem huaPickrellRealCovariationDensity_cases (i j : Bool) (z w : ℂ) (f : LP (1/2)) :
    huaPickrellRealCovariationDensity i j z w f =
      let U := 2 * covariationDensity f.1.1 z w
      let V := 2 * covariationDensity f.1.1 z (conj w)
      match i, j with
      | false, false => (U.re + V.re) / 2
      | false, true => (U.im - V.im) / 2
      | true, false => (U.im + V.im) / 2
      | true, true => (V.re - U.re) / 2 := by
  cases i <;> cases j <;>
    simp [huaPickrellRealCovariationDensity, hpComplexBracketDensity, hpBracketExtractor,
      complexProjection, div_eq_mul_inv] <;> ring

theorem continuous_huaPickrellRealCovariationDensity (i j : Bool) (z w : ℂ) :
    Continuous (huaPickrellRealCovariationDensity i j z w) :=
  (hpBracketExtractor i j).continuous.comp ((continuous_hpComplexBracketDensity z w).prodMk
    (continuous_hpComplexBracketDensity z (conj w)))

/-- Exact real covariance compensator on the canonical signed entire path. -/
def huaPickrellRealCompensatedBracket (s : ℂ) (i j : Bool) (z w : ℂ)
    (t : Time) (p : Path (LP (1/2))) : ℝ :=
  complexProjection i ((hpResidualPath s p t).1 z) *
    complexProjection j ((hpResidualPath s p t).1 w) -
      timeIntegral (fun u => huaPickrellRealCovariationDensity i j z w (p u)) t

private theorem huaPickrellRealCompensatedBracket_eq (s : ℂ) (i j : Bool) (z w : ℂ)
    (t : Time) (p : Path (LP (1/2))) :
    huaPickrellRealCompensatedBracket s i j z w t p =
      hpBracketExtractor i j (hpCompensatedBracket s z w t p,
        hpCompensatedBracket s z (conj w) t p) := by
  let A (u : Time) : ℂ := hpComplexBracketDensity z w (p u)
  let B (u : Time) : ℂ := hpComplexBracketDensity z (conj w) (p u)
  let L := hpBracketExtractor i j
  have hA : Continuous A := (continuous_hpComplexBracketDensity z w).comp p.continuous
  have hB : Continuous B := (continuous_hpComplexBracketDensity z (conj w)).comp p.continuous
  have hAB : IntervalIntegrable (fun r : ℝ => (A r.toNNReal, B r.toNNReal))
      volume 0 (t : ℝ) :=
    ((hA.prodMk hB).comp continuous_real_toNNReal).intervalIntegrable _ _
  have hInt : timeIntegral (fun u => (A u, B u)) t = (timeIntegral A t, timeIntegral B t) := by
    apply Prod.ext
    · exact ((ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hAB).symm
    · exact ((ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hAB).symm
  have hL : timeIntegral (fun u => L (A u, B u)) t = L (timeIntegral A t, timeIntegral B t) :=
    (L.intervalIntegral_comp_comm hAB).trans (congrArg L hInt)
  rw [huaPickrellRealCompensatedBracket, hpCompensatedBracket_eval, hpCompensatedBracket_eval,
    hpResidualPath_eval_conj]
  change _ - timeIntegral (fun u => L (A u, B u)) t =
    L ((_ * _ - timeIntegral A t), (_ * _ - timeIntegral B t))
  have hProd := hpBracketExtractor_product i j ((hpResidualPath s p t).1 z)
    ((hpResidualPath s p t).1 w)
  rw [hL, ← hProd]
  exact (L.map_sub _ _).symm

/-- Canonical simultaneous stopping clocks for a pair of continuous,
adapted zero-starting complex processes. They exhaust every compact
time prefix and bound both processes through the first contact. -/
private theorem exists_common_complex_localizers {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration Time (inferInstance : MeasurableSpace Ω)) (X Y : Process Ω ℂ)
    (hXa : StronglyAdapted F X) (hYa : StronglyAdapted F Y)
    (hXc : ∀ p, Continuous (fun t => X t p)) (hYc : ∀ p, Continuous (fun t => Y t p))
    (hX0 : ∀ p, X 0 p = 0) (hY0 : ∀ p, Y 0 p = 0) :
    ∃ τ : ℕ → Ω → WithTop Time, (∀ n, IsStoppingTime F (τ n)) ∧
      (∀ p, Monotone (fun n => τ n p) ∧
        ∀ k : ℕ, ∀ᶠ n in atTop, ((k : Time) : WithTop Time) ≤ τ n p) ∧
      ∀ n p (t : Time), (t : WithTop Time) ≤ τ n p → ‖X t p‖ ≤ (n : ℝ) + 1 ∧ ‖Y t p‖ ≤ (n : ℝ) + 1 := by
  let W (p : Ω) : Path ℝ := ⟨fun t => max ‖X t p‖ ‖Y t p‖, (hXc p).norm.max (hYc p).norm⟩
  let τ (n : ℕ) (p : Ω) : WithTop Time :=
    (ISDE.cappedUpwardHitTime (n : Time) ((n : ℝ) + 1) (W p) : WithTop Time)
  have hWa : StronglyAdapted F (fun t p => W p t) := by
    intro t
    let : MeasurableSpace Ω := F t
    exact ((hXa t).norm.measurable.max (hYa t).norm.measurable).stronglyMeasurable
  refine ⟨τ, fun n => ISDE.isStoppingTime_cappedUpwardHitTime F W hWa _ _, ?_, ?_⟩
  · intro p
    constructor
    · intro n m hnm
      simp only [τ, WithTop.coe_le_coe]
      have hTime : (n : Time) ≤ (m : Time) := by exact_mod_cast hnm
      have hLevel : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
      exact (ISDE.monotone_cappedUpwardHitTime _ _ hLevel).trans
        (boundedClosedExitTime_mono _ _ _ hTime _)
    · intro k
      have hNE : (Icc (0 : Time) (k : Time)).Nonempty := ⟨0, le_rfl, bot_le⟩
      obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn hNE (W p).continuous.continuousOn
      obtain ⟨N, hN⟩ := exists_nat_gt (W p u)
      filter_upwards [eventually_ge_atTop (max k N)] with n hn
      have hk : k ≤ n := (le_max_left _ _).trans hn
      have hNn : N ≤ n := (le_max_right _ _).trans hn
      have hCap : (k : Time) ≤ (n : Time) := by exact_mod_cast hk
      have hLevel : W p u < (n : ℝ) + 1 := hN.trans_le
        (by exact_mod_cast hNn.trans (Nat.le_succ n))
      simp only [τ, WithTop.coe_le_coe]
      by_contra! h
      have hHit := ISDE.level_le_at_cappedUpwardHitTime _ _ _ (h.trans_le hCap)
      have hLe := (isMaxOn_iff.mp hu) _ ⟨bot_le, h.le⟩
      exact hLevel.not_ge (hHit.trans hLe)
  · intro n p t ht
    let q (t : Time) (p : Ω) := (n : ℝ) + 1 - W p t
    have hq : Continuous (fun t => q t p) := continuous_const.sub (W p).continuous
    have hq0 : 0 ≤ q 0 p := by dsimp [q, W]; rw [hX0 p, hY0 p]; simp only [norm_zero, max_self, sub_zero]; positivity
    have ht' : t ≤ boundedClosedExitTime q (n : Time) p := WithTop.coe_le_coe.mp ht
    have hb := sub_nonneg.mp (boundedClosedExitTime_nonneg_through q _ p hq hq0 t ht')
    exact ⟨(le_max_left _ _).trans hb, (le_max_right _ _).trans hb⟩

/-- All four real covariation identities, on the raw filtration, for any
continuous entire martingale satisfying the exact Hua–Pickrell SPDE
predicate. One localizing sequence controls both complex compensators. -/
theorem isLocalMartingale_huaPickrellRealCompensatedBracket {s : ℂ}
    {μ : PathLaw (LP (1/2))} {M : Path (LP (1/2)) → Path Entire}
    (h : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M) (i j : Bool) (z w : ℂ) :
    isLocalMartingale (μ : Measure (Path (LP (1/2)))) pathFiltration
      (huaPickrellRealCompensatedBracket s i j z w) := by
  let P : Measure (Path (LP (1/2))) := μ
  let X := hpCompensatedBracket s z w
  let Y := hpCompensatedBracket s z (conj w)
  have hXa : StronglyAdapted pathFiltration X :=
    fun t => (measurable_hpCompensatedBracket s z w t).stronglyMeasurable
  have hYa : StronglyAdapted pathFiltration Y :=
    fun t => (measurable_hpCompensatedBracket s z (conj w) t).stronglyMeasurable
  have hXc := continuous_hpCompensatedBracket_path s z w
  have hYc := continuous_hpCompensatedBracket_path s z (conj w)
  have h0 (z w : ℂ) (p : Path (LP (1/2))) : hpCompensatedBracket s z w 0 p = 0 := by
    simp [hpCompensatedBracket_eval, hpResidualPath_eval, timeIntegral]
  obtain ⟨τ, hτ, hEx, hB⟩ := exists_common_complex_localizers pathFiltration X Y hXa hYa
    hXc hYc (h0 z w) (h0 z (conj w))
  refine ⟨τ, hτ, ae_of_all _ hEx, fun n => ?_⟩
  have hLoc := (hpResidual_localMartingales_of_isSPDEMartingale h).2
  have hX : Martingale (stoppedProcess X (τ n)) pathFiltration P :=
    martingale_stoppedComplexLocal_of_ae_uniformBound hXa hXc (hLoc z w) (hτ n) _
      (ae_of_all _ fun p t ht => (hB n p t ht).1)
  have hY : Martingale (stoppedProcess Y (τ n)) pathFiltration P :=
    martingale_stoppedComplexLocal_of_ae_uniformBound hYa hYc (hLoc z (conj w)) (hτ n) _
      (ae_of_all _ fun p t ht => (hB n p t ht).2)
  have hEq : stoppedProcess (huaPickrellRealCompensatedBracket s i j z w) (τ n) =
      fun t p => hpBracketExtractor i j (stoppedProcess X (τ n) t p, stoppedProcess Y (τ n) t p) := by
    funext t p
    exact huaPickrellRealCompensatedBracket_eq s i j z w _ p
  rw [hEq]
  exact martingale_hpBracketExtractor hX hY i j

/-- Either exact real coordinate of the canonical residual is a local
martingale in the canonical path filtration. -/
theorem isLocalMartingale_hpResidualCoordinate {s : ℂ} {μ : PathLaw (LP (1/2))}
    {M : Path (LP (1/2)) → Path Entire}
    (h : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M) (i : Bool) (z : ℂ) :
    isLocalMartingale (μ : Measure (Path (LP (1/2)))) pathFiltration
      (fun t p => complexProjection i ((hpResidualPath s p t).1 z)) := by
  have hLoc := (hpResidual_localMartingales_of_isSPDEMartingale h).1 z
  cases i
  · exact hLoc.1
  · exact hLoc.2

end GLNSpde
