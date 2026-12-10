import GLNSpde.Stochastic.ContinuousMartingaleVectorItoShift

/-! Exact continuous transformed residuals and mixed compensated products
on the original filtration, obtained from the fixed-horizon Itô formula. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology Interval

namespace GLNSpde

open ISDE LaguerreGeneral.Internal

local notation "Time" => ℝ≥0

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Filtration Time mΩ} {X : Time → Ω → ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- Integrating a continuous adapted weight against a bounded density
whose primitive is adapted gives an exactly adapted weighted primitive. -/
theorem stronglyAdapted_weightedTimeIntegral
    (H A : Time → Ω → ℝ) (a : ℝ → Ω → ℝ)
    (hH : StronglyAdapted F H) (hA : StronglyAdapted F A)
    (hHc : ∀ p, Continuous (fun t => H t p))
    (hAeq : ∀ p (t : Time), A t p = ∫ r in (0 : ℝ)..(t : ℝ), a r p)
    (ha : ∀ p (t : Time), IntervalIntegrable (fun r => a r p) volume 0 (t : ℝ))
    (B : ℝ≥0) (hB : ∀ p r, 0 ≤ r → ‖a r p‖ ≤ (B : ℝ)) :
    StronglyAdapted F (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), H r.toNNReal p * a r p) := by
  intro t
  let S (n : ℕ) := martingaleDyadicIntegral A H t n t
  have hSm (n : ℕ) : StronglyMeasurable[F t] (S n) := by
    change StronglyMeasurable[F t] (martingaleDyadicIntegral A H t n t)
    rw [martingaleDyadicIntegral_at_horizon]
    apply Finset.stronglyMeasurable_fun_sum
    intro j hj
    let u (j : ℕ) := martingaleDyadicTime t n j
    have hu : Monotone u := monotone_martingaleDyadicTime t n
    have hu₁ : u (j+1) ≤ t := (hu (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans_eq
      (martingaleDyadicTime_end t n)
    have hu₀ : u j ≤ t := (hu (Nat.le_succ _)).trans hu₁
    exact ((hH (u j)).mono (F.mono hu₀)).mul
      (((hA (u (j+1))).mono (F.mono hu₁)).sub ((hA (u j)).mono (F.mono hu₀)))
  have hlim (p : Ω) : Tendsto (fun n => S n p) atTop
      (𝓝 (∫ r in (0 : ℝ)..(t : ℝ), H r.toNNReal p * a r p)) := by
    simpa only [S, martingaleDyadicIntegral_at_horizon, martingaleMeshIntegral, min_self] using
      tendsto_martingaleDyadicIntegral_weighted_primitive
      (fun r => A r p) (fun r => H r p) (fun r => a r p) (hAeq p) (ha p) (hHc p) B (hB p) t t
  have he : (fun p => limUnder atTop (fun n => S n p)) =
      (fun p => ∫ r in (0 : ℝ)..(t : ℝ), H r.toNNReal p * a r p) :=
    funext fun p => (hlim p).limUnder_eq
  change StronglyMeasurable[F t] (fun p => ∫ r in (0 : ℝ)..(t : ℝ), H r.toNNReal p * a r p)
  rw [← he]
  let : MeasurableSpace Ω := F t
  exact StronglyMeasurable.limUnder hSm

omit [Fintype ι] [DecidableEq ι] in
private theorem stronglyAdapted_covariancePrimitive (D : BoundedContinuousSemimartingale F P X) (i j : ι) :
    StronglyAdapted F (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.covariance i j r p) := by
  intro t
  have hM := ((D.noise_martingale i).stronglyMeasurable t).mul
    ((D.noise_martingale j).stronglyMeasurable t)
  have hC := (D.product_martingale i j).stronglyMeasurable t
  convert hM.sub hC using 1
  funext p
  simp only [Pi.mul_apply, Pi.sub_apply, sub_sub_cancel]

/-- The weighted Itô drift is adapted when each original drift primitive
is adapted and the vector trajectories are continuous. -/
theorem stronglyAdapted_vectorItoDrift (D : BoundedContinuousSemimartingale F P X)
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (hDa : ∀ i, StronglyAdapted F (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p))
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    StronglyAdapted F (vectorItoDrift D f) := by
  have h₁ (i : ι) := stronglyAdapted_weightedTimeIntegral
    (fun t p => vectorPartial f i (X t p))
    (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p) (D.drift i)
    (fun t => (vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXa t)) (hDa i)
    (fun p => (vectorPartial_continuous f hf i).comp (hXc p))
    (fun _ _ => rfl) (D.drift_integrable i) (D.driftBound i) (D.drift_bounded i)
  have h₂ (i j : ι) := stronglyAdapted_weightedTimeIntegral
    (fun t p => vectorSecondPartial f i j (X t p))
    (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.covariance i j r p) (D.covariance i j)
    (fun t => (vectorSecondPartial_continuous f hf i j).comp_stronglyMeasurable (hXa t))
    (stronglyAdapted_covariancePrimitive D i j)
    (fun p => (vectorSecondPartial_continuous f hf i j).comp (hXc p))
    (fun _ _ => rfl) (D.covariance_integrable i j) (D.covarianceBound i j) (D.covariance_bounded i j)
  intro t
  have hA := Finset.stronglyMeasurable_fun_sum Finset.univ (fun i _ => h₁ i t)
  have hB := Finset.stronglyMeasurable_fun_sum Finset.univ (fun i _ =>
    Finset.stronglyMeasurable_fun_sum Finset.univ (fun j _ => h₂ i j t))
  exact hA.add (stronglyMeasurable_const.mul hB)

theorem stronglyAdapted_vectorItoMixedBracket (D : BoundedContinuousSemimartingale F P X)
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (f g : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    StronglyAdapted F (vectorItoMixedBracket D f g) := by
  have hW (i j : ι) := stronglyAdapted_weightedTimeIntegral
    (fun t p => vectorPartial f i (X t p) * vectorPartial g j (X t p))
    (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.covariance i j r p) (D.covariance i j)
    (fun t => ((vectorPartial_continuous f hf i).mul
      (vectorPartial_continuous g hg j)).comp_stronglyMeasurable (hXa t)) (stronglyAdapted_covariancePrimitive D i j)
    (fun p => ((vectorPartial_continuous f hf i).mul (vectorPartial_continuous g hg j)).comp (hXc p))
    (fun _ _ => rfl) (D.covariance_integrable i j) (D.covarianceBound i j) (D.covariance_bounded i j)
  intro t
  exact Finset.stronglyMeasurable_fun_sum Finset.univ (fun i _ =>
    Finset.stronglyMeasurable_fun_sum Finset.univ (fun j _ => hW i j t))

omit [Fintype ι] [DecidableEq ι] in
/-- A pointwise state equation identifies the drift primitive as a difference
of adapted processes. -/
theorem stronglyAdapted_vectorItoDriftPrimitive_of_equation
    (D : BoundedContinuousSemimartingale F P X) (hXa : StronglyAdapted F X)
    (hEq : ∀ p t i, X t p i = X 0 p i + (D.noise i t p - D.noise i 0 p) +
      ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p) :
    ∀ i, StronglyAdapted F (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p) := by
  intro i t
  have he : (fun p => ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p) =
      fun p => (X t p i - X 0 p i) - (D.noise i t p - D.noise i 0 p) := by
    funext p
    linarith only [hEq p t i]
  change StronglyMeasurable[F t] (fun p => ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p)
  rw [he]
  have h0 : (0 : Time) ≤ t := bot_le
  have hX := (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hX0 := (continuous_apply i).comp_stronglyMeasurable ((hXa 0).mono (F.mono h0))
  have hM := (D.noise_martingale i).stronglyMeasurable t
  have hM0 := ((D.noise_martingale i).stronglyMeasurable 0).mono (F.mono h0)
  exact (hX.sub hX0).sub (hM.sub hM0)

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_weightedTimeIntegral (w : Time → ℝ) (a : ℝ → ℝ)
    (hw : Continuous w) (ha : ∀ T : Time, IntervalIntegrable a volume 0 (T : ℝ)) :
    Continuous (fun t : Time => ∫ r in (0 : ℝ)..(t : ℝ), w r.toNNReal * a r) := by
  rw [continuous_iff_continuousAt]
  intro t
  let T := t + 1
  have hLt : t < T := lt_add_of_pos_right _ zero_lt_one
  have hInt := (ha T).continuousOn_mul (hw.comp continuous_real_toNNReal).continuousOn
  have hC := intervalIntegral.continuousOn_primitive_interval' hInt left_mem_uIcc
  have hCmp : ContinuousOn (fun u : Time => ∫ r in (0 : ℝ)..(u : ℝ), w r.toNNReal * a r) (Iic T) :=
    hC.comp NNReal.continuous_coe.continuousOn (fun u hu => by
      rw [uIcc_of_le T.coe_nonneg]
      exact ⟨u.coe_nonneg, NNReal.coe_le_coe.mpr hu⟩)
  exact hCmp.continuousAt (Iic_mem_nhds hLt)

theorem continuous_vectorItoDrift (D : BoundedContinuousSemimartingale F P X)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (p : Ω)
    (hX : Continuous (fun t => X t p)) :
    Continuous (fun t => vectorItoDrift D f t p) := by
  have h₁ (i : ι) := continuous_weightedTimeIntegral (fun t => vectorPartial f i (X t p))
    (fun r => D.drift i r p) ((vectorPartial_continuous f hf i).comp hX) (D.drift_integrable i p)
  have h₂ (i j : ι) := continuous_weightedTimeIntegral (fun t => vectorSecondPartial f i j (X t p))
    (fun r => D.covariance i j r p) ((vectorSecondPartial_continuous f hf i j).comp hX)
    (D.covariance_integrable i j p)
  exact (continuous_finsetSum _ (fun i _ => h₁ i)).add (continuous_const.mul
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => h₂ i j))

theorem continuous_vectorItoResidual (D : BoundedContinuousSemimartingale F P X)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (p : Ω)
    (hX : Continuous (fun t => X t p)) :
    Continuous (fun t => vectorItoResidual D f t p) :=
  ((hf.continuous.comp hX).sub continuous_const).sub (continuous_vectorItoDrift D f hf p hX)

theorem continuous_vectorItoMixedBracket (D : BoundedContinuousSemimartingale F P X)
    (f g : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (p : Ω)
    (hX : Continuous (fun t => X t p)) :
    Continuous (fun t => vectorItoMixedBracket D f g t p) := by
  have hW (i j : ι) := continuous_weightedTimeIntegral
    (fun t => vectorPartial f i (X t p) * vectorPartial g j (X t p))
    (fun r => D.covariance i j r p)
    (((vectorPartial_continuous f hf i).mul (vectorPartial_continuous g hg j)).comp hX)
    (D.covariance_integrable i j p)
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hW i j

variable [IsProbabilityMeasure P]

/-- The literal drift-compensated smooth observation is a true
martingale, in the original filtration, at all deterministic times. -/
theorem martingale_vectorItoResidual
    (D : BoundedContinuousSemimartingale F P X)
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (hDa : ∀ i, StronglyAdapted F (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p))
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (hC₁ : ∀ i x, ‖vectorPartial f i x‖ ≤ (C₁ : ℝ))
    (hC₂ : ∀ i j x, ‖vectorSecondPartial f i j x‖ ≤ (C₂ : ℝ)) :
    Martingale (vectorItoResidual D f) F P := by
  apply martingale_vectorItoResidual_of_stronglyAdapted D hXa (ae_of_all _ hXc) f hf C₁ C₂ hC₁ hC₂
  have hd := stronglyAdapted_vectorItoDrift D hXa hXc hDa f hf
  intro t
  have ht := hf.continuous.comp_stronglyMeasurable (hXa t)
  have h0 := hf.continuous.comp_stronglyMeasurable ((hXa 0).mono (F.mono (show (0 : Time) ≤ t from bot_le)))
  exact (ht.sub h0).sub (hd t)

/-- The product of the two literal transformed martingales, compensated
by the exact integrated mixed bracket, is a true martingale at all times. -/
theorem martingale_vectorItoResidual_product_compensated
    (D : BoundedContinuousSemimartingale F P X)
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (hDa : ∀ i, StronglyAdapted F (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p))
    (f g : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (Cf₁ Cf₂ Cg₁ Cg₂ : ℝ≥0)
    (hf₁ : ∀ i x, ‖vectorPartial f i x‖ ≤ (Cf₁ : ℝ))
    (hf₂ : ∀ i j x, ‖vectorSecondPartial f i j x‖ ≤ (Cf₂ : ℝ))
    (hg₁ : ∀ i x, ‖vectorPartial g i x‖ ≤ (Cg₁ : ℝ))
    (hg₂ : ∀ i j x, ‖vectorSecondPartial g i j x‖ ≤ (Cg₂ : ℝ)) :
    Martingale (fun t p => vectorItoResidual D f t p * vectorItoResidual D g t p -
      vectorItoMixedBracket D f g t p) F P := by
  let L := vectorItoResidual D f
  let N := vectorItoResidual D g
  let Q := vectorItoMixedBracket D f g
  let R (t : Time) (p : Ω) := L t p * N t p - Q t p
  have hL : Martingale L F P :=
    martingale_vectorItoResidual D hXa hXc hDa f hf Cf₁ Cf₂ hf₁ hf₂
  have hN : Martingale N F P :=
    martingale_vectorItoResidual D hXa hXc hDa g hg Cg₁ Cg₂ hg₁ hg₂
  have hQa : StronglyAdapted F Q := stronglyAdapted_vectorItoMixedBracket D hXa hXc f g hf hg
  have hRa : StronglyAdapted F R := (hL.stronglyAdapted.mul hN.stronglyAdapted).sub hQa
  have hPair (T : Time) : ∃ R' : Time → Ω → ℝ, Martingale R' F P ∧
      ∀ t ≤ T, R' t =ᵐ[P] R t := by
    obtain ⟨L', N', Q', hL', hN', _, _, hLt, hNt, _, hQ', hR'⟩ :=
      continuous_martingale_vector_ito_C2_pair_fixedTime D hXa (ae_of_all _ hXc) f g hf hg
        Cf₁ Cf₂ Cg₁ Cg₂ hf₁ hf₂ hg₁ hg₂ T
    refine ⟨fun t p => L' t p * N' t p - Q' t p, hR', fun t ht => ?_⟩
    have hL_eq : L' t =ᵐ[P] L t :=
      (hL'.condExp_ae_eq ht).symm.trans ((condExp_congr_ae hLt).trans (hL.condExp_ae_eq ht))
    have hN_eq : N' t =ᵐ[P] N t :=
      (hN'.condExp_ae_eq ht).symm.trans ((condExp_congr_ae hNt).trans (hN.condExp_ae_eq ht))
    filter_upwards [hL_eq, hN_eq, hQ'] with p hLp hNp hQp
    simp only [R, hLp, hNp, hQp, min_eq_left ht, Q]
  have hRi (t : Time) : Integrable (R t) P := by
    obtain ⟨R', hR', hEq⟩ := hPair t
    exact (hR'.integrable t).congr (hEq t le_rfl)
  apply ISDE.Finite.martingale_of_setIntegral_eq F R hRa hRi
  intro s t hst A hA
  obtain ⟨R', hR', hEq⟩ := hPair t
  rw [← integral_congr_ae (ae_restrict_of_ae (hEq t le_rfl)),
    ← integral_congr_ae (ae_restrict_of_ae (hEq s hst))]
  exact (hR'.setIntegral_eq hst hA).symm

end GLNSpde
