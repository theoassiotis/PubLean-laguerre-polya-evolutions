import GLNSpde.Stochastic.ContinuousMartingaleItoMesh
import GLNSpde.Stochastic.BoundedSquareCompensator
import LaguerreEvolution.Internal.VectorItoDerivatives

/-! Fixed-time finite-vector Itô from bounded coordinate martingales and
their absolutely continuous compensated-product identities. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology Interval

namespace GLNSpde

open ISDE LaguerreGeneral.Internal

local notation "Time" => ℝ≥0

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Filtration Time mΩ}

/-- Bounded continuous martingale characteristics on the given
probability space. Bracket and drift densities may jump at a stop. -/
structure BoundedContinuousSemimartingale (F : Filtration Time mΩ) (P : Measure Ω)
    (X : Time → Ω → ι → ℝ) where
  noise : ι → Time → Ω → ℝ
  drift : ι → ℝ → Ω → ℝ
  covariance : ι → ι → ℝ → Ω → ℝ
  noiseBound : ι → ℝ≥0
  driftBound : ι → ℝ≥0
  covarianceBound : ι → ι → ℝ≥0
  noise_martingale : ∀ i, Martingale (noise i) F P
  noise_continuous : ∀ i, ∀ᵐ p ∂P, Continuous (fun t => noise i t p)
  noise_bounded : ∀ i t p, ‖noise i t p‖ ≤ (noiseBound i : ℝ)
  drift_integrable : ∀ i p (t : Time), IntervalIntegrable (fun r => drift i r p) volume 0 (t : ℝ)
  drift_bounded : ∀ i p r, 0 ≤ r → ‖drift i r p‖ ≤ (driftBound i : ℝ)
  covariance_integrable : ∀ i j p (t : Time),
    IntervalIntegrable (fun r => covariance i j r p) volume 0 (t : ℝ)
  covariance_bounded : ∀ i j p r, 0 ≤ r → ‖covariance i j r p‖ ≤ (covarianceBound i j : ℝ)
  product_martingale : ∀ i j, Martingale (fun t p => noise i t p * noise j t p -
      ∫ r in (0 : ℝ)..(t : ℝ), covariance i j r p) F P
  equation : ∀ᵐ p ∂P, ∀ t i, X t p i = X 0 p i + (noise i t p - noise i 0 p) +
    ∫ r in (0 : ℝ)..(t : ℝ), drift i r p

variable {X : Time → Ω → ι → ℝ}

omit [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] in
theorem intervalIntegral_primitive_sub {a : ℝ → ℝ}
    (ha : ∀ t : Time, IntervalIntegrable a volume 0 (t : ℝ)) (s t : Time) :
    (∫ r in (0 : ℝ)..(t : ℝ), a r) - (∫ r in (0 : ℝ)..(s : ℝ), a r) =
      ∫ r in (s : ℝ)..(t : ℝ), a r := by
  have he := intervalIntegral.integral_add_adjacent_intervals (ha s) ((ha s).symm.trans (ha t))
  linarith only [he]

omit [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] in
theorem intervalIntegral_norm_primitive_sub_le {a : ℝ → ℝ}
    (ha : ∀ t : Time, IntervalIntegrable a volume 0 (t : ℝ)) (D : ℝ≥0)
    (hD : ∀ r ≥ 0, ‖a r‖ ≤ (D : ℝ)) {s t : Time} (hst : s ≤ t) :
    ‖(∫ r in (0 : ℝ)..(t : ℝ), a r) - (∫ r in (0 : ℝ)..(s : ℝ), a r)‖ ≤
      (D : ℝ) * ((t : ℝ) - (s : ℝ)) := by
  rw [intervalIntegral_primitive_sub ha s t]
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (s : ℝ)) (b := (t : ℝ)) (f := a) (C := (D : ℝ)) fun r hr => by
      rw [uIoc_of_le hst'] at hr
      exact hD r (s.coe_nonneg.trans hr.1.le)
  rwa [abs_of_nonneg (sub_nonneg.mpr hst')] at h

omit [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] in
theorem martingaleDyadicIntegral_at_horizon (M H : Time → Ω → ℝ)
    (T : Time) (n : ℕ) :
    martingaleDyadicIntegral M H T n T =
      martingaleMeshIntegral M (martingaleDyadicTime T n)
        (fun j => H (martingaleDyadicTime T n j)) (2^n) := by
  unfold martingaleDyadicIntegral
  exact martingaleMeshIntegralProcess_eq_terminal M _ (monotone_martingaleDyadicTime T n)
    _ _ _ (by rw [martingaleDyadicTime_end])

variable (D : BoundedContinuousSemimartingale F P X)

private def covariancePrimitive (i j : ι) (t : Time) (p : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..(t : ℝ), D.covariance i j r p

private def driftPrimitive (i : ι) (t : Time) (p : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p

omit [Fintype ι] [DecidableEq ι] in
private theorem ae_monotone_covariancePrimitive (i : ι) :
    ∀ᵐ p ∂P, Monotone (fun t => covariancePrimitive D i i t p) :=
  ae_monotone_squareCompensator_of_lipschitz (D.noise i) (covariancePrimitive D i i)
    (D.noise_martingale i) (D.product_martingale i i) (D.noise_continuous i)
    (D.noiseBound i) (D.covarianceBound i i) (D.noise_bounded i)
    (fun p _ _ hst => intervalIntegral_norm_primitive_sub_le
      (D.covariance_integrable i i p) (D.covarianceBound i i) (D.covariance_bounded i i p) hst)

omit [Fintype ι] [DecidableEq ι] in
private theorem noise_memLp (i : ι) (t : Time) : MemLp (D.noise i t) 2 P :=
  (memLp_const ((D.noiseBound i : ℝ))).mono
    (((D.noise_martingale i).stronglyMeasurable t).mono (F.le t)).aestronglyMeasurable
    (ae_of_all _ fun p => (D.noise_bounded i t p).trans (le_abs_self _))

omit [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] in
private theorem state_drift_increment_bound (i : ι) :
    ∀ᵐ p ∂P, ∀ s t : Time, s ≤ t →
      ‖(X t p i - D.noise i t p) - (X s p i - D.noise i s p)‖ ≤
        (D.driftBound i : ℝ) * ((t : ℝ) - (s : ℝ)) := by
  filter_upwards [D.equation] with p hp s t hst
  have he : (X t p i - D.noise i t p) - (X s p i - D.noise i s p) =
      driftPrimitive D i t p - driftPrimitive D i s p := by
    unfold driftPrimitive
    rw [hp t i, hp s i]
    ring
  rw [he]
  exact intervalIntegral_norm_primitive_sub_le (D.drift_integrable i p) _ (D.drift_bounded i p) hst

omit [Fintype ι] [DecidableEq ι] in
private theorem weighted_state_first_order (hXa : StronglyAdapted F X)
    (i : ι) (H : Time → Ω → ℝ) (hH : StronglyAdapted F H)
    (hHc : ∀ᵐ p ∂P, Continuous (fun t => H t p)) (L : ℝ≥0)
    (hHb : ∀ p t, ‖H t p‖ ≤ (L : ℝ)) (T : Time) :
    ∃ I : Time → Ω → ℝ, Martingale I F P ∧
      (∀ᵐ p ∂P, Continuous (fun t => I t p)) ∧ I 0 =ᵐ[P] 0 ∧
      (∀ t, MemLp (I t) 2 P ∧ Tendsto (fun n => ∫ p,
        (martingaleDyadicIntegral (D.noise i) H T n t p - I t p)^2 ∂P) atTop (𝓝 0)) ∧
      TendstoInMeasure P (fun n => martingaleDyadicIntegral (D.noise i) H T n T) atTop (I T) ∧
      TendstoInMeasure P (fun n p => ∑ j ∈ Finset.range (2^n), H (martingaleDyadicTime T n j) p *
        (X (martingaleDyadicTime T n (j+1)) p i - X (martingaleDyadicTime T n j) p i)) atTop
        (fun p => I T p + ∫ r in (0 : ℝ)..(T : ℝ), H r.toNNReal p * D.drift i r p) := by
  let M := D.noise i
  let A := covariancePrimitive D i i
  let B := driftPrimitive D i
  obtain ⟨I, K, _, hI, hIc, hI0, hI₂⟩ :=
    exists_martingaleDyadicIntegral_limit F M A H (D.noise_martingale i) (noise_memLp D i)
      (D.noise_continuous i) (D.product_martingale i i)
      (ae_monotone_covariancePrimitive D i) hH hHc L T (ae_of_all _ hHb)
  let g := martingaleDyadicTime T
  let S (n : ℕ) := martingaleMeshIntegral M (g n) (fun j => H (g n j)) (2^n)
  let V (n : ℕ) := martingaleMeshIntegral B (g n) (fun j => H (g n j)) (2^n)
  let U (n : ℕ) := martingaleMeshIntegral (fun t p => X t p i) (g n) (fun j => H (g n j)) (2^n)
  have hNoise : TendstoInMeasure P (fun n => martingaleDyadicIntegral M H T n T) atTop (I T) := by
    have hi := (hI₂ T).1
    have h₂ (n : ℕ) : MemLp (fun p => martingaleDyadicIntegral M H T n T p - I T p) 2 P :=
      (memLp_martingaleDyadicIntegral F M H (noise_memLp D i) hH L T (ae_of_all _ hHb) n T).sub hi
    exact real_tendstoInMeasure_of_mean_square_tendsto _ _ h₂ (hI₂ T).2
  have hS : TendstoInMeasure P S atTop (I T) := by
    simpa only [S, g, martingaleDyadicIntegral_at_horizon] using hNoise
  refine ⟨I, hI, hIc.mono fun _ h => h.1, hI0, hI₂, hNoise, ?_⟩
  have hV : ∀ᵐ p ∂P, Tendsto (fun n => V n p) atTop
      (𝓝 (∫ r in (0 : ℝ)..(T : ℝ), H r.toNNReal p * D.drift i r p)) := by
    filter_upwards [hHc] with p hp
    have h := tendsto_martingaleDyadicIntegral_weighted_primitive (fun t => B t p)
      (fun t => H t p) (fun r => D.drift i r p) (fun _ => rfl) (D.drift_integrable i p)
      hp (D.driftBound i) (D.drift_bounded i p) T T
    simpa only [V, B, g, martingaleDyadicIntegral_at_horizon, martingaleMeshIntegral, min_self] using h
  have hUa (n : ℕ) : AEStronglyMeasurable (U n) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    have hX (t : Time) : StronglyMeasurable (fun p => X t p i) :=
      (continuous_apply i).comp_stronglyMeasurable ((hXa t).mono (F.le t))
    exact (((hH (g n j)).mono (F.le _)).mul ((hX (g n (j+1))).sub (hX (g n j)))).aestronglyMeasurable
  change TendstoInMeasure P U atTop _
  apply (exists_seq_tendstoInMeasure_atTop_iff hUa).mpr
  intro ns hns
  obtain ⟨φ, hφ, hSa⟩ := (hS.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hSa, hV, D.equation] with p hSp hVp hp
  have hEq (n : ℕ) : U n p = S n p + V n p := by
    simp only [U, S, V, martingaleMeshIntegral, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp (g n (j+1)) i, hp (g n j) i]
    change _ * ((_ + _ + B (g n (j+1)) p) - (_ + _ + B (g n j) p)) = _
    ring
  simp only [hEq]
  exact hSp.add (hVp.comp (hns.comp hφ).tendsto_atTop)

omit [Fintype ι] [DecidableEq ι] in
private theorem weighted_state_second_order (hXa : StronglyAdapted F X)
    (i j : ι) (H : Time → Ω → ℝ) (hH : StronglyAdapted F H)
    (hHc : ∀ᵐ p ∂P, Continuous (fun t => H t p)) (L : ℝ≥0)
    (hHb : ∀ p t, ‖H t p‖ ≤ (L : ℝ)) (T : Time) :
    TendstoInMeasure P (fun n p => ∑ k ∈ Finset.range (2^n), H (martingaleDyadicTime T n k) p *
      ((X (martingaleDyadicTime T n (k+1)) p i - X (martingaleDyadicTime T n k) p i) *
        (X (martingaleDyadicTime T n (k+1)) p j - X (martingaleDyadicTime T n k) p j))) atTop
      (fun p => ∫ r in (0 : ℝ)..(T : ℝ), H r.toNNReal p * D.covariance i j r p) := by
  have hQ := tendstoInMeasure_weightedMixedMartingaleMesh_of_ae_monotone F (D.noise i) (D.noise j)
    (covariancePrimitive D i i) (covariancePrimitive D i j) H (D.covariance i j)
    (D.noise_martingale i) (D.noise_martingale j) (D.product_martingale i i)
    (D.product_martingale i j) (ae_monotone_covariancePrimitive D i) (D.noise_continuous j)
    hH hHc _ _ L (D.covarianceBound i j) (D.noise_bounded i) (D.noise_bounded j)
    (fun t p => hHb p t) (fun _ _ => rfl) (D.covariance_integrable i j)
    (D.covariance_bounded i j) T
  exact tendstoInMeasure_weightedMixedSemimartingaleMesh_of_martingales F
    (D.noise i) (D.noise j) (fun t p => X t p i) (fun t p => X t p j) H T _ hQ
    (D.noise_continuous i) (D.noise_continuous j)
    (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
    (fun t => (continuous_apply j).comp_stronglyMeasurable (hXa t))
    hH L (D.driftBound i) (D.driftBound j) (fun t p => hHb p t)
    (state_drift_increment_bound D i) (state_drift_increment_bound D j)


/-- Finite-vector Itô at the fixed horizon for bounded continuous
martingale characteristics. The stochastic terms are actual continuous
martingales obtained from the first-order dyadic sums. -/
theorem continuous_martingale_vector_ito_C2_fixedTime_with_integrals
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ p ∂P, Continuous (fun t => X t p))
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (hC₁ : ∀ i x, ‖vectorPartial f i x‖ ≤ (C₁ : ℝ))
    (hC₂ : ∀ i j x, ‖vectorSecondPartial f i j x‖ ≤ (C₂ : ℝ))
    (T : Time) :
    ∃ I : ι → Time → Ω → ℝ,
      (∀ i, Martingale (I i) F P ∧ (∀ᵐ p ∂P, Continuous (fun t => I i t p)) ∧
        I i 0 =ᵐ[P] 0 ∧
        (∀ t, MemLp (I i t) 2 P ∧ Tendsto (fun n => ∫ p,
          (martingaleDyadicIntegral (D.noise i) (fun r q => vectorPartial f i (X r q)) T n t p -
            I i t p)^2 ∂P) atTop (𝓝 0)) ∧
        TendstoInMeasure P (fun n => martingaleDyadicIntegral (D.noise i)
          (fun t p => vectorPartial f i (X t p)) T n T) atTop (I i T)) ∧
      (fun p => f (X T p) - f (X 0 p)) =ᵐ[P] fun p =>
        (∑ i, (I i T p + ∫ r in (0 : ℝ)..(T : ℝ),
          vectorPartial f i (X r.toNNReal p) * D.drift i r p)) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, ∫ r in (0 : ℝ)..(T : ℝ),
          vectorSecondPartial f i j (X r.toNNReal p) * D.covariance i j r p := by
  let g := martingaleDyadicTime T
  let d (i : ι) (n k : ℕ) (p : Ω) := X (g n (k+1)) p i - X (g n k) p i
  let L (i : ι) (t : Time) (p : Ω) := vectorPartial f i (X t p)
  let W (i j : ι) (t : Time) (p : Ω) := vectorSecondPartial f i j (X t p)
  let S (i : ι) (n : ℕ) (p : Ω) :=
    ∑ k ∈ Finset.range (2^n), L i (g n k) p * d i n k p
  let Q (i j : ι) (n : ℕ) (p : Ω) :=
    ∑ k ∈ Finset.range (2^n), W i j (g n k) p * (d i n k p * d j n k p)
  let E (i : ι) (n : ℕ) (p : Ω) := ∑ k ∈ Finset.range (2^n), (d i n k p)^2
  let R (n : ℕ) (p : Ω) := vectorTaylorSum f (fun k => X (g n k) p) (2^n)
  have hLa (i : ι) : StronglyAdapted F (L i) :=
    fun t => (vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXa t)
  have hWa (i j : ι) : StronglyAdapted F (W i j) :=
    fun t => (vectorSecondPartial_continuous f hf i j).comp_stronglyMeasurable (hXa t)
  have hLc (i : ι) : ∀ᵐ p ∂P, Continuous (fun t => L i t p) :=
    hXc.mono fun _ h => (vectorPartial_continuous f hf i).comp h
  have hWc (i j : ι) : ∀ᵐ p ∂P, Continuous (fun t => W i j t p) :=
    hXc.mono fun _ h => (vectorSecondPartial_continuous f hf i j).comp h
  choose I hI hIc hI0 hI₂ hNoise hS using fun i =>
    weighted_state_first_order D hXa i (L i) (hLa i) (hLc i) C₁ (fun p t => hC₁ i (X t p)) T
  refine ⟨I, fun i => ⟨hI i, hIc i, hI0 i, hI₂ i, hNoise i⟩, ?_⟩
  let S₀ (i : ι) (p : Ω) := I i T p + ∫ r in (0 : ℝ)..(T : ℝ), L i r.toNNReal p * D.drift i r p
  let Q₀ (i j : ι) (p : Ω) := ∫ r in (0 : ℝ)..(T : ℝ), W i j r.toNNReal p * D.covariance i j r p
  let E₀ (i : ι) (p : Ω) := ∫ r in (0 : ℝ)..(T : ℝ), D.covariance i i r p
  have hXm (t : Time) : StronglyMeasurable (X t) := (hXa t).mono (F.le t)
  have hdm (i : ι) (n k : ℕ) : StronglyMeasurable (d i n k) :=
    ((continuous_apply i).comp_stronglyMeasurable (hXm (g n (k+1)))).sub
      ((continuous_apply i).comp_stronglyMeasurable (hXm (g n k)))
  have hSm (i : ι) (n : ℕ) : AEStronglyMeasurable (S i n) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro k _
    exact ((((hLa i (g n k)).mono (F.le _))).mul (hdm i n k)).aestronglyMeasurable
  have hQm (i j : ι) (n : ℕ) : AEStronglyMeasurable (Q i j n) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro k _
    exact (((hWa i j (g n k)).mono (F.le _)).mul ((hdm i n k).mul (hdm j n k))).aestronglyMeasurable
  have hEm (i : ι) (n : ℕ) : AEStronglyMeasurable (E i n) P :=
    Finset.aestronglyMeasurable_fun_sum _ (fun k _ => ((hdm i n k).pow 2).aestronglyMeasurable)
  have hQ (i j : ι) : TendstoInMeasure P (Q i j) atTop (Q₀ i j) :=
    weighted_state_second_order D hXa i j (W i j) (hWa i j) (hWc i j) C₂
      (fun p t => hC₂ i j (X t p)) T
  have hE (i : ι) : TendstoInMeasure P (E i) atTop (E₀ i) := by
    have h := weighted_state_second_order D hXa i i (fun _ _ => 1)
      (fun _ => stronglyMeasurable_const) (ae_of_all _ fun _ => continuous_const) 1
      (fun _ _ => by norm_num) T
    simpa only [one_mul, E, E₀, d, g, pow_two] using h
  have hSall : TendstoInMeasure P (fun n p => ∑ i, S i n p) atTop (fun p => ∑ i, S₀ i p) :=
    finite_sum_tendstoInMeasure Finset.univ S S₀ (fun i _ n => hSm i n) (fun i _ => hS i)
  have hQall : TendstoInMeasure P (fun n p => ∑ i, ∑ j, Q i j n p)
      atTop (fun p => ∑ i, ∑ j, Q₀ i j p) :=
    finite_sum_tendstoInMeasure Finset.univ _ _
      (fun i _ n => Finset.aestronglyMeasurable_fun_sum _ fun j _ => hQm i j n)
      (fun i _ => finite_sum_tendstoInMeasure Finset.univ (Q i) (Q₀ i)
        (fun j _ n => hQm i j n) (fun j _ => hQ i j))
  have hEall := finite_sum_tendstoInMeasure Finset.univ E E₀
    (fun i _ n => hEm i n) (fun i _ => hE i)
  have hEall' : TendstoInMeasure P (fun n p => ∑ k ∈ Finset.range (2^n), ∑ i, (d i n k p)^2)
      atTop (fun p => ∑ i, E₀ i p) := by
    convert hEall using 1
    funext n p
    unfold E
    exact Finset.sum_comm
  have hRall : TendstoInMeasure P R atTop (fun _ => 0) :=
    tendstoInMeasure_vectorTaylorSum_dyadic X hXm hXc f hf T _ hEall'
  obtain ⟨φ, hφ, hSa⟩ := hSall.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hQa⟩ := (hQall.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨η, hη, hRa⟩ := (hRall.comp (hφ.comp hψ).tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hSa, hQa, hRa] with p hSp hQp hRp
  have hId (n : ℕ) : f (X T p) - f (X 0 p) =
      (∑ i, S i n p) + (1 / 2 : ℝ) * (∑ i, ∑ j, Q i j n p) + R n p := by
    have he := finite_vector_taylor_mesh_identity f (fun k => X (g n k) p) (2^n)
    have hEnd : g n (2^n) = T := martingaleDyadicTime_end T n
    have hZero : g n 0 = 0 := martingaleDyadicTime_zero T n
    rw [hEnd, hZero] at he
    have hSForm : (∑ i, S i n p) =
        ∑ k ∈ Finset.range (2^n), ∑ i, d i n k p * vectorPartial f i (X (g n k) p) := by
      unfold S
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    have hQForm : (∑ i, ∑ j, Q i j n p) =
        ∑ k ∈ Finset.range (2^n), ∑ i, ∑ j,
          d i n k p * d j n k p * vectorSecondPartial f i j (X (g n k) p) := by
      unfold Q
      calc
        _ = ∑ i, ∑ k ∈ Finset.range (2^n), ∑ j,
            W i j (g n k) p * (d i n k p * d j n k p) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = ∑ k ∈ Finset.range (2^n), ∑ i, ∑ j,
            W i j (g n k) p * (d i n k p * d j n k p) := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact mul_comm _ _
    rw [hSForm, hQForm]
    exact he
  have hT := ((hSp.comp (hψ.comp hη).tendsto_atTop).add
    ((hQp.comp hη.tendsto_atTop).const_mul (1 / 2 : ℝ))).add hRp
  have hFn : (fun n => (∑ i, S i (φ (ψ (η n))) p) +
      (1 / 2 : ℝ) * (∑ i, ∑ j, Q i j (φ (ψ (η n))) p) + R (φ (ψ (η n))) p) =
        fun _ => f (X T p) - f (X 0 p) := funext fun n => (hId (φ (ψ (η n)))).symm
  have hT' : Tendsto (fun _ : ℕ => f (X T p) - f (X 0 p)) atTop
      (𝓝 ((∑ i, S₀ i p) + (1 / 2 : ℝ) * (∑ i, ∑ j, Q₀ i j p))) := by
    simpa only [Function.comp_def, Pi.zero_apply, add_zero, hFn] using hT
  exact tendsto_nhds_unique tendsto_const_nhds hT'

/-- The fixed-time Itô formula with the terminal left sums exposed as
the representatives of the stochastic integrals. -/
theorem continuous_martingale_vector_ito_C2_fixedTime
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ p ∂P, Continuous (fun t => X t p))
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (hC₁ : ∀ i x, ‖vectorPartial f i x‖ ≤ (C₁ : ℝ))
    (hC₂ : ∀ i j x, ‖vectorSecondPartial f i j x‖ ≤ (C₂ : ℝ))
    (T : Time) :
    ∃ I : ι → Time → Ω → ℝ,
      (∀ i, Martingale (I i) F P ∧ (∀ᵐ p ∂P, Continuous (fun t => I i t p)) ∧
        I i 0 =ᵐ[P] 0 ∧ TendstoInMeasure P (fun n => martingaleDyadicIntegral (D.noise i)
          (fun t p => vectorPartial f i (X t p)) T n T) atTop (I i T)) ∧
      (fun p => f (X T p) - f (X 0 p)) =ᵐ[P] fun p =>
        (∑ i, (I i T p + ∫ r in (0 : ℝ)..(T : ℝ),
          vectorPartial f i (X r.toNNReal p) * D.drift i r p)) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, ∫ r in (0 : ℝ)..(T : ℝ),
          vectorSecondPartial f i j (X r.toNNReal p) * D.covariance i j r p := by
  obtain ⟨I, hI, hEq⟩ := continuous_martingale_vector_ito_C2_fixedTime_with_integrals D
    hXa hXc f hf C₁ C₂ hC₁ hC₂ T
  exact ⟨I, fun i => ⟨(hI i).1, (hI i).2.1, (hI i).2.2.1, (hI i).2.2.2.2⟩, hEq⟩

end GLNSpde
