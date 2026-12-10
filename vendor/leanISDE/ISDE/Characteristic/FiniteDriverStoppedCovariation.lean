import ISDE.Characteristic.ContinuousMartingaleExit
import MatrixBougerol.ContinuousFiniteDriverItoProduct
import MatrixBougerol.ContinuousPredictableL2
import MatrixBougerol.DeterministicExponentialIto
import LaguerreEvolution.Internal.ContinuousLocalItoFiniteEnergy
import LaguerreEvolution.Internal.FiniteDriverItoSum
import LaguerreEvolution.Internal.LaguerreSourceTransitionFamily

/-! First and second compensated Itô martingales for finitely many diagonal
coefficients, with only a bound on the stopped prefix of the original input. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousPredictableL2
open MatrixBougerol.ContinuousFiniteDriverItoProduct
open MatrixBougerol.ContinuousLocalItoLocality
open MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.DeterministicExponentialIto (continuousLocalIto_of_zero)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Coefficients using the corresponding coordinates of one finite Brownian basis. -/
noncomputable def diagonalCoordinateIto (D : SourceBrownianBasis N Ω P)
    (K : Fin N → ℝ≥0 → Ω → ℝ) (hKa : ∀ k, StronglyAdapted D.filtration (K k))
    (hKc : ∀ k, ∀ᵐ w ∂P, Continuous (fun t => K k t w))
    (i : Fin N) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i) (K i) (hKa i) (hKc i)

/-- The compensator for the product of two diagonal-coordinate integrals. -/
noncomputable def diagonalCoordinateBracket (K : Fin N → ℝ≥0 → Ω → ℝ)
    (i j : Fin N) (t : ℝ≥0) (w : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..(t : ℝ), if i = j then K i r.toNNReal w * K j r.toNNReal w else 0

private theorem memLp_horizon_of_square_integral_le
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (M : ℝ≥0 → Ω → ℝ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w)) (T : ℝ≥0) {C : ℝ}
    (hM : ∀ t, MemLp (M t) 2 P) (hE : ∀ t ≤ T, (∫ w, M t w ^ 2 ∂P) ≤ C) :
    MemLp (horizonIntegrand M T) 2 (volume.prod P) := by
  have hH := horizonIntegrand_aestronglyMeasurable_of_continuous_adapted ℱ M hMa hMc T
  apply (memLp_two_iff_integrable_sq hH).mpr
  let f (z : ℝ × Ω) := (horizonIntegrand M T z)^2
  have hf : AEStronglyMeasurable f (volume.prod P) := hH.pow 2
  apply (integrable_prod_iff hf).mpr
  constructor
  · apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ Ioc (0 : ℝ) (T : ℝ)
    · have he (w : Ω) : f (t,w) = M t.toNNReal w ^ 2 := by
        change (horizonIntegrand M T (t,w))^2 = _
        rw [horizonIntegrand,indicator_of_mem (show (t,w) ∈ itoTimeWindow T from ht)]
      simpa only [he] using (hM t.toNNReal).integrable_sq
    · have he (w : Ω) : f (t,w) = 0 := by
        change (horizonIntegrand M T (t,w))^2 = 0
        simp only [horizonIntegrand,indicator_of_notMem (show (t,w) ∉ itoTimeWindow T from ht),
          zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      simpa only [he] using (integrable_const (μ := P) (0 : ℝ))
  · let g (t : ℝ) := ∫ w, ‖f (t,w)‖ ∂P
    let b := (Ioc (0 : ℝ) (T : ℝ)).indicator (fun _ => C)
    have hb : Integrable b volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (intervalIntegrable_const (b := (T : ℝ))).1
    apply hb.mono' hf.norm.integral_prod_right'
    apply Eventually.of_forall
    intro t
    have hg : 0 ≤ g t := integral_nonneg fun _ => norm_nonneg _
    rw [show ‖∫ w, ‖f (t,w)‖ ∂P‖ = g t from Real.norm_of_nonneg hg]
    by_cases ht : t ∈ Ioc (0 : ℝ) (T : ℝ)
    · rw [show b t = C from indicator_of_mem ht _]
      have hE' := hE t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
      refine le_trans ?_ hE'
      apply le_of_eq
      apply integral_congr_ae
      apply Eventually.of_forall
      intro w
      change ‖(horizonIntegrand M T (t,w))^2‖ = _
      rw [horizonIntegrand,indicator_of_mem (show (t,w) ∈ itoTimeWindow T from ht),
        Real.norm_of_nonneg (sq_nonneg _)]
    · rw [show b t = 0 from indicator_of_notMem ht _]
      have he (w : Ω) : f (t,w) = 0 := by
        change (horizonIntegrand M T (t,w))^2 = 0
        simp only [horizonIntegrand,indicator_of_notMem (show (t,w) ∉ itoTimeWindow T from ht),
          zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      simp [g,he]

private theorem memLp_horizon_product_of_bound
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (M H : ℝ≥0 → Ω → ℝ)
    (hMa : StronglyAdapted ℱ M) (hHa : StronglyAdapted ℱ H)
    (hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w))
    (hHc : ∀ᵐ w ∂P, Continuous (fun t => H t w))
    (C T : ℝ≥0) (hH : ∀ᵐ w ∂P, ∀ t, ‖H t w‖ ≤ (C : ℝ))
    (hM : MemLp (horizonIntegrand M T) 2 (volume.prod P)) :
    MemLp (horizonIntegrand (fun t w => M t w * H t w) T) 2 (volume.prod P) := by
  apply (hM.const_mul (C : ℝ)).of_le
    (horizonIntegrand_aestronglyMeasurable_of_continuous_adapted ℱ _
      (fun t => (hMa t).mul (hHa t)) ((hMc.and hHc).mono fun _ h => h.1.mul h.2) T)
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)).ae hH]
    with z hz
  by_cases hz' : z ∈ itoTimeWindow T
  · simp only [horizonIntegrand,indicator_of_mem hz',Pi.mul_apply,norm_mul,Real.norm_of_nonneg C.coe_nonneg]
    rw [mul_comm (C : ℝ)]
    exact mul_le_mul_of_nonneg_left (hz z.1.toNNReal) (norm_nonneg (M z.1.toNNReal z.2))
  · simp only [horizonIntegrand,indicator_of_notMem hz',mul_zero,norm_zero,le_refl]

private theorem diagonalCoordinateIto_memLp_of_bound (D : SourceBrownianBasis N Ω P)
    (K : Fin N → ℝ≥0 → Ω → ℝ) (hKa : ∀ k, StronglyAdapted D.filtration (K k))
    (hKc : ∀ k, ∀ᵐ w ∂P, Continuous (fun t => K k t w)) (C : ℝ≥0)
    (hK : ∀ k, ∀ᵐ w ∂P, ∀ t, ‖K k t w‖ ≤ (C : ℝ)) (i : Fin N) (T : ℝ≥0) :
    MemLp (diagonalCoordinateIto D K hKa hKc i T) 2 P :=
  continuousLocalIto_memLp_of_memLp (D.brownian i) D.filtration (D.adapted i) (D.independent i)
    (K i) (hKa i) (hKc i) T (horizonIntegrand_memLp_two _ _ (hKa i) (hKc i) C T (hK i))

private theorem diagonalCoordinateIto_martingale_of_bound (D : SourceBrownianBasis N Ω P)
    (K : Fin N → ℝ≥0 → Ω → ℝ) (hKa : ∀ k, StronglyAdapted D.filtration (K k))
    (hKc : ∀ k, ∀ᵐ w ∂P, Continuous (fun t => K k t w)) (C : ℝ≥0)
    (hK : ∀ k, ∀ᵐ w ∂P, ∀ t, ‖K k t w‖ ≤ (C : ℝ)) (i : Fin N) :
    Martingale (diagonalCoordinateIto D K hKa hKc i) D.filtration P :=
  continuousLocalIto_martingale_of_memLp (D.brownian i) D.filtration (D.adapted i) (D.independent i)
    (K i) (hKa i) (hKc i) (fun T => horizonIntegrand_memLp_two _ _ (hKa i) (hKc i) C T (hK i))

private theorem diagonalCoordinateIto_square_integral_le_of_bound (D : SourceBrownianBasis N Ω P)
    (K : Fin N → ℝ≥0 → Ω → ℝ) (hKa : ∀ k, StronglyAdapted D.filtration (K k))
    (hKc : ∀ k, ∀ᵐ w ∂P, Continuous (fun t => K k t w)) (C : ℝ≥0)
    (hK : ∀ k, ∀ᵐ w ∂P, ∀ t, ‖K k t w‖ ≤ (C : ℝ)) (i : Fin N) (T : ℝ≥0) :
    (∫ w, (diagonalCoordinateIto D K hKa hKc i T w)^2 ∂P) ≤ (C : ℝ)^2 * (T : ℝ) := by
  apply ito_terminal_characterization_energy_le (D.brownian i).toIsPreBrownianReal D.filtration
    (D.adapted i) (D.independent i) (K i) _ C (hK i) _ T
  intro t
  have h := horizonIntegrand_memLp_two D.filtration (K i) (hKa i) (hKc i) C t (hK i)
  exact ⟨continuousPredictableL2Input D.filtration (K i) (hKa i) (hKc i) t h,
    continuousPredictableL2Input_coeFn D.filtration (K i) (hKa i) (hKc i) t h,
    continuousLocalIto_terminal_of_memLp (D.brownian i) D.filtration (D.adapted i) (D.independent i)
      (K i) (hKa i) (hKc i) t h⟩

private theorem selectedCoefficient_product_sum (K : Fin N → ℝ) (i j : Fin N) :
    (∑ a : Fin N, (if a = i then K i else 0) * (if a = j then K j else 0)) =
      if i = j then K i * K j else 0 := by
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_ite,mul_zero]
  by_cases hij : i = j <;> simp [hij,eq_comm]

/-- A bounded continuous diagonal coefficient process has a true continuous
martingale for its pair product minus the diagonal covariance primitive. -/
theorem exists_diagonalCoordinateIto_product_martingale_of_bound (D : SourceBrownianBasis N Ω P)
    (K : Fin N → ℝ≥0 → Ω → ℝ) (hKa : ∀ k, StronglyAdapted D.filtration (K k))
    (hKc : ∀ k, ∀ᵐ w ∂P, Continuous (fun t => K k t w)) (C : ℝ≥0)
    (hK : ∀ k, ∀ᵐ w ∂P, ∀ t, ‖K k t w‖ ≤ (C : ℝ)) (i j : Fin N) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M D.filtration P ∧
      (∀ᵐ w ∂P, Continuous (fun t => M t w)) ∧
      ∀ᵐ w ∂P, ∀ t, M t w =
        diagonalCoordinateIto D K hKa hKc i t w * diagonalCoordinateIto D K hKa hKc j t w -
          diagonalCoordinateBracket K i j t w := by
  let J := diagonalCoordinateIto D K hKa hKc
  have hJa (k : Fin N) : StronglyAdapted D.filtration (J k) :=
    (continuousLocalIto_spec (D.brownian k) D.filtration (D.adapted k) (D.independent k)
      (K k) (hKa k) (hKc k)).1
  have hJc (k : Fin N) : ∀ᵐ w ∂P, Continuous (fun t => J k t w) :=
    (continuousLocalIto_spec (D.brownian k) D.filtration (D.adapted k) (D.independent k)
      (K k) (hKa k) (hKc k)).2.1
  have hJ0 (k : Fin N) : J k 0 =ᵐ[P] 0 :=
    continuousLocalIto_zero_time (D.brownian k) D.filtration (D.adapted k) (D.independent k)
      (K k) (hKa k) (hKc k)
  have hJE (k : Fin N) (T : ℝ≥0) : MemLp (horizonIntegrand (J k) T) 2 (volume.prod P) := by
    apply memLp_horizon_of_square_integral_le D.filtration (J k) (hJa k) (hJc k) T
      (C := (C : ℝ)^2 * (T : ℝ)) (diagonalCoordinateIto_memLp_of_bound D K hKa hKc C hK k)
    intro t ht
    exact (diagonalCoordinateIto_square_integral_le_of_bound D K hKa hKc C hK k t).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (sq_nonneg _))
  let L (k a : Fin N) (t : ℝ≥0) (w : Ω) : ℝ := if a = k then K k t w else 0
  have hLa (k a : Fin N) : StronglyAdapted D.filtration (L k a) := by
    by_cases he : a = k
    · simpa only [L,he,ite_true] using hKa k
    · simpa only [L,he,ite_false] using
        (show StronglyAdapted D.filtration (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) from
          fun _ => stronglyMeasurable_const)
  have hLc (k a : Fin N) : ∀ᵐ w ∂P, Continuous (fun t => L k a t w) := by
    by_cases he : a = k
    · simpa only [L,he,ite_true] using hKc k
    · exact Eventually.of_forall fun w => by simpa only [L,he,ite_false] using
        (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  have hLb (k a : Fin N) : ∀ᵐ w ∂P, ∀ t, ‖L k a t w‖ ≤ (C : ℝ) := by
    by_cases he : a = k
    · simpa only [L,he,ite_true] using hK k
    · exact Eventually.of_forall fun w t => by simp [L,he,C.coe_nonneg]
  let I (k a : Fin N) := continuousLocalIto (D.brownian a) D.filtration (D.adapted a)
    (D.independent a) (L k a) (hLa k a) (hLc k a)
  have hI (k a : Fin N) : ∀ᵐ w ∂P, ∀ t, I k a t w = if a = k then J k t w else 0 := by
    by_cases he : a = k
    · subst a
      exact Eventually.of_forall fun w t => by simp only [I,L,ite_true,diagonalCoordinateIto,J]
    · simpa only [he,ite_false,I] using continuousLocalIto_of_zero (D.brownian a) D.filtration
        (D.adapted a) (D.independent a) (L k a) (hLa k a) (hLc k a)
        (fun t w => by simp [L,he])
  have hE (k : Fin N) (t : ℝ≥0) : (fun w => J k t w - J k 0 w -
      ∫ r in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ)) =ᵐ[P] (fun w => ∑ a, I k a t w) := by
    filter_upwards [hJ0 k,ae_all_iff.mpr (hI k)] with w hz hi
    change J k 0 w = 0 at hz
    simp only [hz,hi,integral_zero,sub_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  let W (k l a : Fin N) := weightedLocalIto (D.brownian a) D.filtration (D.adapted a)
    (D.independent a) (J k) (L l a) (hJa k) (hLa l a) (hJc k) (hLc l a)
  have hWm (k l a : Fin N) : Martingale (W k l a) D.filtration P :=
    continuousLocalIto_martingale_of_memLp (D.brownian a) D.filtration (D.adapted a)
      (D.independent a) _ _ _ (fun T => memLp_horizon_product_of_bound D.filtration
        (J k) (L l a) (hJa k) (hLa l a) (hJc k) (hLc l a) C T (hLb l a) (hJE k T))
  have hWc (k l a : Fin N) : ∀ᵐ w ∂P, Continuous (fun t => W k l a t w) :=
    weightedLocalIto_continuous (D.brownian a) D.filtration (D.adapted a)
      (D.independent a) (J k) (L l a) (hJa k) (hLa l a) (hJc k) (hLc l a)
  let M := finiteItoDriverSum (W i j) univ + finiteItoDriverSum (W j i) univ
  refine ⟨M,(finiteItoDriverSum_martingale _ _ (hWm i j) _).add
    (finiteItoDriverSum_martingale _ _ (hWm j i) _), ?_, ?_⟩
  · filter_upwards [finiteItoDriverSum_continuous _ (hWc i j) univ,
      finiteItoDriverSum_continuous _ (hWc j i) univ] with w ha hb
    exact ha.add hb
  have hIprod := continuous_finite_driver_product_ito D.B D.brownian D.filtration D.adapted
    D.independent D.cross D.joint (J i) (J j) (fun _ _ => 0) (fun _ _ => 0)
    (hJa i) (hJa j) (hJc i) (hJc j)
    (Eventually.of_forall fun _ _ _ => intervalIntegrable_const)
    (Eventually.of_forall fun _ _ _ => intervalIntegrable_const)
    (L i) (L j) (hLa i) (hLa j) (hLc i) (hLc j) (hE i) (hE j)
  filter_upwards [hIprod,hJ0 i,hJ0 j] with w hp hzi hzj t
  change J i 0 w = 0 at hzi
  change J j 0 w = 0 at hzj
  have hsum (r : ℝ) : (∑ a, L i a r.toNNReal w * L j a r.toNNReal w) =
      if i = j then K i r.toNNReal w * K j r.toNNReal w else 0 := by
    exact selectedCoefficient_product_sum (fun k => K k r.toNNReal w) i j
  have he := hp t
  simp only [hzi,hzj,sub_zero,mul_zero,zero_add,hsum] at he
  rw [← intervalIntegral.integral_of_le t.coe_nonneg] at he
  change J i t w * J j t w = diagonalCoordinateBracket K i j t w +
    (∑ a, W i j a t w) + ∑ a, W j i a t w at he
  change _ = J i t w * J j t w - diagonalCoordinateBracket K i j t w
  simp only [M,finiteItoDriverSum,Pi.add_apply,Finset.sum_apply]
  linarith only [he]

/-- On a uniformly bounded coefficient prefix, the actual stopped local
integrals and their compensated products have the integrable past-event
identities. The stopping clock is the raw bounded closed exit. -/
theorem diagonalCoordinateIto_stopped_compensated_setIntegral_eq (D : SourceBrownianBasis N Ω P)
    (K : Fin N → ℝ≥0 → Ω → ℝ) (hKa : ∀ k, StronglyAdapted D.filtration (K k))
    (hKc : ∀ k, ∀ᵐ w ∂P, Continuous (fun t => K k t w))
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted D.filtration q)
    (hqc : ∀ᵐ w ∂P, Continuous (fun t => q t w)) (T C : ℝ≥0)
    (hBound : ∀ᵐ w ∂P, ∀ r ≤ boundedClosedExitTime q T w, ∀ k, ‖K k r w‖ ≤ (C : ℝ))
    (i j : Fin N) :
    let τ := boundedClosedExitTime q T
    let U (t : ℝ≥0) (w : Ω) := diagonalCoordinateIto D K hKa hKc i (min t (τ w)) w
    let V (t : ℝ≥0) (w : Ω) := U t w * diagonalCoordinateIto D K hKa hKc j (min t (τ w)) w -
      diagonalCoordinateBracket K i j (min t (τ w)) w
    ((∀ t, Integrable (U t) P) ∧
      ∀ s t, s ≤ t → ∀ A : Set Ω, MeasurableSet[D.filtration s] A →
        (∫ w in A, U t w ∂P) = ∫ w in A, U s w ∂P) ∧
    ((∀ t, Integrable (V t) P) ∧
      ∀ s t, s ≤ t → ∀ A : Set Ω, MeasurableSet[D.filtration s] A →
        (∫ w in A, V t w ∂P) = ∫ w in A, V s w ∂P) := by
  let τ := boundedClosedExitTime q T
  let U (t : ℝ≥0) (w : Ω) := diagonalCoordinateIto D K hKa hKc i (min t (τ w)) w
  let V (t : ℝ≥0) (w : Ω) := U t w * diagonalCoordinateIto D K hKa hKc j (min t (τ w)) w -
    diagonalCoordinateBracket K i j (min t (τ w)) w
  let n : ℕ := ⌈(C : ℝ)⌉₊
  let L (k : Fin N) (t : ℝ≥0) (w : Ω) := realAmplitudeClip n (K k t w)
  have hLa (k : Fin N) : StronglyAdapted D.filtration (L k) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa k t)
  have hLc (k : Fin N) : ∀ᵐ w ∂P, Continuous (fun t => L k t w) :=
    (hKc k).mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hLb (k : Fin N) : ∀ᵐ w ∂P, ∀ t, ‖L k t w‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun w t => realAmplitudeClip_bound n (K k t w)
  let Ji := diagonalCoordinateIto D L hLa hLc i
  have hJim := diagonalCoordinateIto_martingale_of_bound D L hLa hLc n hLb i
  have hJic := (continuousLocalIto_spec (D.brownian i) D.filtration (D.adapted i) (D.independent i)
    (L i) (hLa i) (hLc i)).2.1
  obtain ⟨M,hMm,hMc,hM⟩ := exists_diagonalCoordinateIto_product_martingale_of_bound D L hLa hLc n hLb i j
  have hLoc (k : Fin N) := continuousLocalIto_prefix_locality (D.brownian k) D.filtration
    (D.adapted k) (D.independent k) (K k) (L k) (hKa k) (hLa k) (hKc k) (hLc k)
  have hPrefix : ∀ᵐ w ∂P, ∀ r ≤ τ w, ∀ k, K k r w = L k r w := by
    filter_upwards [hBound] with w hw r hr k
    exact (realAmplitudeClip_eq_of_bound n _ ((hw r hr k).trans (Nat.le_ceil (C : ℝ)))).symm
  have hEquiv (k : Fin N) : ∀ᵐ w ∂P, ∀ t,
      diagonalCoordinateIto D K hKa hKc k (min t (τ w)) w =
        diagonalCoordinateIto D L hLa hLc k (min t (τ w)) w := by
    filter_upwards [hLoc k,hPrefix] with w hw hp t
    exact hw (τ w) (fun r hr => hp r hr k) (min t (τ w)) (min_le_right _ _)
  have hU (t : ℝ≥0) : U t =ᵐ[P] fun w => Ji (min t (τ w)) w :=
    (hEquiv i).mono fun _ ho => ho t
  have hV (t : ℝ≥0) : V t =ᵐ[P] fun w => M (min t (τ w)) w := by
    filter_upwards [hEquiv i,hEquiv j,hM,hPrefix] with w hi hj hm hp
    let v := min t (τ w)
    have hb : diagonalCoordinateBracket K i j v w = diagonalCoordinateBracket L i j v w := by
      unfold diagonalCoordinateBracket
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le v.coe_nonneg] at hr
      have hrt : r.toNNReal ≤ τ w := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _)
      change (if i = j then K i r.toNNReal w * K j r.toNNReal w else 0) =
        (if i = j then L i r.toNNReal w * L j r.toNNReal w else 0)
      rw [hp r.toNNReal hrt i, hp r.toNNReal hrt j]
    have hi' : diagonalCoordinateIto D K hKa hKc i v w = diagonalCoordinateIto D L hLa hLc i v w := hi t
    have hj' : diagonalCoordinateIto D K hKa hKc j v w = diagonalCoordinateIto D L hLa hLc j v w := hj t
    change diagonalCoordinateIto D K hKa hKc i v w * diagonalCoordinateIto D K hKa hKc j v w -
      diagonalCoordinateBracket K i j v w = M v w
    rw [hi',hj',hb,hm v]
  have hu := continuousMartingale_rawExit_integrable_setIntegral_eq D.filtration Ji hJim hJic q hqa hqc T
  have hv := continuousMartingale_rawExit_integrable_setIntegral_eq D.filtration M hMm hMc q hqa hqc T
  refine ⟨⟨fun t => (hu.1 t).congr (hU t).symm,?_⟩,⟨fun t => (hv.1 t).congr (hV t).symm,?_⟩⟩
  · intro s t hst A hA
    rw [integral_congr_ae (ae_restrict_of_ae (hU t)),integral_congr_ae (ae_restrict_of_ae (hU s))]
    exact hu.2 s t hst A hA
  · intro s t hst A hA
    rw [integral_congr_ae (ae_restrict_of_ae (hV t)),integral_congr_ae (ae_restrict_of_ae (hV s))]
    exact hv.2 s t hst A hA

end ISDE.Finite
