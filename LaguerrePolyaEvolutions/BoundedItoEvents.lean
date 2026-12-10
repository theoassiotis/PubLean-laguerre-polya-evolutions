module

public import LaguerrePolyaEvolutions.ItoMeshEvents
public import LaguerrePolyaEvolutions.WeightedPrimitiveMesh

/-! A finite-dimensional Itô calculation from the original-filtration
martingale and compensated-product tests. This file proves its initial-event
form by Taylor sums, using bounded stopped densities. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology NNReal

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft LaguerreGeneral.Internal

def itoDensity {Ω ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (X : Process Ω (ι → ℝ)) (a : ι → Process Ω ℝ) (q : ι → ι → Process Ω ℝ)
    (t : Time) (ω : Ω) : ℝ :=
  itoGenerator f (X t ω) (fun i => a i t ω) (fun i j => q i j t ω)

def itoResidual {Ω ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (X : Process Ω (ι → ℝ)) (a : ι → Process Ω ℝ) (q : ι → ι → Process Ω ℝ)
    (t : Time) (ω : Ω) : ℝ := f (X t ω) - f (X 0 ω) - primitive (itoDensity f X a q) t ω

theorem continuous_itoFirstOrder {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i : ι) :
    Continuous (fun x => itoFirstOrder f x i) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem continuous_itoSecondOrder {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i j : ι) :
    Continuous (fun x => itoSecondOrder f x i j) := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact ((hdf.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply continuous_const

theorem primitive_lipschitz {Ω : Type} [m : MeasurableSpace Ω] {F : Filtration Time m}
    {a : Process Ω ℝ} (ha : IsStronglyProgressive F a) {C : ℝ} (hC : ∀ t ω, ‖a t ω‖ ≤ C)
    (ω : Ω) (s t : Time) :
    |primitive a t ω - primitive a s ω| ≤ C * |(t : ℝ) - (s : ℝ)| := by
  rcases le_total s t with h | h
  · simpa only [primitive, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
      using norm_timeIntegral_sub_le_of_progressive ha hC ω h
  · rw [abs_sub_comm (primitive a t ω), abs_sub_comm (t : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    simpa only [primitive, Real.norm_eq_abs] using norm_timeIntegral_sub_le_of_progressive ha hC ω h

theorem integrable_primitive {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration Time m} {a : Process Ω ℝ}
    (ha : IsStronglyProgressive F a) {C : ℝ} (hC : ∀ t ω, ‖a t ω‖ ≤ C) (T : Time) :
    Integrable (primitive a T) P := by
  have hm : AEStronglyMeasurable (primitive a T) P :=
    ((stronglyAdapted_timeIntegral_of_progressive ha T).mono (F.le T)).aestronglyMeasurable
  refine Integrable.of_bound hm (C * (T : ℝ)) (ae_of_all _ fun ω => ?_)
  simpa [primitive, timeIntegral] using norm_timeIntegral_sub_le_of_progressive ha hC ω (bot_le : (0 : Time) ≤ T)

theorem BoundedItoData.density_progressive_bounded {Ω ι : Type} [m : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {F : Filtration Time m}
    {X : Process Ω (ι → ℝ)} {a : ι → Process Ω ℝ} {q : ι → ι → Process Ω ℝ} {K : Set (ι → ℝ)}
    (h : BoundedItoData P F X a q K) (hK : IsCompact K) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    IsStronglyProgressive F (itoDensity f X a q) ∧ ∃ C : ℝ, ∀ t ω, ‖itoDensity f X a q t ω‖ ≤ C := by
  let L (i : ι) : Process Ω ℝ := fun t ω => itoFirstOrder f (X t ω) i
  let W (i j : ι) : Process Ω ℝ := fun t ω => itoSecondOrder f (X t ω) i j
  have hp (V : (ι → ℝ) → ℝ) (hv : Continuous V) : IsStronglyProgressive F (fun t ω => V (X t ω)) :=
    (show StronglyAdapted F (fun t ω => V (X t ω)) from fun t => hv.comp_stronglyMeasurable (h.state_adapted t)).isStronglyProgressive_of_continuous
      (fun ω => hv.comp (h.state_continuous ω))
  have hL (i : ι) := (hp _ (continuous_itoFirstOrder hf i)).mul (h.drift_progressive i)
  have hW (i j : ι) := (hp _ (continuous_itoSecondOrder hf i j)).mul (h.covariance_progressive i j)
  constructor
  · intro t
    unfold itoDensity itoGenerator
    exact (Finset.stronglyMeasurable_fun_sum _ (fun i _ => hL i t)).add
      ((Finset.stronglyMeasurable_fun_sum _ (fun i _ =>
        Finset.stronglyMeasurable_fun_sum _ (fun j _ => hW i j t))).const_mul (1 / 2))
  · choose Cl hCl using fun i => hK.exists_bound_of_continuousOn (continuous_itoFirstOrder hf i).continuousOn
    choose Cw hCw using fun i j => hK.exists_bound_of_continuousOn (continuous_itoSecondOrder hf i j).continuousOn
    obtain ⟨Ca, hCa⟩ := h.drift_bounded
    obtain ⟨Cq, hCq⟩ := h.covariance_bounded
    refine ⟨(∑ i, max (Cl i) 0 * Ca) + (1 / 2 : ℝ) * ∑ i, ∑ j, max (Cw i j) 0 * Cq, ?_⟩
    intro t ω
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_mul ((hCl i _ (h.state_mem t ω)).trans (le_max_left _ _)) (hCa i t ω)
        (norm_nonneg _) (le_max_right _ _)
    · rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))) (by norm_num)
      rw [norm_mul]
      exact mul_le_mul ((hCw i j _ (h.state_mem t ω)).trans (le_max_left _ _)) (hCq i j t ω)
        (norm_nonneg _) (le_max_right _ _)

/-- A bounded stopped Itô test at a fixed terminal time, tested on every
initial event of the given filtration. -/
theorem setIntegral_itoResidual_eq_zero {Ω ι : Type} [m : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m}
    {X : Process Ω (ι → ℝ)} {a : ι → Process Ω ℝ} {q : ι → ι → Process Ω ℝ} {K : Set (ι → ℝ)}
    (h : BoundedItoData P F X a q K) (hK : IsCompact K) (hKc : Convex ℝ K)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (T : Time) {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    (∫ ω in A, itoResidual f X a q T ω ∂P) = 0 := by
  let Y (i : ι) : Process Ω ℝ := fun t ω => X t ω i
  let M (i : ι) := coordinateResidual X a i
  let D (i : ι) := primitive (a i)
  let B (i j : ι) := primitive (q i j)
  let L (i : ι) : Process Ω ℝ := fun t ω => itoFirstOrder f (X t ω) i
  let W (i j : ι) : Process Ω ℝ := fun t ω => itoSecondOrder f (X t ω) i j
  have hXa := h.state_adapted
  have hYa (i : ι) : StronglyAdapted F (Y i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hMa (i : ι) := (h.martingale i).stronglyAdapted
  have hDa (i : ι) : StronglyAdapted F (D i) := stronglyAdapted_timeIntegral_of_progressive (h.drift_progressive i)
  have hBa (i j : ι) : StronglyAdapted F (B i j) :=
    stronglyAdapted_timeIntegral_of_progressive (h.covariance_progressive i j)
  have hsplit (i : ι) (t : Time) (ω : Ω) : Y i t ω = Y i 0 ω + M i t ω + D i t ω := by
    simp only [Y, M, D, coordinateResidual]
    ring
  obtain ⟨Ca, hCa⟩ := h.drift_bounded
  obtain ⟨Cq, hCq⟩ := h.covariance_bounded
  obtain ⟨Cm, hCm⟩ := h.martingale_bounded
  obtain ⟨Cb, hCb⟩ := h.bracket_bounded
  let C := max Cm 0
  let J := max Cb 0
  have hC : 0 ≤ C := le_max_right _ _
  have hJ : 0 ≤ J := le_max_right _ _
  have hMb (i : ι) (t : Time) (ω : Ω) : ‖M i t ω‖ ≤ C := (hCm i t ω).trans (le_max_left _ _)
  have hBb (i j : ι) (t : Time) (ω : Ω) : ‖B i j t ω‖ ≤ J := (hCb i j t ω).trans (le_max_left _ _)
  obtain ⟨U, hU⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hYb (i : ι) (t : Time) (ω : Ω) : ‖Y i t ω‖ ≤ U :=
    (norm_le_pi_norm (X t ω) i).trans (hU _ (h.state_mem t ω))
  have hDb (i : ι) (t : Time) (ω : Ω) : ‖D i t ω‖ ≤ 2 * U + C := by
    have he : D i t ω = (Y i t ω - Y i 0 ω) - M i t ω := by linarith [hsplit i t ω]
    rw [he]
    exact (norm_sub_le _ _).trans (by
      linarith [norm_sub_le (Y i t ω) (Y i 0 ω), hYb i t ω, hYb i 0 ω, hMb i t ω])
  have hDl (i : ι) (ω : Ω) (s t : Time) := primitive_lipschitz (h.drift_progressive i) (hCa i) ω s t
  have hBl (i j : ι) (ω : Ω) (s t : Time) := primitive_lipschitz (h.covariance_progressive i j) (hCq i j) ω s t
  have hMe (i : ι) (t : Time) : ∀ᵐ ω ∂P, |M i t ω| ≤ C :=
    ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hMb i t ω
  have hBe (i j : ι) (t : Time) : ∀ᵐ ω ∂P, |B i j t ω| ≤ J :=
    ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hBb i j t ω
  have hMc (i : ι) : ∀ᵐ ω ∂P, Continuous (fun t => M i t ω) := ae_of_all _ fun ω => by
    have hd : LipschitzWith Ca.toNNReal (fun t => D i t ω) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [Real.dist_eq, NNReal.dist_eq]
      exact (hDl i ω t s).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
    exact (((continuous_apply i).comp (h.state_continuous ω)).sub continuous_const).sub hd.continuous
  have hqa (i : ι) : TendstoInMeasure P (squaredMesh (M i) T) atTop (fun ω => B i i T ω - B i i 0 ω) :=
    martingale_quadratic_mesh_tendstoInMeasure (h.martingale i) (h.compensated i i) T (hMc i) hC hJ
      (hMe i) (hBe i i) (fun s t => ae_of_all _ fun ω => hBl i i ω s t)
  have hLa (i : ι) : StronglyAdapted F (L i) := fun t =>
    (continuous_itoFirstOrder hf i).comp_stronglyMeasurable (hXa t)
  have hWa (i j : ι) : StronglyAdapted F (W i j) := fun t =>
    (continuous_itoSecondOrder hf i j).comp_stronglyMeasurable (hXa t)
  have hLc (i : ι) (ω : Ω) : Continuous (fun t => L i t ω) :=
    (continuous_itoFirstOrder hf i).comp (h.state_continuous ω)
  have hWc (i j : ι) (ω : Ω) : Continuous (fun t => W i j t ω) :=
    (continuous_itoSecondOrder hf i j).comp (h.state_continuous ω)
  have hglob {V : Process Ω ℝ} (hv : StronglyAdapted F V) (t : Time) := (hv t).mono (F.le t)
  have hXglob (t : Time) : StronglyMeasurable (X t) := (hXa t).mono (F.le t)
  choose Hl hHl using fun i => hK.exists_bound_of_continuousOn (continuous_itoFirstOrder hf i).continuousOn
  choose Hw hHw using fun i j => hK.exists_bound_of_continuousOn (continuous_itoSecondOrder hf i j).continuousOn
  have hLb (i : ι) (t : Time) (ω : Ω) : ‖L i t ω‖ ≤ max (Hl i) 0 :=
    (hHl i _ (h.state_mem t ω)).trans (le_max_left _ _)
  have hWb (i j : ι) (t : Time) (ω : Ω) : ‖W i j t ω‖ ≤ max (Hw i j) 0 :=
    (hHw i j _ (h.state_mem t ω)).trans (le_max_left _ _)
  let l (i : ι) := primitive (fun t ω => L i t ω * a i t ω) T
  let v (i j : ι) := primitive (fun t ω => W i j t ω * q i j t ω) T
  have hlp (i : ι) : IsStronglyProgressive F (fun t ω => L i t ω * a i t ω) :=
    ((hLa i).isStronglyProgressive_of_continuous (hLc i)).mul (h.drift_progressive i)
  have hvp (i j : ι) : IsStronglyProgressive F (fun t ω => W i j t ω * q i j t ω) :=
    ((hWa i j).isStronglyProgressive_of_continuous (hWc i j)).mul (h.covariance_progressive i j)
  have hlb (i : ι) (t : Time) (ω : Ω) : ‖L i t ω * a i t ω‖ ≤ max (Hl i) 0 * Ca := by
    rw [norm_mul]
    exact mul_le_mul (hLb i t ω) (hCa i t ω) (norm_nonneg _) (le_max_right _ _)
  have hvb (i j : ι) (t : Time) (ω : Ω) : ‖W i j t ω * q i j t ω‖ ≤ max (Hw i j) 0 * Cq := by
    rw [norm_mul]
    exact mul_le_mul (hWb i j t ω) (hCq i j t ω) (norm_nonneg _) (le_max_right _ _)
  have hlI (i : ι) : Integrable (l i) P := integrable_primitive (hlp i) (hlb i) T
  have hvI (i j : ι) : Integrable (v i j) P := integrable_primitive (hvp i j) (hvb i j) T
  have hLlim (i : ι) : Tendsto (fun n => ∫ ω in A, linearMesh (L i) (Y i) T n ω ∂P) atTop
      (𝓝 (∫ ω in A, l i ω ∂P)) := by
    have hp := weightedPrimitiveMeshSum_tendsto_setIntegral (P := P) (h.drift_progressive i)
      (hLc i) (hglob (hLa i)) (hCa i) (hLb i) T A
    refine hp.congr' (Eventually.of_forall fun n => ?_)
    exact (setIntegral_linearMesh_eq_drift (hLa i) (h.martingale i) (hDa i) (hsplit i)
      (hLb i) (hMb i) (hDb i) T n hA).symm
  have hXInt (i j : ι) (n : ℕ) : Integrable (bilinearMesh (W i j) (Y i) (Y j) T n) P :=
    integrable_bilinearMesh (fun t => (hglob (hWa i j) t).measurable)
      (fun t => (hglob (hYa i) t).measurable) (fun t => (hglob (hYa j) t).measurable)
      (hWb i j) (hYb i) (hYb j) T n
  have hWlim (i j : ι) : Tendsto (fun n => ∫ ω in A, bilinearMesh (W i j) (Y i) (Y j) T n ω ∂P) atTop
      (𝓝 (∫ ω in A, v i j ω ∂P)) := by
    have hp := weightedPrimitiveMeshSum_tendsto_setIntegral (P := P) (h.covariance_progressive i j)
      (hWc i j) (hglob (hWa i j)) (hCq i j) (hWb i j) T A
    have hd := tendsto_setIntegral_bilinearMesh_sub_martingale (hWa i j) (h.martingale i) (h.martingale j)
      (hYa i) (hYa j) (hsplit i) (hsplit j) (le_max_right _ _) hC hC (hWb i j) (hMb i) (hMb j)
      (ae_of_all _ (hDl i)) (ae_of_all _ (hDl j)) T (hqa i) (hqa j) A
    have hlim := hd.add hp
    rw [zero_add] at hlim
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    have hmI : Integrable (bilinearMesh (W i j) (M i) (M j) T n) P :=
      integrable_bilinearMesh (fun t => (hglob (hWa i j) t).measurable)
        (fun t => (hglob (hMa i) t).measurable) (fun t => (hglob (hMa j) t).measurable)
        (hWb i j) (hMb i) (hMb j) T n
    have he := setIntegral_bilinearMesh_eq_compensator (hWa i j) (h.martingale i) (h.martingale j)
      (h.compensated i j) (hBa i j) (hWb i j) (hMb i) (hMb j) (hBb i j) T n hA
    rw [integral_sub (hXInt i j n).integrableOn hmI.integrableOn]
    change _ + (∫ ω in A, linearMesh (W i j) (B i j) T n ω ∂P) = _
    rw [← he, sub_add_cancel]
  let R (n : ℕ) (ω : Ω) := vectorTaylorSum f (fun j => X (uniformItoTime T n j) ω) (n + 1)
  have hRq := vector_martingale_taylor_remainder_tendstoInMeasure hXa (ae_of_all _ h.state_continuous)
    (fun i => hsplit i) h.martingale (fun i => h.compensated i i) (fun _ => hC) (fun _ => hJ)
    hMe (fun i => hBe i i) (fun i s t => ae_of_all _ fun ω => hBl i i ω s t)
    (fun i => ae_of_all _ (hDl i)) f hf T
  let Uq := (Fintype.card ι : ℝ) * ∑ _ : ι, (128 * C ^ 4 + 8 * (Ca * (T : ℝ)) ^ 4)
  have hUq (n : ℕ) := integral_vector_quadratic_mesh_sq_le_of_lipschitz_drift hXa h.martingale
    (fun i => hsplit i) (fun _ => hC) hMe (fun i => ae_of_all _ (hDl i)) T n
  have hRlim : Tendsto (fun n => ∫ ω in A, R n ω ∂P) atTop (𝓝 0) :=
    tendsto_setIntegral_vectorTaylor_of_quadraticSecondMomentBound X hXglob f hf T hK hKc
      (ae_of_all _ fun ω t _ => h.state_mem t ω) (fun _ _ => rfl) (fun n => (hUq n).1)
      (D := Uq) (by dsimp [Uq]; positivity) (fun n => (hUq n).2) hRq A
  have hRi (n : ℕ) : Integrable (R n) P := by
    obtain ⟨Er, hEr⟩ := (hK.prod hK).exists_bound_of_continuousOn (vectorTaylorRemainder_continuous f hf).continuousOn
    apply integrable_finsetSum
    intro j _
    apply Integrable.of_bound ((vectorTaylorRemainder_continuous f hf).comp_stronglyMeasurable
      ((hXglob _).prodMk (hXglob _))).aestronglyMeasurable Er
    exact ae_of_all _ fun ω => hEr (X (uniformItoTime T n j) ω, X (uniformItoTime T n (j + 1)) ω)
      ⟨h.state_mem _ _, h.state_mem _ _⟩
  have hLi (n : ℕ) (i : ι) : Integrable (linearMesh (L i) (Y i) T n) P :=
    integrable_linearMesh (fun t => (hglob (hLa i) t).measurable)
      (fun t => (hglob (hYa i) t).measurable) (hLb i) (hYb i) T n
  have hTaylor (n : ℕ) (ω : Ω) : f (X T ω) - f (X 0 ω) =
      (∑ i, linearMesh (L i) (Y i) T n ω) +
        (1 / 2 : ℝ) * (∑ i, ∑ j, bilinearMesh (W i j) (Y i) (Y j) T n ω) + R n ω := by
    have ht := finite_vector_taylor_mesh_identity f (fun k => X (uniformItoTime T n k) ω) (n + 1)
    rw [uniformItoTime_last, uniformItoTime_zero, Finset.sum_comm] at ht
    have hw : (∑ k ∈ Finset.range (n + 1), ∑ i, ∑ j,
      (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
      (X (uniformItoTime T n (k + 1)) ω j - X (uniformItoTime T n k) ω j) *
      fderiv ℝ (fderiv ℝ f) (X (uniformItoTime T n k) ω) (Pi.single i 1) (Pi.single j 1)) =
      ∑ i, ∑ j, bilinearMesh (W i j) (Y i) (Y j) T n ω := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [bilinearMesh, W, Y, meshIncrement, itoSecondOrder, mul_comm]
    rw [hw] at ht
    simpa only [linearMesh, Y, L, meshIncrement, itoFirstOrder, R, mul_comm] using ht
  have hTe (n : ℕ) : (∫ ω in A, f (X T ω) - f (X 0 ω) ∂P) =
      (∑ i, ∫ ω in A, linearMesh (L i) (Y i) T n ω ∂P) +
        (1 / 2 : ℝ) * (∑ i, ∑ j, ∫ ω in A, bilinearMesh (W i j) (Y i) (Y j) T n ω ∂P) +
        ∫ ω in A, R n ω ∂P := by
    have hlI' : Integrable (fun ω => ∑ i, linearMesh (L i) (Y i) T n ω) (P.restrict A) :=
      integrable_finsetSum _ (fun i _ => (hLi n i).integrableOn)
    have hvI' (i : ι) : Integrable (fun ω => ∑ j, bilinearMesh (W i j) (Y i) (Y j) T n ω) (P.restrict A) :=
      integrable_finsetSum _ (fun j _ => (hXInt i j n).integrableOn)
    have hwI : Integrable (fun ω => ∑ i, ∑ j, bilinearMesh (W i j) (Y i) (Y j) T n ω) (P.restrict A) :=
      integrable_finsetSum _ (fun i _ => hvI' i)
    have hwI' : Integrable (fun ω => (1 / 2 : ℝ) * ∑ i, ∑ j,
        bilinearMesh (W i j) (Y i) (Y j) T n ω) (P.restrict A) := hwI.const_mul (1 / 2)
    have hboth : Integrable (fun ω => (∑ i, linearMesh (L i) (Y i) T n ω) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, bilinearMesh (W i j) (Y i) (Y j) T n ω) (P.restrict A) := hlI'.add hwI'
    simp_rw [hTaylor n]
    rw [integral_add hboth (hRi n).integrableOn,
      integral_add hlI' hwI', integral_const_mul,
      integral_finsetSum _ (fun i _ => (hLi n i).integrableOn), integral_finsetSum _ (fun i _ => hvI' i)]
    simp_rw [integral_finsetSum _ (fun j _ => (hXInt _ j n).integrableOn)]
  have hconv := ((tendsto_finsetSum Finset.univ (fun i _ => hLlim i)).add
    ((tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ (fun j _ => hWlim i j))).const_mul
      (1 / 2 : ℝ))).add hRlim
  simp only [add_zero] at hconv
  have hlimit := tendsto_nhds_unique (tendsto_const_nhds.congr (fun n => hTe n)) hconv
  have hP (ω : Ω) : primitive (itoDensity f X a q) T ω =
      (∑ i, l i ω) + (1 / 2 : ℝ) * ∑ i, ∑ j, v i j ω := by
    let b (i : ι) (r : ℝ) := L i r.toNNReal ω * a i r.toNNReal ω
    let c (i j : ι) (r : ℝ) := W i j r.toNNReal ω * q i j r.toNNReal ω
    have hb (i : ι) : IntervalIntegrable (b i) volume 0 T :=
      intervalIntegrable_progressive_fiber (hlp i) (hlb i) ω 0 (T : ℝ)
    have hc (i j : ι) : IntervalIntegrable (c i j) volume 0 T :=
      intervalIntegrable_progressive_fiber (hvp i j) (hvb i j) ω 0 (T : ℝ)
    have hbs : IntervalIntegrable (fun r : ℝ => ∑ i, b i r) volume 0 T := by
      convert IntervalIntegrable.sum Finset.univ (fun i _ => hb i) using 1
      funext r
      rw [Finset.sum_apply]
    have hcs (i : ι) : IntervalIntegrable (fun r : ℝ => ∑ j, c i j r) volume 0 T := by
      convert IntervalIntegrable.sum Finset.univ (fun j _ => hc i j) using 1
      funext r
      rw [Finset.sum_apply]
    have hct : IntervalIntegrable (fun r : ℝ => (1 / 2 : ℝ) * ∑ i, ∑ j, c i j r) volume 0 T := by
      simpa only [Finset.sum_apply] using (IntervalIntegrable.sum Finset.univ (fun i _ => hcs i)).const_mul (1 / 2)
    change (∫ r in (0 : ℝ)..(T : ℝ), (∑ i, b i r) + (1 / 2 : ℝ) * ∑ i, ∑ j, c i j r) = _
    rw [intervalIntegral.integral_add hbs hct, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun i _ => hb i),
      intervalIntegral.integral_finsetSum (fun i _ => hcs i)]
    simp_rw [intervalIntegral.integral_finsetSum (fun j _ => hc _ j)]
    rfl
  have hden := h.density_progressive_bounded hK hf
  obtain ⟨Cd, hCd⟩ := hden.2
  have hfI (t : Time) : Integrable (fun ω => f (X t ω)) P := by
    obtain ⟨U, hU⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
    exact Integrable.of_bound (hf.continuous.comp_stronglyMeasurable (hXglob t)).aestronglyMeasurable U
      (ae_of_all _ fun ω => hU _ (h.state_mem t ω))
  have hfD : Integrable (fun ω => f (X T ω) - f (X 0 ω)) P := (hfI T).sub (hfI 0)
  unfold itoResidual
  rw [integral_sub hfD.integrableOn (integrable_primitive hden.1 hCd T).integrableOn]
  rw [hlimit]
  have hlI' : Integrable (fun ω => ∑ i, l i ω) (P.restrict A) :=
    integrable_finsetSum _ (fun i _ => (hlI i).integrableOn)
  have hvI' (i : ι) : Integrable (fun ω => ∑ j, v i j ω) (P.restrict A) :=
    integrable_finsetSum _ (fun j _ => (hvI i j).integrableOn)
  have hwI : Integrable (fun ω => ∑ i, ∑ j, v i j ω) (P.restrict A) :=
    integrable_finsetSum _ (fun i _ => hvI' i)
  have hwI' : Integrable (fun ω => (1 / 2 : ℝ) * ∑ i, ∑ j, v i j ω) (P.restrict A) :=
    hwI.const_mul (1 / 2)
  simp_rw [hP]
  rw [integral_add hlI' hwI', integral_const_mul,
    integral_finsetSum _ (fun i _ => (hlI i).integrableOn), integral_finsetSum _ (fun i _ => hvI' i)]
  simp_rw [integral_finsetSum _ (fun j _ => (hvI _ j).integrableOn)]
  exact sub_self _

end LaguerrePolyaEvolutions
