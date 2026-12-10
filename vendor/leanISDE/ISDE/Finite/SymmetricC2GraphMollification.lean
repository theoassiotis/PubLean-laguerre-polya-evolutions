import ISDE.Finite.SymmetricCoreTests
import ISDE.Finite.SymmetricMartingaleBoundaryJets

/-! Approximation of the finite positive generator graph by mollifying
compactly supported symmetric C² tests. -/

open Filter Function Finset MeasureTheory Set Topology
open scoped ContDiff Convolution Interval Pointwise Topology ZeroAtInfty

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

/-- The formal generator on symmetric C² functions is local, including at
coincident coordinates. -/
theorem symmetricGeneratorExtension_congr_of_eventuallyEq (η : ℝ)
    {u v : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    (hvS : ∀ (σ : Equiv.Perm (Fin N)) z, v (z ∘ σ) = v z)
    {z : Fin N → ℝ} (h : u =ᶠ[𝓝 z] v) :
    symmetricGeneratorExtension η u z = symmetricGeneratorExtension η v z := by
  rw [symmetricGeneratorExtension_eq_jets η hu huS,
    symmetricGeneratorExtension_eq_jets η hv hvS]
  simp only [vectorPartial, vectorSecondPartial, h.fderiv_eq, h.fderiv.fderiv_eq]

/-- A pointwise bound on the closed chamber bounds the C₀ norm. -/
theorem finiteChamberC0_norm_le_of_pointwise {f : C₀(WFin N, ℝ)} (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ z, ‖f z‖ ≤ a) : ‖f‖ ≤ a := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le ha).mpr h

private theorem fderiv_sub_rows
    {u v : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    fderiv ℝ (fun x => u x - v x) = fun x => fderiv ℝ u x - fderiv ℝ v x := by
  funext x
  exact ((hu.differentiable (by simp) x).hasFDerivAt.sub
    (hv.differentiable (by simp) x).hasFDerivAt).fderiv

private theorem second_fderiv_sub_rows
    {u v : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    fderiv ℝ (fderiv ℝ (fun x => u x - v x)) =
      fun x => fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x := by
  rw [fderiv_sub_rows hu hv]
  funext x
  have hu₁ : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hv₁ : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  exact ((hu₁.differentiable one_ne_zero x).hasFDerivAt.sub
    (hv₁.differentiable one_ne_zero x).hasFDerivAt).fderiv

private theorem symmetricGeneratorExtension_sub (η : ℝ)
    {u v : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    (hvS : ∀ (σ : Equiv.Perm (Fin N)) z, v (z ∘ σ) = v z) (z : Fin N → ℝ) :
    symmetricGeneratorExtension η (fun z => u z - v z) z =
      symmetricGeneratorExtension η u z - symmetricGeneratorExtension η v z := by
  have hs (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : u (x ∘ σ) - v (x ∘ σ) = u x - v x := by
    rw [huS, hvS]
  have h₁ := continuous_symmetricGeneratorExtension η _ (hu.sub hv)
  have h₂ := (continuous_symmetricGeneratorExtension η u hu).sub (continuous_symmetricGeneratorExtension η v hv)
  apply congrFun (Measure.eq_of_ae_eq (μ := volume) ?_ h₁ h₂) z
  have hInj : ∀ᵐ x : Fin N → ℝ ∂volume, Function.Injective x := by
    rw [volume_pi]
    exact InterlacingDiffusions.ae_injective_tuple volume N
  filter_upwards [hInj] with x hx
  simp only [Pi.sub_apply]
  rw [symmetricGeneratorExtension_eq_unscaledInteractingGenerator η _ (hu.sub hv) hs x hx,
    symmetricGeneratorExtension_eq_unscaledInteractingGenerator η u hu huS x hx,
    symmetricGeneratorExtension_eq_unscaledInteractingGenerator η v hv hvS x hx]
  unfold unscaledInteractingGenerator
  rw [← Finset.sum_sub_distrib]
  simp_rw [← endpoint_vectorPartial_line N _ _ _ (((hu.sub hv).differentiable (by simp)).differentiableAt),
    ← endpoint_vectorSecondPartial_line N _ (hu.sub hv),
    ← endpoint_vectorPartial_line N _ _ _ ((hu.differentiable (by simp)).differentiableAt),
    ← endpoint_vectorSecondPartial_line N _ hu,
    ← endpoint_vectorPartial_line N _ _ _ ((hv.differentiable (by simp)).differentiableAt),
    ← endpoint_vectorSecondPartial_line N _ hv,
    vectorPartial, vectorSecondPartial]
  rw [second_fderiv_sub_rows hu hv, fderiv_sub_rows hu hv]
  simp only [sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem norm_hessian_apply_le {q : (Fin N → ℝ) → ℝ}
    {z a b : Fin N → ℝ} {δ : ℝ} (hq : ‖fderiv ℝ (fderiv ℝ q) z‖ ≤ δ) :
    ‖fderiv ℝ (fderiv ℝ q) z a b‖ ≤ δ * ‖a‖ * ‖b‖ := by
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ q) z a‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ q) z‖ * ‖a‖) * ‖b‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) (norm_nonneg _)

private theorem fderiv_vectorPartial_difference
    {q : (Fin N → ℝ) → ℝ} (hq : ContDiff ℝ 2 q) (i j : Fin N) (y d : Fin N → ℝ) :
    fderiv ℝ (fun z => vectorPartial q i z - vectorPartial q j z) y d =
      fderiv ℝ (fderiv ℝ q) y d (Pi.single i 1) -
        fderiv ℝ (fderiv ℝ q) y d (Pi.single j 1) := by
  have h := (hq.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
  have hD (k : Fin N) := h.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single k (1:ℝ)) y)
  rw [show fderiv ℝ (fun z => vectorPartial q i z - vectorPartial q j z) y = _
    from ((hD i).sub (hD j)).fderiv]
  simp

private theorem norm_hadamard_le_of_uniform_hessian {q : (Fin N → ℝ) → ℝ}
    (hq : ContDiff ℝ 2 q) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ z, ‖fderiv ℝ (fderiv ℝ q) z‖ ≤ δ)
    (z : Fin N → ℝ) (i j : Fin N) :
    ‖coordinateHadamardQuotient (fun z => vectorPartial q i z - vectorPartial q j z) i j z‖ ≤ 2 * δ := by
  let d := coordinateDifferenceDirection i j
  have hd : ‖d‖ ≤ 2 := by
    unfold d coordinateDifferenceDirection
    exact (norm_sub_le _ _).trans_eq (by simp [Pi.norm_single]; norm_num)
  have he (k : Fin N) (w : Fin N → ℝ) :
      ‖fderiv ℝ (fderiv ℝ q) w d (Pi.single k 1)‖ ≤ δ * 2 := by
    apply (norm_hessian_apply_le (h w)).trans
    rw [Pi.norm_single, norm_one, mul_one]
    exact mul_le_mul_of_nonneg_left hd hδ
  have hnorm (w : Fin N → ℝ) :
      ‖fderiv ℝ (fun x => vectorPartial q i x - vectorPartial q j x) w d‖ ≤ 4 * δ := by
    rw [fderiv_vectorPartial_difference hq]
    exact (norm_sub_le _ _).trans ((add_le_add (he i w) (he j w)).trans_eq (by ring))
  unfold coordinateHadamardQuotient
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := 4 * δ)
    (f := fun t => fderiv ℝ (fun x => vectorPartial q i x - vectorPartial q j x)
      (coordinateAverage i j z + t • (z - coordinateAverage i j z)) d)
    (fun _ _ => hnorm _)
  simp only [sub_zero, abs_one, mul_one] at hI
  exact (mul_le_mul_of_nonneg_left hI (by norm_num)).trans_eq (by ring)

private noncomputable def orbitGeneratorDerivativeBound (η R : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * (R^2 / 2 + (‖η‖ / 2) * R + 1 / 2) + (N : ℝ)^2 * (2 * R^2)

private theorem orbitGeneratorDerivativeBound_nonneg (η R : ℝ) (hR : 0 ≤ R) (N : ℕ) :
    0 ≤ orbitGeneratorDerivativeBound η R N := by unfold orbitGeneratorDerivativeBound; positivity

private theorem norm_generator_le_of_uniform_derivatives (η : ℝ)
    {q : (Fin N → ℝ) → ℝ} (hq : ContDiff ℝ 2 q) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (h₁ : ∀ y, ‖fderiv ℝ q y‖ ≤ δ) (h₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ q) y‖ ≤ δ)
    {z : Fin N → ℝ} (hz : ‖z‖ ≤ R) :
    ‖symmetricGeneratorExtension η q z‖ ≤ orbitGeneratorDerivativeBound η R N * δ := by
  have hzi (i : Fin N) : ‖z i‖ ≤ R := (norm_le_pi_norm z i).trans hz
  have hP (i : Fin N) : ‖vectorPartial q i z‖ ≤ δ := by
    unfold vectorPartial
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    simpa only [Pi.norm_single, norm_one, mul_one] using h₁ z
  have hS (i : Fin N) : ‖vectorSecondPartial q i i z‖ ≤ δ := by
    unfold vectorSecondPartial
    simpa only [Pi.norm_single, norm_one, mul_one] using norm_hessian_apply_le
      (a := Pi.single i (1:ℝ)) (b := Pi.single i (1:ℝ)) (h₂ z)
  let α := R^2 / 2 + (‖η‖ / 2) * R + 1 / 2
  let β := 2 * R^2
  have hreg (i : Fin N) :
      ‖(z i)^2 / 2 * vectorSecondPartial q i i z +
        (-(η/2)*z i + 1/2) * vectorPartial q i z‖ ≤ α * δ := by
    have hcoef₂ : ‖(z i)^2 / 2‖ ≤ R^2 / 2 := by
      rw [norm_div, norm_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hzi i) _) (by norm_num)
    have hcoef₁ : ‖-(η/2)*z i + 1/2‖ ≤ (‖η‖/2)*R + 1/2 := by
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_neg, norm_div, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hzi i) (by positivity)) le_rfl
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact (add_le_add
      (mul_le_mul hcoef₂ (hS i) (norm_nonneg _) (by positivity))
      (mul_le_mul hcoef₁ (hP i) (norm_nonneg _) (by positivity))).trans_eq (by dsimp [α]; ring)
  have hpair (i j : Fin N) :
      ‖z i * z j *
        coordinateHadamardQuotient (fun x => vectorPartial q i x - vectorPartial q j x) i j z‖ ≤ β * δ := by
    simp only [norm_mul]
    have hh := norm_hadamard_le_of_uniform_hessian hq hδ h₂ z i j
    refine (mul_le_mul (mul_le_mul (hzi i) (hzi j) (norm_nonneg _) hR) hh (norm_nonneg _)
      (mul_nonneg hR hR)).trans_eq ?_
    dsimp [β]
    ring
  unfold symmetricGeneratorExtension
  apply (norm_add_le _ _).trans
  calc
    _ ≤ (∑ i : Fin N, α * δ) + ∑ i : Fin N, ∑ j ∈ univ.filter (i < ·), β * δ := by
      apply add_le_add
      · exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => hreg i)
      · apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro i _
        exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => hpair i j)
    _ ≤ (∑ i : Fin N, α * δ) + ∑ _i : Fin N, (N : ℝ) * (β * δ) := by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro i _
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by dsimp [β]; positivity)
      exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (by simp))
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold orbitGeneratorDerivativeBound α β
      ring

private theorem symmetricGeneratorExtension_const (η c : ℝ) (z : Fin N → ℝ) :
    symmetricGeneratorExtension η (fun _ => c) z = 0 := by
  rw [symmetricGeneratorExtension_eq_jets η contDiff_const (fun _ _ => rfl)]
  simp [vectorPartial, vectorSecondPartial]

private theorem symmetricGeneratorExtension_eq_zero_of_notMem_tsupport (η : ℝ)
    {q : (Fin N → ℝ) → ℝ} (hq : ContDiff ℝ 2 q)
    (hqS : ∀ (σ : Equiv.Perm (Fin N)) y, q (y ∘ σ) = q y) {z : Fin N → ℝ}
    (hz : z ∉ tsupport q) :
    symmetricGeneratorExtension η q z = 0 := by
  have hq0 : q =ᶠ[𝓝 z] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hz
  rw [symmetricGeneratorExtension_congr_of_eventuallyEq η hq contDiff_const
    hqS (fun _ _ => rfl) hq0, symmetricGeneratorExtension_const]

private theorem support_rowMollifier_subset_unitBall (N n : ℕ) :
    support (rowMollifier N n) ⊆ Metric.ball 0 1 := by
  apply (support_rowMollifier_subset N n).trans (Metric.ball_subset_ball ?_)
  change 1 / ((n : ℝ) + 1) ≤ 1
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem exists_common_radius_support_rowMollify {f : (Fin N → ℝ) → ℝ}
    (hfK : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ tsupport f ⊆ Metric.closedBall 0 R ∧
      ∀ n, tsupport (rowMollify n f) ⊆ Metric.closedBall 0 R := by
  obtain ⟨A,hA⟩ := hfK.isCompact.bddAbove_image continuous_norm.continuousOn
  let R := max A 0 + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨R, hR, ?_, fun n => ?_⟩
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hA (mem_image_of_mem _ hz)).trans (by dsimp [R]; linarith [le_max_left A 0])
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    have hs : support (rowMollify n f) ⊆ support (rowMollifier N n) + support f :=
      support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp (hs hz)
    have hx' : ‖x‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp (support_rowMollifier_subset_unitBall N n hx))
    have hy' : ‖y‖ ≤ A := hA (mem_image_of_mem _ (subset_tsupport _ hy))
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (by dsimp [R]; linarith [le_max_left A 0])

private theorem eventually_norm_sub_lt_of_uniform {E V : Type*} [NormedAddCommGroup V]
    {F : ℕ → E → V} {f : E → V} (h : TendstoUniformly F f atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, ‖F n z - f z‖ < ε := by
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with n hn z
  simpa only [dist_eq_norm, norm_sub_rev] using hn z

set_option maxHeartbeats 1400000 in
/-- The generator of the symmetric row mollification converges uniformly
on the whole ambient space. Both signed and positive restrictions can
use this estimate. -/
theorem tendstoUniformly_symmetricGeneratorExtension_rowMollify (η : ℝ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfS : ∀ (σ : Equiv.Perm (Fin N)) y, f (y ∘ σ) = f y)
    (hfK : HasCompactSupport f) :
    TendstoUniformly (fun n => symmetricGeneratorExtension η (rowMollify n f))
      (symmetricGeneratorExtension η f) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨R,hR,hfR,hFR⟩ := exists_common_radius_support_rowMollify hfK
  let C := orbitGeneratorDerivativeBound η R N
  have hC : 0 ≤ C := orbitGeneratorDerivativeBound_nonneg η R hR N
  let δ := ε / (2 * (1 + C))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδC : δ * (1+C) = ε/2 := by dsimp [δ]; field_simp
  have hδL : C * δ ≤ ε/2 := by
    rw [← hδC, mul_comm C δ]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  let F (n : ℕ) := rowMollify n f
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD₂f : Continuous (fderiv ℝ (fderiv ℝ f)) := hDf.continuous_fderiv one_ne_zero
  have hDK : HasCompactSupport (fderiv ℝ f) := hfK.fderiv ℝ
  have hD₂K : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) := hDK.fderiv ℝ
  have hD (n : ℕ) : fderiv ℝ (F n) = rowMollify n (fderiv ℝ f) := fderiv_rowMollify n hf₁ hfK
  have hD₂ (n : ℕ) : fderiv ℝ (fderiv ℝ (F n)) = rowMollify n (fderiv ℝ (fderiv ℝ f)) := by
    rw [hD, fderiv_rowMollify n hDf hDK]
  have hF₁ : TendstoUniformly (fun n => fderiv ℝ (F n)) (fderiv ℝ f) atTop := by
    rw [show (fun n => fderiv ℝ (F n)) = (fun n => rowMollify n (fderiv ℝ f)) from funext hD]
    exact tendstoUniformly_rowMollify (fderiv ℝ f) hDf.continuous hDK
  have hF₂ : TendstoUniformly (fun n => fderiv ℝ (fderiv ℝ (F n))) (fderiv ℝ (fderiv ℝ f)) atTop := by
    rw [show (fun n => fderiv ℝ (fderiv ℝ (F n))) =
      (fun n => rowMollify n (fderiv ℝ (fderiv ℝ f))) from funext hD₂]
    exact tendstoUniformly_rowMollify (fderiv ℝ (fderiv ℝ f)) hD₂f hD₂K
  have hFirstApprox := eventually_norm_sub_lt_of_uniform
    (V := (Fin N → ℝ) →L[ℝ] ℝ) hF₁ hδ
  have hSecondApprox := eventually_norm_sub_lt_of_uniform
    (V := (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ) hF₂ hδ
  filter_upwards [hFirstApprox, hSecondApprox] with n hfirst hsecond z
  rw [dist_eq_norm, norm_sub_rev]
  have hF : ContDiff ℝ ∞ (F n) := contDiff_rowMollify n hf.continuous
  have hFS (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ) : F n (y ∘ σ) = F n y :=
    rowMollify_perm n hf.continuous hfS σ y
  have hF₂' : ContDiff ℝ 2 (F n) := hF.of_le (by simp)
  let q (y : Fin N → ℝ) := F n y - f y
  have hq : ContDiff ℝ 2 q := hF₂'.sub hf
  have hqS (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ) : q (y ∘ σ) = q y := by
    simp [q,hFS,hfS]
  have hqR : tsupport q ⊆ Metric.closedBall 0 R := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    by_contra h
    have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport (fun hz => h (hfR hz))
    have hFz : F n z = 0 := image_eq_zero_of_notMem_tsupport (fun hz => h (hFR n hz))
    exact hz (by simp [q,hfz,hFz])
  have hL (z : Fin N → ℝ) : ‖symmetricGeneratorExtension η q z‖ ≤ C * δ := by
    by_cases hz : ‖z‖ ≤ R
    · apply norm_generator_le_of_uniform_derivatives η hq hR hδ.le _ _ hz
      · intro y
        change ‖fderiv ℝ (fun x => F n x - f x) y‖ ≤ δ
        rw [fderiv_sub_rows hF₂' hf]
        exact (hfirst y).le
      · intro y
        change ‖fderiv ℝ (fderiv ℝ (fun x => F n x - f x)) y‖ ≤ δ
        rw [second_fderiv_sub_rows hF₂' hf]
        exact (hsecond y).le
    · have h : z ∉ tsupport q := fun hz' => hz (by simpa only [Metric.mem_closedBall, dist_zero_right] using hqR hz')
      rw [symmetricGeneratorExtension_eq_zero_of_notMem_tsupport η hq hqS h,norm_zero]
      positivity
  rw [← symmetricGeneratorExtension_sub η hF₂' hf hFS hfS]
  exact (hL z).trans_lt (hδL.trans_lt (half_lt_self hε))

/-- A compactly supported symmetric C² test is approximated in the finite
generator graph norm by the smooth symmetric compactly supported tests. -/
theorem exists_symmetricCore_graph_mollification_C2 (η : ℝ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfS : ∀ (σ : Equiv.Perm (Fin N)) y, f (y ∘ σ) = f y)
    (hfK : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : (Fin N → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F)
        (hFS : ∀ (σ : Equiv.Perm (Fin N)) y, F (y ∘ σ) = F y) (hFK : HasCompactSupport F),
      ‖finiteSymmetricTestC0 F hF.continuous hFK - finiteSymmetricTestC0 f hf.continuous hfK‖ < ε ∧
      ‖symmetricGeneratorC0 η F (hF.of_le (by simp)) hFS hFK -
        symmetricGeneratorC0 η f hf hfS hfK‖ < ε := by
  have hV := eventually_norm_sub_lt_of_uniform (tendstoUniformly_rowMollify f hf.continuous hfK)
    (half_pos hε)
  have hG := eventually_norm_sub_lt_of_uniform
    (tendstoUniformly_symmetricGeneratorExtension_rowMollify η hf hfS hfK) (half_pos hε)
  obtain ⟨n, hv, hg⟩ := (hV.and hG).exists
  let F := rowMollify n f
  have hF : ContDiff ℝ ∞ F := contDiff_rowMollify n hf.continuous
  have hFS := rowMollify_perm n hf.continuous hfS
  have hFK := hasCompactSupport_rowMollify n hfK
  refine ⟨F, hF, hFS, hFK, ?_, ?_⟩
  · refine (finiteChamberC0_norm_le_of_pointwise (ε / 2) (half_pos hε).le
      (fun z => (hv z.val).le)).trans_lt (half_lt_self hε)
  · refine (finiteChamberC0_norm_le_of_pointwise (ε / 2) (half_pos hε).le
      (fun z => (hg z.val).le)).trans_lt (half_lt_self hε)

end ISDE.Finite
