import ISDE.Finite.HuaPickrellSymmetricDynkin
import ISDE.Finite.SymmetricOrbitCutoff
import ISDE.Intertwiners.OrbitGraphCore

/-! Graph approximation of the signed finite generator in the smooth symmetric
core of Theorem 5.3 in arXiv:2408.00717v2. -/

open Filter Finset Function MeasureTheory Set Topology
open scoped ContDiff Convolution NNReal Topology ZeroAtInfty

namespace ISDE.Finite

open LaguerreGeneral.Internal
open OrbitalBeta.Draft

variable {N : ℕ}

private theorem contDiff_comp_translate {f : (Fin N → ℝ) → ℝ} {k : ℕ∞ω}
    (hf : ContDiff ℝ k f) (c : ℝ) : ContDiff ℝ k (f ∘ signedRowTranslate c) :=
  hf.comp (contDiff_id.add contDiff_const)

private theorem perm_comp_translate {f : (Fin N → ℝ) → ℝ}
    (hf : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x) (c : ℝ)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    (f ∘ signedRowTranslate c) (x ∘ σ) = (f ∘ signedRowTranslate c) x :=
  hf σ (signedRowTranslate c x)

private theorem signedRowTranslate_neg_cancel (c : ℝ) (x : Fin N → ℝ) :
    signedRowTranslate (-c) (signedRowTranslate c x) = x := by
  funext i
  simp [signedRowTranslate]

private theorem vectorPartial_comp_translate {f : (Fin N → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (c : ℝ) (i : Fin N) (x : Fin N → ℝ) :
    vectorPartial (f ∘ signedRowTranslate c) i x =
      vectorPartial f i (signedRowTranslate c x) := by
  have hc : HasFDerivAt (signedRowTranslate c) (ContinuousLinearMap.id ℝ (Fin N → ℝ)) x :=
    (hasFDerivAt_id x).add_const (fun _ => c)
  have hd := (((hf.differentiable (by norm_num) (signedRowTranslate c x)).hasFDerivAt).comp
    x hc).fderiv
  simp only [vectorPartial, hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]

private theorem shift_generator_mul (η c : ℝ)
    {u v : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    (hvS : ∀ (σ : Equiv.Perm (Fin N)) z, v (z ∘ σ) = v z) (z : Fin N → ℝ) :
    let L (f : (Fin N → ℝ) → ℝ) :=
      symmetricGeneratorExtension η (f ∘ signedRowTranslate (-c)) (signedRowTranslate c z)
    L (fun y => u y * v y) = u z * L v + v z * L u +
      ∑ i, (signedRowTranslate c z i * vectorPartial u i z) *
        (signedRowTranslate c z i * vectorPartial v i z) := by
  dsimp only
  have hprod : (fun y => u y * v y) ∘ signedRowTranslate (-c) =
      fun y => (u ∘ signedRowTranslate (-c)) y * (v ∘ signedRowTranslate (-c)) y := rfl
  rw [hprod, symmetricGeneratorExtension_mul η (contDiff_comp_translate hu (-c))
    (contDiff_comp_translate hv (-c)) (perm_comp_translate huS (-c)) (perm_comp_translate hvS (-c))]
  simp only [vectorPartial_comp_translate hu, vectorPartial_comp_translate hv,
    Function.comp_apply, signedRowTranslate_neg_cancel]

/-- The signed differential product identity on all rows, including ties. -/
theorem huaPickrellSymmetricGeneratorExtension_mul (s : ℂ)
    {u v : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    (hvS : ∀ (σ : Equiv.Perm (Fin N)) z, v (z ∘ σ) = v z) (z : Fin N → ℝ) :
    huaPickrellSymmetricGeneratorExtension s (fun z => u z * v z) z =
      u z * huaPickrellSymmetricGeneratorExtension s v z +
        v z * huaPickrellSymmetricGeneratorExtension s u z +
        ∑ i, (HuaPickrell.sigma (z i) * vectorPartial u i z) *
          (HuaPickrell.sigma (z i) * vectorPartial v i z) := by
  have h₁ := shift_generator_mul (2 * s.re + 1 - 2 * s.im) 1 hu hv huS hvS z
  have h₂ := shift_generator_mul (2 * s.re - 1 + 2 * s.im) (-1) hu hv huS hvS z
  dsimp only at h₁ h₂
  rw [neg_neg] at h₂
  unfold huaPickrellSymmetricGeneratorExtension
  rw [h₁, h₂, mul_add, mul_add]
  have hCross :
      (∑ i, (signedRowTranslate 1 z i * vectorPartial u i z) *
        (signedRowTranslate 1 z i * vectorPartial v i z)) +
      (∑ i, (signedRowTranslate (-1) z i * vectorPartial u i z) *
        (signedRowTranslate (-1) z i * vectorPartial v i z)) =
      ∑ i, (HuaPickrell.sigma (z i) * vectorPartial u i z) *
        (HuaPickrell.sigma (z i) * vectorPartial v i z) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hσ : (HuaPickrell.sigma (z i))^2 = 2 * (1 + (z i)^2) := by
      unfold HuaPickrell.sigma HuaPickrell.a
      exact Real.sq_sqrt (by positivity)
    simp only [signedRowTranslate, Pi.add_apply]
    simp only [show ∀ a b c : ℝ, (a * b) * (a * c) = a^2 * b * c from
      fun a b c => by ring, hσ]
    ring
  linarith only [hCross]

/-- The differential operator depends only on the local C² germ. -/
theorem huaPickrellSymmetricGeneratorExtension_congr_of_eventuallyEq (s : ℂ)
    {u v : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    (hvS : ∀ (σ : Equiv.Perm (Fin N)) z, v (z ∘ σ) = v z)
    {z : Fin N → ℝ} (h : u =ᶠ[𝓝 z] v) :
    huaPickrellSymmetricGeneratorExtension s u z = huaPickrellSymmetricGeneratorExtension s v z := by
  have hShift (c : ℝ) :
      u ∘ signedRowTranslate (-c) =ᶠ[𝓝 (signedRowTranslate c z)] v ∘ signedRowTranslate (-c) := by
    have hc : Continuous (signedRowTranslate (-c) : (Fin N → ℝ) → Fin N → ℝ) :=
      continuous_id.add continuous_const
    have hT := hc.tendsto (signedRowTranslate c z)
    exact h.comp_tendsto (by simpa only [signedRowTranslate_neg_cancel] using hT)
  have h₁ := symmetricGeneratorExtension_congr_of_eventuallyEq (2 * s.re + 1 - 2 * s.im)
    (contDiff_comp_translate hu (-1)) (contDiff_comp_translate hv (-1))
    (perm_comp_translate huS (-1)) (perm_comp_translate hvS (-1)) (hShift 1)
  have h₂ := symmetricGeneratorExtension_congr_of_eventuallyEq (2 * s.re - 1 + 2 * s.im)
    (contDiff_comp_translate hu (-(-1))) (contDiff_comp_translate hv (-(-1)))
    (perm_comp_translate huS (-(-1))) (perm_comp_translate hvS (-(-1))) (hShift (-1))
  rw [neg_neg] at h₂
  exact congrArg₂ (· + ·) h₁ h₂

private theorem huaPickrellGenerator_const (s : ℂ) (c : ℝ) (z : Fin N → ℝ) :
    huaPickrellSymmetricGeneratorExtension s (fun _ => c) z = 0 := by
  unfold huaPickrellSymmetricGeneratorExtension
  simp only [Function.comp_def]
  rw [symmetricGeneratorExtension_eq_jets _ contDiff_const (fun _ _ => rfl),
    symmetricGeneratorExtension_eq_jets _ contDiff_const (fun _ _ => rfl)]
  simp [vectorPartial, vectorSecondPartial]

/-- The row mollifier acts equivariantly under a fixed common translation. -/
theorem rowMollify_comp_signedRowTranslate (n : ℕ) (c : ℝ) (f : (Fin N → ℝ) → ℝ) :
    rowMollify n f ∘ signedRowTranslate c = rowMollify n (f ∘ signedRowTranslate c) := by
  funext z
  simp only [Function.comp_apply, rowMollify, convolution_def]
  apply integral_congr_ae
  filter_upwards with y
  have he : signedRowTranslate c z - y = signedRowTranslate c (z - y) := by
    funext i
    simp only [signedRowTranslate, Pi.sub_apply, Pi.add_apply]
    ring
  rw [he]

private theorem tendstoUniformly_signed_generator_rowMollify (s : ℂ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfS : ∀ (σ : Equiv.Perm (Fin N)) y, f (y ∘ σ) = f y) (hfK : HasCompactSupport f) :
    TendstoUniformly (fun n => huaPickrellSymmetricGeneratorExtension s (rowMollify n f))
      (huaPickrellSymmetricGeneratorExtension s f) atTop := by
  have hK₁ : HasCompactSupport (f ∘ signedRowTranslate (-1)) :=
    hfK.comp_homeomorph (Homeomorph.addRight (fun _ => (-1 : ℝ)))
  have hK₂ : HasCompactSupport (f ∘ signedRowTranslate 1) :=
    hfK.comp_homeomorph (Homeomorph.addRight (fun _ => (1 : ℝ)))
  have h₁ := (tendstoUniformly_symmetricGeneratorExtension_rowMollify
    (2 * s.re + 1 - 2 * s.im) (contDiff_comp_translate hf (-1)) (perm_comp_translate hfS (-1))
    hK₁).comp (signedRowTranslate 1)
  have h₂ := (tendstoUniformly_symmetricGeneratorExtension_rowMollify
    (2 * s.re - 1 + 2 * s.im) (contDiff_comp_translate hf 1) (perm_comp_translate hfS 1)
    hK₂).comp (signedRowTranslate (-1))
  rw [Metric.tendstoUniformly_iff] at h₁ h₂ ⊢
  intro ε hε
  filter_upwards [h₁ (ε / 2) (half_pos hε), h₂ (ε / 2) (half_pos hε)] with n hn₁ hn₂ z
  have hb₁ := hn₁ z
  have hb₂ := hn₂ z
  have hadd := (dist_add_add_le _ _ _ _).trans_lt (add_lt_add hb₁ hb₂)
  unfold huaPickrellSymmetricGeneratorExtension
  simp only [rowMollify_comp_signedRowTranslate]
  simpa only [Function.comp_apply, add_halves] using hadd

private theorem norm_signedC0_le_of_pointwise {f : C₀(Row N, ℝ)} (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ z, ‖f z‖ ≤ a) : ‖f‖ ≤ a := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le ha).mpr h

private theorem signed_graph_mollification_C2 (s : ℂ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfS : ∀ (σ : Equiv.Perm (Fin N)) y, f (y ∘ σ) = f y)
    (hfK : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : (Fin N → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F)
        (hFS : ∀ (σ : Equiv.Perm (Fin N)) y, F (y ∘ σ) = F y) (hFK : HasCompactSupport F),
      ‖signedRowTestC0 F hF.continuous hFK - signedRowTestC0 f hf.continuous hfK‖ < ε ∧
      ‖huaPickrellSymmetricGeneratorC0 s (hF.of_le (by simp)) hFS hFK -
        huaPickrellSymmetricGeneratorC0 s hf hfS hfK‖ < ε := by
  have hV := Metric.tendstoUniformly_iff.mp (tendstoUniformly_rowMollify f hf.continuous hfK)
    (ε / 2) (half_pos hε)
  have hG := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_signed_generator_rowMollify s hf hfS hfK) (ε / 2) (half_pos hε)
  obtain ⟨n, hv, hg⟩ := (hV.and hG).exists
  let F := rowMollify n f
  have hF : ContDiff ℝ ∞ F := contDiff_rowMollify n hf.continuous
  have hFS := rowMollify_perm n hf.continuous hfS
  have hFK := hasCompactSupport_rowMollify n hfK
  refine ⟨F, hF, hFS, hFK, ?_, ?_⟩
  · refine (norm_signedC0_le_of_pointwise (ε / 2) (half_pos hε).le fun z => ?_).trans_lt
      (half_lt_self hε)
    have h := hv z.val
    rw [dist_eq_norm, norm_sub_rev] at h
    exact h.le
  · refine (norm_signedC0_le_of_pointwise (ε / 2) (half_pos hε).le fun z => ?_).trans_lt
      (half_lt_self hε)
    have h := hg z.val
    rw [dist_eq_norm, norm_sub_rev] at h
    exact h.le

private noncomputable def rowScale (r : ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  r • ContinuousLinearMap.id ℝ (Fin N → ℝ)

private theorem rowScale_apply (r : ℝ) (z : Fin N → ℝ) (i : Fin N) :
    rowScale r z i = r * z i := rfl

private theorem vectorPartial_comp_rowScale {f : (Fin N → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (r : ℝ) (i : Fin N) (z : Fin N → ℝ) :
    vectorPartial (f ∘ rowScale r) i z = r * vectorPartial f i (rowScale r z) := by
  have hd := (((hf.differentiable (by simp) (rowScale r z)).hasFDerivAt).comp z
    (rowScale r).hasFDerivAt).fderiv
  rw [vectorPartial, hd, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ f (rowScale r z)) (r • Pi.single i 1) =
    r * vectorPartial f i (rowScale r z)
  rw [map_smul, smul_eq_mul, vectorPartial]

private theorem vectorSecondPartial_diag_comp_rowScale {f : (Fin N → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (r : ℝ) (i : Fin N) (z : Fin N → ℝ) :
    vectorSecondPartial (f ∘ rowScale r) i i z =
      r^2 * vectorSecondPartial f i i (rowScale r z) := by
  let y := rowScale r z
  let g (t : ℝ) := f (Function.update y i t)
  have hg : ContDiff ℝ 2 g := hf.comp ((contDiff_update_coordinate y i).of_le (by simp))
  have hline : (fun t => (f ∘ rowScale r) (Function.update z i t)) =
      fun t => g (r * t) := by
    funext t
    apply congrArg f
    funext j
    by_cases h : j = i <;> simp [rowScale_apply, y, h]
  rw [endpoint_vectorSecondPartial_line N _ (hf.comp (rowScale r).contDiff),
    endpoint_vectorSecondPartial_line N f hf, hline, iteratedDeriv_comp_const_mul hg r]
  rfl

private noncomputable def signedAmbientDrift (s : ℂ) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  HuaPickrell.drift s N (z i) +
    ∑ j ∈ univ.erase i, 2 * HuaPickrell.a (z i) / (z i - z j)

private theorem signedAmbientDrift_dilate (s : ℂ) (r : ℝ) (hr : r ≠ 0)
    (x : Fin N → ℝ) (hx : Function.Injective x) (i : Fin N) :
    let y := rowScale r x
    r * signedAmbientDrift s x i = r^2 * signedAmbientDrift s y i +
      (2 * (1 - r^2)) * unscaledInteractingDrift (2 * s.re) y i +
      (2 * s.im * (r - r^2) - (1 - r^2)) := by
  let y := rowScale r x
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  have hpair (j : Fin N) (hj : j ∈ univ.erase i) :
      r * (2 * HuaPickrell.a (x i) / (x i - x j)) =
        r^2 * (2 * HuaPickrell.a (y i) / (y i - y j)) +
          (2 * (1 - r^2)) * ISDE.interaction y i j +
          (2 * (1 - r^2)) * y i := by
    have hj' := ne_of_mem_erase hj
    have hden : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hj'.symm)
    rw [ISDE.interaction, ite_eq_right hj']
    simp only [y, rowScale_apply, HuaPickrell.a, ← mul_sub r]
    field_simp
    ring
  have htotal :
      r * (∑ j ∈ univ.erase i, 2 * HuaPickrell.a (x i) / (x i - x j)) =
        r^2 * (∑ j ∈ univ.erase i, 2 * HuaPickrell.a (y i) / (y i - y j)) +
          (2 * (1 - r^2)) * (∑ j, ISDE.interaction y i j) +
          ((N : ℝ) - 1) * ((2 * (1 - r^2)) * y i) := by
    rw [mul_sum, sum_congr rfl hpair, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin, Nat.cast_sub hN, Nat.cast_one]
    have he := sum_erase_add univ (ISDE.interaction y i) (mem_univ i)
    rw [show ISDE.interaction y i i = 0 by simp [ISDE.interaction], add_zero] at he
    rw [he]
  change r * signedAmbientDrift s x i = r^2 * signedAmbientDrift s y i +
    (2 * (1 - r^2)) * unscaledInteractingDrift (2 * s.re) y i +
    (2 * s.im * (r - r^2) - (1 - r^2))
  unfold signedAmbientDrift unscaledInteractingDrift
  rw [mul_add r, htotal]
  simp only [y, rowScale_apply, HuaPickrell.drift]
  ring

private theorem ae_simple_row : ∀ᵐ z : Fin N → ℝ ∂volume, Function.Injective z := by
  rw [volume_pi]
  exact InterlacingDiffusions.ae_injective_tuple volume N

/-- Under a common dilation the quadratic terms keep their size on the
rescaled row, the additive terms scale quadratically, and immigration
scales linearly. The formula at ties follows by continuity. -/
theorem huaPickrellSymmetricGeneratorExtension_comp_dilation (s : ℂ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfS : ∀ (σ : Equiv.Perm (Fin N)) y, f (y ∘ σ) = f y)
    (r : ℝ) (hr : r ≠ 0) (z : Fin N → ℝ) :
    huaPickrellSymmetricGeneratorExtension s (fun y => f (r • y)) z =
      r^2 * huaPickrellSymmetricGeneratorExtension s f (r • z) +
        (2 * (1 - r^2)) * symmetricGeneratorExtension (2 * s.re) f (r • z) +
        (2 * s.im * (r - r^2) - (1 - r^2)) * ∑ i, vectorPartial f i (r • z) := by
  let q := f ∘ rowScale r
  have hq : ContDiff ℝ 2 q := hf.comp (rowScale r).contDiff
  have hqS (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ) : q (y ∘ σ) = q y := hfS σ (rowScale r y)
  let F (x : Fin N → ℝ) := r^2 * huaPickrellSymmetricGeneratorExtension s f (rowScale r x) +
      (2 * (1 - r^2)) * symmetricGeneratorExtension (2 * s.re) f (rowScale r x) +
      (2 * s.im * (r - r^2) - (1 - r^2)) * ∑ i, vectorPartial f i (rowScale r x)
  have hF : Continuous F := by
    dsimp only [F]
    apply Continuous.add
    · exact (continuous_const.mul ((continuous_huaPickrellSymmetricGeneratorExtension s hf).comp
        (rowScale r).continuous)).add
        (continuous_const.mul ((continuous_symmetricGeneratorExtension (2 * s.re) f hf).comp
          (rowScale r).continuous))
    · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (vectorPartial_continuous f hf i).comp (rowScale r).continuous)
  change huaPickrellSymmetricGeneratorExtension s q z = F z
  apply congrFun (Measure.eq_of_ae_eq (μ := volume) ?_
    (continuous_huaPickrellSymmetricGeneratorExtension s hq) hF) z
  filter_upwards [ae_simple_row (N := N)] with x hx
  have hy : Function.Injective (rowScale r x) := fun _ _ h => hx (mul_left_cancel₀ hr h)
  dsimp only [F]
  rw [huaPickrellSymmetricGeneratorExtension_eq_on_simple s hq hqS x hx,
    huaPickrellSymmetricGeneratorExtension_eq_on_simple s hf hfS _ hy,
    symmetricGeneratorExtension_eq_unscaledInteractingGenerator (2 * s.re) f hf hfS _ hy]
  unfold unscaledInteractingGenerator
  simp_rw [← endpoint_vectorPartial_line N q x _ ((hq.differentiable (by norm_num)).differentiableAt),
    ← endpoint_vectorSecondPartial_line N q hq x,
    ← endpoint_vectorPartial_line N f _ _ ((hf.differentiable (by norm_num)).differentiableAt),
    ← endpoint_vectorSecondPartial_line N f hf,
    show q = f ∘ rowScale r from rfl, vectorPartial_comp_rowScale hf,
    vectorSecondPartial_diag_comp_rowScale hf, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hD := signedAmbientDrift_dilate s r hr x hx i
  dsimp only at hD
  rw [← signedAmbientDrift, ← signedAmbientDrift]
  have hc : HuaPickrell.a (x i) * r^2 = r^2 * HuaPickrell.a (rowScale r x i) +
      (2 * (1 - r^2)) * ((rowScale r x i)^2 / 2) := by
    simp only [HuaPickrell.a, rowScale_apply]
    ring
  linear_combination vectorPartial f i (rowScale r x) * hD +
    vectorSecondPartial f i i (rowScale r x) * hc

private theorem hasCompactSupport_rowPartial {f : (Fin N → ℝ) → ℝ}
    (hK : HasCompactSupport f) (i : Fin N) : HasCompactSupport (vectorPartial f i) := by
  apply hK.mono'
  intro x hx
  by_contra hn
  exact hx (by simp [vectorPartial, fderiv_of_notMem_tsupport ℝ hn])

private theorem continuous_huaPickrell_sigma : Continuous HuaPickrell.sigma := by
  unfold HuaPickrell.sigma HuaPickrell.a
  fun_prop

private theorem sigma_mul_le_sigma_scale {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (x : ℝ) :
    HuaPickrell.sigma x * r ≤ HuaPickrell.sigma (r * x) := by
  unfold HuaPickrell.sigma HuaPickrell.a
  have h₂ : 0 ≤ Real.sqrt (2 * (1 + (r*x)^2)) := Real.sqrt_nonneg _
  apply nonneg_le_nonneg_of_sq_le_sq h₂
  rw [← pow_two (Real.sqrt (2 * (1 + x^2)) * r),
    ← pow_two (Real.sqrt (2 * (1 + (r*x)^2))), mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr₁) (add_nonneg zero_le_one hr.le)]

private theorem exists_signedCutoff_uniform_bounds (s : ℂ) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ z : Fin N → ℝ,
      ‖huaPickrellSymmetricGeneratorExtension s (orbitRadialCutoff r) z‖ ≤ B ∧
      ∀ i, ‖HuaPickrell.sigma (z i) * vectorPartial (orbitRadialCutoff r) i z‖ ≤ B := by
  let χ := @orbitRadialCutoff N 1
  have hχ : ContDiff ℝ 2 χ := (contDiff_orbitRadialCutoff 1).of_le (by simp)
  have hχK : HasCompactSupport χ := hasCompactSupport_orbitRadialCutoff one_ne_zero
  have hχS := orbitRadialCutoff_symmetric (N := N) 1
  obtain ⟨A, hA⟩ := exists_nnreal_bound_of_compactSupport
    (continuous_huaPickrellSymmetricGeneratorExtension s hχ)
    (hasCompactSupport_huaPickrellSymmetricGeneratorExtension s hχ hχS hχK)
  obtain ⟨P, hP⟩ := exists_nnreal_bound_of_compactSupport
    (continuous_symmetricGeneratorExtension (2 * s.re) χ hχ)
    (hasCompactSupport_symmetricGeneratorExtension (2 * s.re) χ hχ hχS hχK)
  obtain ⟨D, _, hD, _⟩ := compactSupport_vector_derivative_bounds χ hχ hχK
  have hex (i : Fin N) : ∃ C : ℝ≥0, ∀ z : Fin N → ℝ,
      ‖HuaPickrell.sigma (z i) * vectorPartial χ i z‖ ≤ (C : ℝ) :=
    exists_nnreal_bound_of_compactSupport
      ((continuous_huaPickrell_sigma.comp (continuous_apply i)).mul (vectorPartial_continuous χ hχ i))
      (hasCompactSupport_rowPartial hχK i).mul_left
  choose E hE using hex
  let B : ℝ := A + 2 * P + (2 * ‖s.im‖ + 1) * ((N : ℝ) * D) + ∑ i, (E i : ℝ)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  refine ⟨B, hB, fun r hr hr₁ z => ?_⟩
  have hχr : orbitRadialCutoff r = (χ ∘ rowScale r) :=
    funext (orbitRadialCutoff_eq_dilation r)
  rw [hχr]
  constructor
  · rw [show χ ∘ rowScale r = (fun y => χ (r • y)) from rfl,
      huaPickrellSymmetricGeneratorExtension_comp_dilation s hχ hχS r hr.ne']
    have hs₀ : 0 ≤ r^2 := sq_nonneg r
    have hs₁ : r^2 ≤ 1 := pow_le_one₀ hr.le hr₁
    have hr₀ : 0 ≤ r - r^2 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]
    have hr₂ : r - r^2 ≤ 1 := by linarith
    have hcoef : ‖2 * s.im * (r - r^2) - (1 - r^2)‖ ≤ 2 * ‖s.im‖ + 1 := by
      apply (norm_sub_le _ _).trans
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hr₀,
        Real.norm_of_nonneg (sub_nonneg.mpr hs₁), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact add_le_add (mul_le_of_le_one_right (by positivity) hr₂) (by linarith)
    have hsum :
        ‖∑ i, vectorPartial χ i (r • z)‖ ≤ (N : ℝ) * D := by
      calc
        _ ≤ ∑ i, ‖vectorPartial χ i (r • z)‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin N, (D : ℝ) := sum_le_sum fun i _ => hD _ i
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply (norm_add_le _ _).trans
    calc
      _ ≤
          ((‖r^2‖ * ‖huaPickrellSymmetricGeneratorExtension s χ (r • z)‖) +
            ‖2*(1-r^2)‖ * ‖symmetricGeneratorExtension (2*s.re) χ (r • z)‖) +
            ‖2*s.im*(r-r^2)-(1-r^2)‖ * ‖∑ i, vectorPartial χ i (r • z)‖ := by
        rw [← norm_mul, ← norm_mul, ← norm_mul]
        exact add_le_add (norm_add_le _ _) le_rfl
      _ ≤ A + 2*P + (2*‖s.im‖+1)*((N:ℝ)*D) := by
        have hA' := mul_le_mul (show ‖r^2‖ ≤ 1 by rwa [Real.norm_of_nonneg hs₀])
          (hA (r • z)) (norm_nonneg _) zero_le_one
        have hPcoef : ‖2 * (1 - r^2)‖ ≤ 2 := by
          rw [Real.norm_of_nonneg (by positivity)]
          linarith
        have hP' := mul_le_mul hPcoef (hP (r • z)) (norm_nonneg _) (by norm_num)
        have hD' := mul_le_mul hcoef hsum (norm_nonneg _) (by positivity)
        simpa only [one_mul] using add_le_add (add_le_add hA' hP') hD'
      _ ≤ B := le_add_of_nonneg_right (sum_nonneg fun i _ => (E i).coe_nonneg)
  · intro i
    rw [vectorPartial_comp_rowScale hχ]
    have hσ₀ (t : ℝ) : 0 ≤ HuaPickrell.sigma t := Real.sqrt_nonneg _
    calc
      _ = HuaPickrell.sigma (z i) * r * ‖vectorPartial χ i (r • z)‖ := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (hσ₀ (z i)), Real.norm_of_nonneg hr.le]
        rw [show rowScale r z = r • z from rfl]
        ring
      _ ≤ HuaPickrell.sigma (r * z i) * ‖vectorPartial χ i (r • z)‖ :=
        mul_le_mul_of_nonneg_right (sigma_mul_le_sigma_scale hr hr₁ _) (norm_nonneg _)
      _ = ‖HuaPickrell.sigma ((r • z) i) * vectorPartial χ i (r • z)‖ := by
        rw [norm_mul, Real.norm_of_nonneg (hσ₀ _)]
        rfl
      _ ≤ (E i : ℝ) := hE i _
      _ ≤ ∑ j, (E j : ℝ) := single_le_sum (fun j _ => (E j).coe_nonneg) (mem_univ i)
      _ ≤ B := by
        dsimp [B]
        exact le_add_of_nonneg_left (by positivity)

private theorem exists_signedCutoff_equal_one_on_compact
    {K : Set (Row N)} (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x ∈ K, orbitRadialCutoff r =ᶠ[𝓝 x.val] (fun _ => 1) := by
  let Q (x : Row N) : ℝ := ∑ i, (x.val i)^2
  have hQ : Continuous Q :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).pow 2
  obtain ⟨A, hA⟩ := hK.bddAbove_image hQ.continuousOn
  let r := (max A 0 + 1)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [le_max_right A 0])
  refine ⟨r, hr, hr₁, fun x hx => orbitRadialCutoff_eventuallyEq_one r x.val ?_⟩
  have hA' : Q x ≤ max A 0 := (hA (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have hq : 0 ≤ Q x := sum_nonneg fun _ _ => sq_nonneg _
  calc
    ∑ i, (r * x.val i)^2 = r^2 * Q x := by
      dsimp only [Q]
      rw [mul_sum]
      simp only [mul_pow]
    _ ≤ r * Q x := mul_le_mul_of_nonneg_right (by nlinarith) hq
    _ ≤ r * max A 0 := mul_le_mul_of_nonneg_left hA' hr.le
    _ < 1 := by
      dsimp only [r]
      rw [inv_mul_eq_div]
      exact (div_lt_one (by positivity)).mpr (lt_add_one _)

private theorem norm_signedC0_apply_le (v : C₀(Row N, ℝ)) (x : Row N) : ‖v x‖ ≤ ‖v‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact v.toBCF.norm_coe_le_norm x

private theorem tendsto_signed_generator_apply (s : ℂ) (n : ℕ) (x : Row (n + 1))
    {v g : C₀(Row (n + 1), ℝ)}
    (hg : HasGeneratorValue (huaPickrellFinite_isFeller s n).operator v g) :
    Tendsto (fun t : Time => (t : ℝ)⁻¹ * ((huaPickrellFinite_isFeller s n).operator t v x - v x))
      (𝓝[>] (0 : Time)) (𝓝 (g x)) := by
  have hEval : Continuous (fun v : C₀(Row (n + 1), ℝ) => v x) :=
    (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  exact (hEval.tendsto g).comp hg

private theorem norm_signedOperator_cutoff_remainder (s : ℂ) (n : ℕ) (t : Time) (x : Row (n + 1))
    (v h c : C₀(Row (n + 1), ℝ)) (hχ : ∀ y, h y = c y * v y) (hχle : ∀ y, c y ≤ 1) :
    let F := huaPickrellFinite_isFeller s n
    ‖F.operator t v x - F.operator t h x‖ ≤ ‖v‖ * (1 - F.operator t c x) := by
  let F := huaPickrellFinite_isFeller s n
  let μ := (huaPickrellFiniteSemigroup s n).kernel t x
  let _ := (huaPickrellFiniteSemigroup s n).markov t
  let _ : IsProbabilityMeasure μ := inferInstance
  have hvI : Integrable (fun y => v y) μ := v.toBCF.integrable (μ := μ)
  have hhI : Integrable (fun y => h y) μ := h.toBCF.integrable (μ := μ)
  have hcI : Integrable (fun y => c y) μ := c.toBCF.integrable (μ := μ)
  have hbound (y : Row (n + 1)) : ‖v y - h y‖ ≤ ‖v‖ * (1 - c y) := by
    rw [hχ, show v y - c y * v y = v y * (1 - c y) by ring,
      norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hχle y))]
    exact mul_le_mul_of_nonneg_right (norm_signedC0_apply_le v y) (sub_nonneg.mpr (hχle y))
  change ‖F.operator t v x - F.operator t h x‖ ≤ ‖v‖ * (1 - F.operator t c x)
  rw [F.operator_apply, F.operator_apply, F.operator_apply, ← integral_sub hvI hhI]
  change ‖∫ y, v y - h y ∂μ‖ ≤ ‖v‖ * (1 - ∫ y, c y ∂μ)
  calc
    _ ≤ ∫ y, ‖v y - h y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖v‖ * (1 - c y) ∂μ := integral_mono_ae (hvI.sub hhI).norm
      (((integrable_const (1 : ℝ)).sub hcI).const_mul _) (Eventually.of_forall hbound)
    _ = _ := by rw [integral_const_mul, integral_sub (integrable_const 1) hcI]; simp

/-- On every closed row, the actual finite generator agrees with the
differential operator of a symmetric C² ambient representative. -/
theorem huaPickrellSymmetricOrbit_generator_eq (s : ℂ) (n : ℕ)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (huS : ∀ (σ : Equiv.Perm (Fin (n + 1))) z, u (z ∘ σ) = u z)
    {v g : C₀(Row (n + 1), ℝ)} (hv : ∀ x, v x = u x.val)
    (hgen : HasGeneratorValue (huaPickrellFinite_isFeller s n).operator v g)
    (x : Row (n + 1)) : g x = huaPickrellSymmetricGeneratorExtension s u x.val := by
  let F := huaPickrellFinite_isFeller s n
  obtain ⟨r, hr, _, hNear⟩ := exists_signedCutoff_equal_one_on_compact (K := {x})
    isCompact_singleton
  have hnear := hNear x (mem_singleton x)
  let χ : (Fin (n + 1) → ℝ) → ℝ := orbitRadialCutoff r
  have hχ : ContDiff ℝ 2 χ := (contDiff_orbitRadialCutoff r).of_le (by norm_num)
  have hχS := orbitRadialCutoff_symmetric (N := n + 1) r
  have hχK := hasCompactSupport_orbitRadialCutoff (N := n + 1) hr.ne'
  let q := fun z => χ z * u z
  have hq : ContDiff ℝ 2 q := hχ.mul hu
  have hqS (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → ℝ) : q (z ∘ σ) = q z := by
    simp only [q, χ, hχS, huS]
  have hqK : HasCompactSupport q := hχK.mul_right
  let c := signedRowTestC0 χ hχ.continuous hχK
  let h := signedRowTestC0 q hq.continuous hqK
  let gc := huaPickrellSymmetricGeneratorC0 s hχ hχS hχK
  let gh := huaPickrellSymmetricGeneratorC0 s hq hqS hqK
  have hcx : c x = 1 := hnear.eq_of_nhds
  have hhx : h x = v x := by
    change χ x.val * u x.val = v x
    rw [show χ x.val = 1 from hcx, one_mul, hv x]
  have hgc : gc x = 0 := by
    change huaPickrellSymmetricGeneratorExtension s χ x.val = 0
    rw [huaPickrellSymmetricGeneratorExtension_congr_of_eventuallyEq s hχ contDiff_const hχS
      (fun _ _ => rfl) hnear, huaPickrellGenerator_const]
  have hqnear : q =ᶠ[𝓝 x.val] u := hnear.mono fun z hz => by
    change χ z * u z = u z
    rw [show χ z = 1 from hz, one_mul]
  have hghx : gh x = huaPickrellSymmetricGeneratorExtension s u x.val :=
    huaPickrellSymmetricGeneratorExtension_congr_of_eventuallyEq s hq hu hqS huS hqnear
  have hprod (y : Row (n + 1)) : h y = c y * v y := by
    change χ y.val * u y.val = χ y.val * v y
    rw [hv y]
  have hχle (y : Row (n + 1)) : c y ≤ 1 := orbitRadialCutoff_le_one r y.val
  have htA := ((tendsto_signed_generator_apply s n x hgen).sub
    (tendsto_signed_generator_apply s n x
      (huaPickrellFinite_hasGeneratorValue_symmetric s n hq hqS hqK))).norm
  have htB := ((tendsto_signed_generator_apply s n x
    (huaPickrellFinite_hasGeneratorValue_symmetric s n hχ hχS hχK)).neg).const_mul ‖v‖
  change Tendsto (fun t : Time => ‖(t : ℝ)⁻¹ * (F.operator t v x - v x) -
     (t : ℝ)⁻¹ * (F.operator t h x - h x)‖) (𝓝[>] (0 : Time)) (𝓝 ‖g x - gh x‖) at htA
  change Tendsto (fun t : Time => ‖v‖ * (-((t : ℝ)⁻¹ * (F.operator t c x - c x))))
    (𝓝[>] (0 : Time)) (𝓝 (‖v‖ * (-gc x))) at htB
  rw [hgc, neg_zero, mul_zero] at htB
  have hzero := le_of_tendsto_of_tendsto htA htB (by
    filter_upwards with t
    rw [hhx, hcx, ← mul_sub, sub_sub_sub_cancel_right, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr t.coe_nonneg)]
    calc
      _ ≤ (t : ℝ)⁻¹ * (‖v‖ * (1 - F.operator t c x)) :=
        mul_le_mul_of_nonneg_left (norm_signedOperator_cutoff_remainder s n t x v h c hprod hχle)
          (inv_nonneg.mpr t.coe_nonneg)
      _ = _ := by ring)
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hzero)).trans hghx

private theorem signed_orbit_cutoff_C2 (s : ℂ)
    {u : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) y, u (y ∘ σ) = u y)
    (v g : C₀(Row N, ℝ)) (hv : ∀ z, v z = u z.val)
    (hg : ∀ z, g z = huaPickrellSymmetricGeneratorExtension s u z.val)
    (hD : ∀ i, Tendsto (fun z : Row N => HuaPickrell.sigma (z.val i) * vectorPartial u i z.val)
      (cocompact _) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : (Fin N → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
        (hfS : ∀ (σ : Equiv.Perm (Fin N)) y, f (y ∘ σ) = f y) (hfK : HasCompactSupport f),
      ‖signedRowTestC0 f hf.continuous hfK - v‖ < ε ∧
      ‖huaPickrellSymmetricGeneratorC0 s hf hfS hfK - g‖ < ε := by
  obtain ⟨B, hB, hbound⟩ := exists_signedCutoff_uniform_bounds s N
  let C := 1 + B + (N : ℝ) * B
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hB]
  let δ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδC : δ * C = ε / 2 := by dsimp [δ]; field_simp
  have hsmall {F : Row N → ℝ} (hF : Tendsto F (cocompact _) (𝓝 0)) :
      ∀ᶠ x in cocompact (Row N), ‖F x‖ < δ := by
    simpa only [Metric.mem_ball, dist_zero_right] using hF.eventually (Metric.ball_mem_nhds 0 hδ)
  have hT : ∀ᶠ z in cocompact (Row N), ‖v z‖ < δ ∧ ‖g z‖ < δ ∧
      ∀ i, ‖HuaPickrell.sigma (z.val i) * vectorPartial u i z.val‖ < δ :=
    (hsmall (zero_at_infty v)).and ((hsmall (zero_at_infty g)).and
      (eventually_all.mpr fun i => hsmall (hD i)))
  obtain ⟨K, hK, hKsub⟩ := mem_cocompact.mp hT
  obtain ⟨r, hr, hr₁, hInner⟩ := exists_signedCutoff_equal_one_on_compact hK
  let χ : (Fin N → ℝ) → ℝ := orbitRadialCutoff r
  have hχ : ContDiff ℝ 2 χ := (contDiff_orbitRadialCutoff r).of_le (by simp)
  have hχS := orbitRadialCutoff_symmetric (N := N) r
  have hχK := hasCompactSupport_orbitRadialCutoff (N := N) hr.ne'
  let f (y : Fin N → ℝ) := χ y * u y
  have hf : ContDiff ℝ 2 f := hχ.mul hu
  have hfS (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ) : f (y ∘ σ) = f y := by
    change χ (y ∘ σ) * u (y ∘ σ) = χ y * u y
    rw [show χ (y ∘ σ) = χ y from hχS σ y, huS]
  have hfK : HasCompactSupport f := hχK.mul_right
  let V := signedRowTestC0 f hf.continuous hfK
  let G := huaPickrellSymmetricGeneratorC0 s hf hfS hfK
  have hLoc (z : Row N) (hz : z ∈ K) : f =ᶠ[𝓝 z.val] u := by
    filter_upwards [hInner z hz] with y hy
    simp [f, χ, hy]
  have hχbound (z : Row N) : ‖χ z.val - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (orbitRadialCutoff_le_one r z.val))]
    linarith [orbitRadialCutoff_nonneg r z.val]
  have hVerr : ‖V - v‖ ≤ ε / 2 := by
    apply norm_signedC0_le_of_pointwise (ε/2) (by positivity)
    intro z
    change ‖f z.val - v z‖ ≤ ε/2
    rw [hv]
    by_cases hz : z ∈ K
    · rw [(hLoc z hz).eq_of_nhds, sub_self, norm_zero]
      positivity
    · have hv0 : ‖u z.val‖ ≤ δ := by
        rw [← hv]
        exact (hKsub (show z ∈ Kᶜ from hz)).1.le
      have hδ' : δ ≤ ε/2 := by
        rw [← hδC]
        nth_rw 1 [← mul_one δ]
        exact mul_le_mul_of_nonneg_left hC₁ hδ.le
      rw [show f z.val - u z.val = (χ z.val - 1) * u z.val from by dsimp [f]; ring, norm_mul]
      exact ((mul_le_mul (hχbound z) hv0 (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)).trans hδ'
  have hGerr : ‖G - g‖ ≤ ε / 2 := by
    apply norm_signedC0_le_of_pointwise (ε/2) (by positivity)
    intro z
    change ‖huaPickrellSymmetricGeneratorExtension s f z.val - g z‖ ≤ ε/2
    by_cases hz : z ∈ K
    · rw [hg, huaPickrellSymmetricGeneratorExtension_congr_of_eventuallyEq s hf hu hfS huS
        (hLoc z hz), sub_self, norm_zero]
      positivity
    have ⟨hv0, hg0, hi0⟩ := hKsub (show z ∈ Kᶜ from hz)
    have ⟨hLχ, hDχ⟩ := hbound r hr hr₁ z.val
    have he : huaPickrellSymmetricGeneratorExtension s f z.val - g z =
        (χ z.val - 1) * g z + v z * huaPickrellSymmetricGeneratorExtension s χ z.val +
          ∑ i, (HuaPickrell.sigma (z.val i) * vectorPartial χ i z.val) *
            (HuaPickrell.sigma (z.val i) * vectorPartial u i z.val) := by
      rw [hv, hg, show f = fun x => χ x * u x from rfl,
        huaPickrellSymmetricGeneratorExtension_mul s hχ hu hχS huS]
      ring
    rw [he]
    calc
      _ ≤ ‖(χ z.val - 1) * g z‖ + ‖v z * huaPickrellSymmetricGeneratorExtension s χ z.val‖ +
          ‖∑ i, (HuaPickrell.sigma (z.val i) * vectorPartial χ i z.val) *
            (HuaPickrell.sigma (z.val i) * vectorPartial u i z.val)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 * δ + δ * B + ∑ _ : Fin N, B * δ := by
        apply add_le_add
        · rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul (hχbound z) hg0.le (norm_nonneg _) zero_le_one)
            (mul_le_mul hv0.le hLχ (norm_nonneg _) hδ.le)
        · apply (norm_sum_le _ _).trans
          apply sum_le_sum
          intro i _
          rw [norm_mul]
          exact mul_le_mul (hDχ i) (hi0 i).le (norm_nonneg _) hB
      _ = ε/2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hδC]
        dsimp [C]
        ring
  exact ⟨f, hf, hfS, hfK, hVerr.trans_lt (half_lt_self hε), hGerr.trans_lt (half_lt_self hε)⟩

/-- A symmetric C² representative of a signed generator graph element can
be approximated by the required compactly supported smooth symmetric
tests when each diffusion-weighted row partial vanishes at infinity. -/
theorem huaPickrellSymmetricTests_orbit_graph_approximation (s : ℂ) (n : ℕ)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (huS : ∀ (σ : Equiv.Perm (Fin (n + 1))) y, u (y ∘ σ) = u y)
    (v g : C₀(Row (n + 1), ℝ)) (hv : ∀ z, v z = u z.val)
    (hgen : HasGeneratorValue (huaPickrellFinite_isFeller s n).operator v g)
    (hD : ∀ i, Tendsto (fun z : Row (n + 1) => HuaPickrell.sigma (z.val i) * vectorPartial u i z.val)
      (cocompact _) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ huaPickrellSymmetricTests (n + 1), ∃ b,
      HasGeneratorValue (huaPickrellFinite_isFeller s n).operator a b ∧
        ‖a - v‖ < ε ∧ ‖b - g‖ < ε := by
  have hg := huaPickrellSymmetricOrbit_generator_eq s n hu huS hv hgen
  obtain ⟨f, hf, hfS, hfK, hV, hG⟩ :=
    signed_orbit_cutoff_C2 s hu huS v g hv hg hD (half_pos hε)
  obtain ⟨F, hF, hFS, hFK, hVF, hGF⟩ :=
    signed_graph_mollification_C2 s hf hfS hfK (half_pos hε)
  let V := signedRowTestC0 F hF.continuous hFK
  let G := huaPickrellSymmetricGeneratorC0 s (hF.of_le (by simp)) hFS hFK
  refine ⟨V, ⟨F, hF, hFS, hFK, rfl⟩, G,
    huaPickrellFinite_hasGeneratorValue_symmetric s n (hF.of_le (by simp)) hFS hFK, ?_, ?_⟩
  · exact (norm_sub_le_norm_sub_add_norm_sub V (signedRowTestC0 f hf.continuous hfK) v).trans_lt
      (add_halves ε ▸ add_lt_add hVF hV)
  · exact (norm_sub_le_norm_sub_add_norm_sub G (huaPickrellSymmetricGeneratorC0 s hf hfS hfK) g).trans_lt
      (add_halves ε ▸ add_lt_add hGF hG)

/-- A dense initial family in the generator domain establishes the signed
core when each of its semigroup orbits has a symmetric C² representative
with vanishing diffusion-weighted first derivatives. -/
theorem huaPickrell_isGeneratorCore_of_dense_orbits (s : ℂ) (n : ℕ)
    (U : Set C₀(Row (n + 1), ℝ)) (hU : Dense U)
    (hOrbit : ∀ f ∈ U, ∃ g,
      HasGeneratorValue (huaPickrellFinite_isFeller s n).operator f g ∧
      ∀ t : Time, ∃ u : (Fin (n + 1) → ℝ) → ℝ,
        ContDiff ℝ 2 u ∧ (∀ (σ : Equiv.Perm (Fin (n + 1))) z, u (z ∘ σ) = u z) ∧
          (∀ x, (huaPickrellFinite_isFeller s n).operator t f x = u x.val) ∧
          ∀ i, Tendsto (fun x : Row (n + 1) =>
            HuaPickrell.sigma (x.val i) * vectorPartial u i x.val) (cocompact _) (𝓝 0)) :
    IsGeneratorCore (huaPickrellFinite_isFeller s n).operator (huaPickrellSymmetricTests (n + 1)) := by
  let _ : LocallyCompactSpace (Row (n + 1)) :=
    (OrbitalBeta.Foundations.isClosed_row (n + 1)).locallyCompactSpace
  let F := huaPickrellFinite_isFeller s n
  refine isGeneratorCore_of_dense_orbit_graphClosure F.operator F.norm_operator_apply_le
    F.continuous_operator F.operator_add F.operator_zero _ (huaPickrellSymmetricTests_le_generatorDomain s n)
    U hU ?_
  intro f hf
  obtain ⟨g, hgen, hOrb⟩ := hOrbit f hf
  refine ⟨g, hgen, fun t => Metric.mem_closure_iff.mpr fun ε hε => ?_⟩
  obtain ⟨u, hu, huS, hu_val, hu_decay⟩ := hOrb t
  have hcomm (r : Time) : (F.operator r).comp (F.operator t) = (F.operator t).comp (F.operator r) := by
    rw [← F.operator_add, ← F.operator_add, add_comm r t]
  obtain ⟨a, ha, b, hab, haε, hbε⟩ := huaPickrellSymmetricTests_orbit_graph_approximation
    s n hu huS (F.operator t f) (F.operator t g) hu_val (hgen.intertwine (F.operator t) hcomm)
      hu_decay hε
  refine ⟨(a,b), ⟨ha,hab⟩, ?_⟩
  rw [dist_comm, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨haε,hbε⟩

end ISDE.Finite
