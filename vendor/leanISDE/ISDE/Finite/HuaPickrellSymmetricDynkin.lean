import ISDE.Finite.HuaPickrellSymmetricTests
import ISDE.Finite.ContinuousProcessMeasurability
import ISDE.Finite.IndependentAffineGenerator
import ISDE.Intertwiners.HuaPickrellFinite
import ISDE.Intertwiners.FellerNormContinuity
import HuaPickrell.AmbientStoppedIto

/-! Itô's formula and the norm-generator domain for the symmetric tests
of the actual finite Hua–Pickrell semigroup in §5 of arXiv:2408.00717v2. -/

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Interval NNReal ProbabilityTheory ZeroAtInfty

namespace ISDE.Finite

open LaguerreGeneral.Internal
open OrbitalBeta.Draft

variable {N : ℕ}

private noncomputable def sinhRow (y : Fin N → ℝ) : Fin N → ℝ :=
  fun i => Real.sinh (y i)

private theorem contDiff_sinhRow : ContDiff ℝ 2 (@sinhRow N) :=
  contDiff_pi.mpr fun i => Real.contDiff_sinh.comp (contDiff_apply ℝ _ i)

private theorem sinhRow_update (y : Fin N → ℝ) (i : Fin N) (u : ℝ) :
    sinhRow (Function.update y i u) = Function.update (sinhRow y) i (Real.sinh u) := by
  funext j
  by_cases h : j = i <;> simp [sinhRow, h]

private theorem deriv_comp_sinh {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    deriv (fun u => g (Real.sinh u)) = fun u => deriv g (Real.sinh u) * Real.cosh u := by
  funext u
  exact (((hg.differentiable (by norm_num) _).hasDerivAt).comp u (Real.hasDerivAt_sinh u)).deriv

private theorem iteratedDeriv_two_eq_deriv_deriv (g : ℝ → ℝ) :
    iteratedDeriv 2 g = deriv (deriv g) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private theorem iteratedDeriv_two_comp_sinh {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (u : ℝ) :
    iteratedDeriv 2 (fun t => g (Real.sinh t)) u =
      iteratedDeriv 2 g (Real.sinh u) * Real.cosh u ^ 2 +
        deriv g (Real.sinh u) * Real.sinh u := by
  have hg' : ContDiff ℝ 1 (deriv g) :=
    (show ContDiff ℝ ((1 : ℕ∞ω) + 1) g from hg).deriv'
  have h := (((hg'.differentiable one_ne_zero _).hasDerivAt).comp u
    (Real.hasDerivAt_sinh u)).mul (Real.hasDerivAt_cosh u)
  have hd : deriv (fun t => deriv g (Real.sinh t) * Real.cosh t) u =
      deriv (deriv g) (Real.sinh u) * Real.cosh u * Real.cosh u +
        deriv g (Real.sinh u) * Real.sinh u := h.deriv
  rw [iteratedDeriv_two_eq_deriv_deriv, deriv_comp_sinh hg, hd,
    iteratedDeriv_two_eq_deriv_deriv]
  ring

private noncomputable def lampertiAmbientDrift (s : ℂ) (i : Fin N) (y : Fin N → ℝ) : ℝ :=
  HuaPickrell.reciprocalDrift i y + HuaPickrell.lampertiRemainder s N i y

private theorem additiveGenerator_sinhRow (s : ℂ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x)
    (y : HuaPickrell.Chamber N) (hy : HuaPickrell.Strict y) :
    HuaPickrell.AmbientStoppedIto.generator (lampertiAmbientDrift s) (f ∘ sinhRow) y.val =
      huaPickrellSymmetricGeneratorExtension s f (HuaPickrell.sinhChamber y).val := by
  let x := HuaPickrell.sinhChamber y
  have hx : HuaPickrell.Strict x := Real.sinh_strictMono.comp hy
  rw [huaPickrellSymmetricGeneratorExtension_eq_on_simple s hf hsym x.val hx.injective]
  unfold HuaPickrell.AmbientStoppedIto.generator
  apply sum_congr rfl
  intro i _
  let g (u : ℝ) := f (Function.update x.val i u)
  have hg : ContDiff ℝ 2 g := hf.comp ((contDiff_update_coordinate x.val i).of_le (by simp))
  have hline : (fun u => (f ∘ sinhRow) (Function.update y.val i u)) =
      fun u => g (Real.sinh u) := by
    funext u
    exact congrArg f (sinhRow_update y.val i u)
  have hq := hf.comp (@contDiff_sinhRow N)
  have h₁ := endpoint_vectorPartial_line N (f ∘ sinhRow) y.val i
    ((hq.differentiable (by norm_num)).differentiableAt)
  have h₂ := endpoint_vectorSecondPartial_line N (f ∘ sinhRow) hq y.val i
  rw [hline, deriv_comp_sinh hg] at h₁
  rw [hline, iteratedDeriv_two_comp_sinh hg] at h₂
  rw [h₁, h₂]
  have hc : Real.cosh (y.val i) ^ 2 = HuaPickrell.a (x.val i) := by
    change Real.cosh (y.val i) ^ 2 = 1 + Real.sinh (y.val i) ^ 2
    exact Real.cosh_sq' (y.val i)
  have hb : Real.cosh (y.val i) * lampertiAmbientDrift s i y.val + Real.sinh (y.val i) =
      HuaPickrell.particleDrift s N i x := HuaPickrell.sinh_particleDrift s i y hy
  change iteratedDeriv 2 g (x.val i) * Real.cosh (y.val i) ^ 2 +
      deriv g (x.val i) * Real.sinh (y.val i) +
      lampertiAmbientDrift s i y.val * (deriv g (x.val i) * Real.cosh (y.val i)) =
    HuaPickrell.a (x.val i) * iteratedDeriv 2 g (x.val i) +
      HuaPickrell.particleDrift s N i x * deriv g (x.val i)
  rw [hc, ← hb]
  ring

private theorem intervalIntegrable_realTime {g : ℝ≥0 → ℝ}
    (h : ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => g r.toNNReal) volume 0 (t : ℝ))
    (u v : ℝ) : IntervalIntegrable (fun r : ℝ => g r.toNNReal) volume u v := by
  have hh (a : ℝ) : IntervalIntegrable (fun r : ℝ => g r.toNNReal) volume 0 a := by
    rcases le_total 0 a with ha | ha
    · simpa only [Real.coe_toNNReal a ha] using h a.toNNReal
    · apply (intervalIntegrable_const (c := g 0)).congr_uIoo
      intro r hr
      rw [uIoo_of_ge ha] at hr
      simp only [Real.toNNReal_of_nonpos hr.2.le]
  exact (hh u).symm.trans (hh v)

private theorem additiveIto_generator_integral {s : ℂ}
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x)
    (Y : ℝ≥0 → HuaPickrell.Chamber N)
    (hY : Continuous Y) (T : ℝ≥0)
    (hA : ∀ i, IntervalIntegrable
      (fun r : ℝ => HuaPickrell.additiveParticleDrift s i (Y r.toNNReal)) volume 0 T)
    (hs : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), HuaPickrell.Strict (Y r.toNNReal)) :
    (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
      vectorPartial (f ∘ sinhRow) i (Y r.toNNReal).val *
        HuaPickrell.additiveParticleDrift s i (Y r.toNNReal)) +
      (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorSecondPartial (f ∘ sinhRow) i i (Y r.toNNReal).val * (Real.sqrt 2) ^ 2) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ),
        huaPickrellSymmetricGeneratorExtension s f
          (HuaPickrell.sinhChamber (Y r.toNNReal)).val := by
  let q := f ∘ sinhRow
  have hq := hf.comp (@contDiff_sinhRow N)
  have hcont : Continuous (fun r : ℝ => (Y r.toNNReal).val) :=
    continuous_subtype_val.comp (hY.comp continuous_real_toNNReal)
  have hD (i : Fin N) : IntegrableOn (fun r : ℝ =>
      vectorPartial q i (Y r.toNNReal).val * HuaPickrell.additiveParticleDrift s i (Y r.toNNReal))
      (Ioc (0 : ℝ) (T : ℝ)) :=
    ((hA i).continuousOn_mul
      ((vectorPartial_continuous q hq i).comp hcont).continuousOn).1
  have hQ (i : Fin N) : IntegrableOn (fun r : ℝ =>
      vectorSecondPartial q i i (Y r.toNNReal).val * (Real.sqrt 2) ^ 2)
      (Ioc (0 : ℝ) (T : ℝ)) :=
    (((vectorSecondPartial_continuous q hq i i).comp hcont).mul continuous_const
      |>.intervalIntegrable 0 T).1
  change (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
    vectorPartial q i (Y r.toNNReal).val * HuaPickrell.additiveParticleDrift s i (Y r.toNNReal)) +
      (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorSecondPartial q i i (Y r.toNNReal).val * (Real.sqrt 2) ^ 2) = _
  rw [← integral_finsetSum _ (fun i _ => hD i), ← integral_finsetSum _ (fun i _ => hQ i),
    ← integral_const_mul, ← integral_add (integrable_finsetSum _ (fun i _ => hD i))
      ((integrable_finsetSum _ (fun i _ => hQ i)).const_mul _)]
  apply integral_congr_ae
  have hs' : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      HuaPickrell.Strict (Y r.toNNReal) :=
    ae_mono (Measure.restrict_mono (fun _ hr => hr.1) le_rfl) hs
  filter_upwards [hs'] with r hsr
  rw [← additiveGenerator_sinhRow s hf hsym _ hsr]
  unfold HuaPickrell.AmbientStoppedIto.generator
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  change vectorPartial q i (Y r.toNNReal).val * lampertiAmbientDrift s i (Y r.toNNReal).val +
      (1 / 2 : ℝ) * (vectorSecondPartial q i i (Y r.toNNReal).val * 2) =
    vectorSecondPartial q i i (Y r.toNNReal).val +
      lampertiAmbientDrift s i (Y r.toNNReal).val * vectorPartial q i (Y r.toNNReal).val
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Every actual companion solution, including a tied start, satisfies
Itô's formula for the smooth-extended symmetric test operator on its
original filtration. -/
theorem huaPickrell_symmetric_test_martingale {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (D : HuaPickrell.BrownianBasis N Ω μ)
    {s : ℂ} {x : HuaPickrell.Chamber N} {X : ℝ≥0 → Ω → HuaPickrell.Chamber N}
    (hX : HuaPickrell.IsHPSolution s D x X)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) y, f (y ∘ σ) = f y) (hK : HasCompactSupport f) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M D.filtration μ ∧ (M 0 =ᵐ[μ] 0) ∧
      ∀ᵐ w ∂μ, ∀ t, f (X t w).val = f x.val + M t w +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), huaPickrellSymmetricGeneratorExtension s f
          (X r.toNNReal w).val := by
  let Y := fun t w => HuaPickrell.arsinhChamber (X t w)
  let U := fun t w => (Y t w).val
  let b := lampertiAmbientDrift (N := N) s
  let k : ℝ≥0 → Ω → Fin N → ℝ := fun _ _ _ => Real.sqrt 2
  let q := f ∘ sinhRow
  have hq := hf.comp (@contDiff_sinhRow N)
  have hqc : HasCompactSupport q :=
    hK.comp_homeomorph (Homeomorph.piCongrRight (fun _ : Fin N => Real.sinhHomeomorph))
  have hY := HuaPickrell.isAdditiveHPSolution_arsinh D hX
  have hU : HuaPickrell.IsAmbientAdditiveSolution D b (HuaPickrell.arsinhChamber x).val U :=
    ⟨hY.initial.mono fun _ hω => congrArg Subtype.val hω,
      fun t => continuous_subtype_val.comp_stronglyMeasurable (hY.adapted t),
      hY.continuous.mono fun _ hω => continuous_subtype_val.comp hω,
      hY.equation⟩
  have hA (i : Fin N) : ∀ᵐ w ∂μ, ∀ u v,
      IntervalIntegrable (fun r : ℝ => b i (U r.toNNReal w)) volume u v :=
    hY.driftIntegrable.mono fun w hw u v =>
      intervalIntegrable_realTime (g := fun t => b i (U t w)) (fun t => hw t i) u v
  obtain ⟨C₁, C₂, h₁, h₂⟩ := compactSupport_vector_derivative_bounds q hq hqc
  let C : Fin N → ℝ≥0 := fun _ => ⟨Real.sqrt 2, Real.sqrt_nonneg _⟩
  obtain ⟨I, hI, hIto⟩ := vector_ito_C2_bounded_continuous D.B D.brownian D.filtration
    D.adapted D.coordinateIncrementIndependent
    (fun i j hij a d _ => HuaPickrell.AmbientStoppedIto.brownian_cross_increment D i j hij a d)
    (fun i j _ a d had => HuaPickrell.AmbientStoppedIto.brownian_joint_increment D i j a d had)
    U (fun t w i => b i (U t w)) k hU.adapted hU.continuous hA
    (fun _ _ => stronglyMeasurable_const) (fun _ => Eventually.of_forall fun _ => continuous_const) C
    (fun _ => Eventually.of_forall fun _ _ =>
      le_of_eq (Real.norm_of_nonneg (Real.sqrt_nonneg _)))
    (HuaPickrell.AmbientStoppedIto.ambient_coordinate_terminal D b _ U hU) q hq C₁ C₂
    (Eventually.of_forall fun _ _ i => h₁ _ i) (Eventually.of_forall fun _ _ i j => h₂ _ i j)
  let M := finiteItoDriverSum I univ
  have hM : Martingale M D.filtration μ :=
    finiteItoDriverSum_martingale D.filtration I (fun i => (hI i).2.1) _
  have hdec : ∀ᵐ w ∂μ, ∀ t, f (X t w).val = f x.val + M t w +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), huaPickrellSymmetricGeneratorExtension s f
        (X r.toNNReal w).val := by
    filter_upwards [hIto, hX.1.initial, hY.continuous, hY.driftIntegrable, hY.strict] with
      w hIt h0 hc hD hS
    intro t
    have hi := hIt t
    have hGen := additiveIto_generator_integral hf hsym (fun r => Y r w) hc t
      (fun i => hD t i) hS
    have hXU (r : ℝ≥0) : sinhRow (U r w) = (X r w).val :=
      congrArg Subtype.val (HuaPickrell.sinhChamber_arsinhChamber (X r w))
    have hqU (r : ℝ≥0) : q (U r w) = f (X r w).val := congrArg f (hXU r)
    rw [hqU t, hqU 0, h0] at hi
    have hMsum : M t w = ∑ i, I i t w := by
      simp only [M, finiteItoDriverSum, Finset.sum_apply]
    rw [← hMsum] at hi
    change _ = ∫ r in Ioc (0 : ℝ) (t : ℝ),
      huaPickrellSymmetricGeneratorExtension s f (sinhRow (U r.toNNReal w)) at hGen
    simp_rw [hXU] at hGen
    dsimp only [k, b, lampertiAmbientDrift] at hi
    dsimp only [HuaPickrell.additiveParticleDrift, Y, U, q] at hi hGen
    linarith only [hi, hGen]
  refine ⟨M, hM, ?_, hdec⟩
  filter_upwards [hdec, hX.1.initial] with w h h0
  have ht := h 0
  rw [h0] at ht
  simp only [NNReal.coe_zero, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure,
    add_zero] at ht
  change M 0 w = 0
  linarith

set_option backward.isDefEq.respectTransparency false in
/-- Dynkin's identity for the actual Hua–Pickrell kernel at every initial
row. Collisions at time zero do not enter the Lebesgue drift. -/
theorem huaPickrellFinite_dynkin_symmetric
    (s : ℂ) (n : ℕ) (x : Row (n + 1)) (T : ℝ≥0)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin (n + 1))) y, f (y ∘ σ) = f y)
    (hK : HasCompactSupport f) :
    (∫ y, f y.val ∂(huaPickrellFiniteSemigroup s n).kernel T x) =
      f x.val + ∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∫ y, huaPickrellSymmetricGeneratorExtension s f y.val
          ∂(huaPickrellFiniteSemigroup s n).kernel r.toNNReal x := by
  let e := HuaPickrell.SpectralLink.rowHomeomorph (n + 1)
  let G := huaPickrellSymmetricGeneratorExtension s f
  have hGc := continuous_huaPickrellSymmetricGeneratorExtension s hf
  have hGK := hasCompactSupport_huaPickrellSymmetricGeneratorExtension s hf hsym hK
  have hGs := huaPickrellSymmetricGeneratorExtension_comp_perm s hf hsym
  obtain ⟨Ω, mΩ, μ, hμ, ⟨D⟩⟩ := HuaPickrell.exists_brownianBasis.{0} (n + 1)
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure μ := hμ
  obtain ⟨X, hX, hTrans⟩ := HuaPickrell.realizes_hpMarkovSemigroup.{0} s
    (n + 1) (Nat.succ_pos n) Ω μ D (e x)
  obtain ⟨M, hM, hM₀, hdec⟩ :=
    huaPickrell_symmetric_test_martingale D hX.1 hf hsym hK
  have hXm (t : ℝ≥0) : Measurable (X t) :=
    ((hX.1.1.adapted t).mono (D.filtration.le t)).measurable
  have hEval {g : (Fin (n + 1) → ℝ) → ℝ} (hg : Measurable g)
      (hgs : ∀ (σ : Equiv.Perm (Fin (n + 1))) y, g (y ∘ σ) = g y) (t : ℝ≥0) :
      (∫ y, g y.val ∂(huaPickrellFiniteSemigroup s n).kernel t x) =
        ∫ w, g (X t w).val ∂μ := by
    rw [huaPickrellFiniteKernel_apply,
      ← HuaPickrell.measure_map_eq_kernel_of_initial hTrans hX.1.1.initial t]
    let gR (y : Row (n + 1)) := g y.val
    have hgR : Measurable gR := hg.comp measurable_subtype_coe
    change (∫ y, gR y ∂(μ.map (X t)).map e.symm) = _
    rw [Measure.map_map e.symm.continuous.measurable (hXm t)]
    exact (integral_map (e.symm.continuous.measurable.comp (hXm t)).aemeasurable
      hgR.aestronglyMeasurable).trans
      (integral_congr_ae (Eventually.of_forall fun w => hgs Fin.revPerm (X t w).val))
  have hMmean : ∫ w, M T w ∂μ = 0 := by
    have he := hM.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le)
      (s := univ) (MeasurableSet.univ : MeasurableSet[D.filtration 0] univ)
    simp only [Measure.restrict_univ] at he
    rw [← he, integral_congr_ae hM₀]
    exact integral_zero Ω ℝ
  obtain ⟨C, hC⟩ := exists_nnreal_bound_of_compactSupport hGc hGK
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))
  let H (r : ℝ) (w : Ω) := G (X r.toNNReal w).val
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    ((measure_mono Set.Ioc_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top
      (μ := (volume : Measure ℝ)))).ne
  have hJoint := aestronglyMeasurable_uncurry_realTime_of_aeContinuous
    (P := μ) (fun t w => G (X t w).val)
    (fun t => (hGc.measurable.comp measurable_subtype_coe).comp (hXm t))
    (hX.1.1.continuous.mono fun _ hc => (hGc.comp continuous_subtype_val).comp hc)
  have hH : Integrable (fun p : ℝ × Ω => H p.1 p.2) (ν.prod μ) :=
    (integrable_const (C : ℝ)).mono'
      (hJoint.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
      (Eventually.of_forall fun p => hC _)
  have hInt : Integrable (fun w => ∫ r, H r w ∂ν) μ := hH.swap.integral_prod_left
  have hConst : Integrable (fun _ : Ω => f (e x).val) μ := integrable_const _
  have hFM : Integrable (fun w => f (e x).val + M T w) μ := hConst.add (hM.integrable T)
  have hInit : f (e x).val = f x.val := hsym Fin.revPerm x.val
  rw [hEval hf.continuous.measurable hsym T]
  calc
    _ = ∫ w, f (e x).val + M T w + (∫ r, H r w ∂ν) ∂μ :=
      integral_congr_ae (hdec.mono fun _ hd => hd T)
    _ = f x.val + ∫ r, ∫ w, H r w ∂μ ∂ν := by
      rw [integral_add hFM hInt, integral_add hConst (hM.integrable T), hMmean,
        add_zero, integral_const, probReal_univ, one_smul, hInit, ← integral_integral_swap (f := H) hH]
    _ = _ := by
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun r _ =>
        (hEval hGc.measurable hGs r.toNNReal).symm

local instance signedRowLocallyCompact (n : ℕ) : LocallyCompactSpace (Row n) :=
  (OrbitalBeta.Foundations.isClosed_row n).locallyCompactSpace

private noncomputable def signedEvalC0 {n : ℕ} (x : Row n) : C₀(Row n, ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun u => u x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : C₀(Row n, ℝ) →ₗ[ℝ] ℝ).mkContinuous 1
    fun u => by
      change ‖u.toBCF x‖ ≤ 1 * ‖u‖
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact u.toBCF.norm_coe_le_norm x

/-- The actual generator in the `C₀` norm is the closed symmetric
operator for the finite dynamics of §5. -/
theorem huaPickrellFinite_hasGeneratorValue_symmetric (s : ℂ) (n : ℕ)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin (n + 1))) y, f (y ∘ σ) = f y)
    (hK : HasCompactSupport f) :
    HasGeneratorValue (huaPickrellFinite_isFeller s n).operator
      (signedRowTestC0 f hf.continuous hK) (huaPickrellSymmetricGeneratorC0 s hf hsym hK) := by
  let F := huaPickrellFinite_isFeller s n
  let v := signedRowTestC0 f hf.continuous hK
  let g := huaPickrellSymmetricGeneratorC0 s hf hsym hK
  let u (r : ℝ) := F.operator r.toNNReal g
  have hu : Continuous u := (F.continuous_operator g).comp continuous_real_toNNReal
  have hu₀ : u 0 = g := by simp [u, F.operator_zero]
  have hdyn (T : ℝ≥0) : F.operator T v = v + ∫ r in 0..(T : ℝ), u r := by
    ext x
    change F.operator T v x = v x + signedEvalC0 x (∫ r in 0..(T : ℝ), u r)
    rw [← (signedEvalC0 x).intervalIntegral_comp_comm (hu.intervalIntegrable _ _),
      intervalIntegral.integral_of_le T.coe_nonneg, F.operator_apply]
    have he (r : ℝ) : signedEvalC0 x (u r) =
        ∫ y, huaPickrellSymmetricGeneratorExtension s f y.val
          ∂(huaPickrellFiniteSemigroup s n).kernel r.toNNReal x :=
      F.operator_apply r.toNNReal g x
    simp_rw [he]
    exact huaPickrellFinite_dynkin_symmetric s n x T hf hsym hK
  have hPrim := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := 0)
    (hu.intervalIntegrable _ _) hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  have hMean := hPrim.tendsto_slope_zero_right
  simp only [zero_add, intervalIntegral.integral_same, sub_zero, hu₀] at hMean
  change Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (F.operator t v - v)) (𝓝[>] 0) (𝓝 g)
  refine (hMean.comp tendsto_coe_time_zero_right).congr' ?_
  filter_upwards with t
  change (t : ℝ)⁻¹ • (∫ r in 0..(t : ℝ), u r) = (t : ℝ)⁻¹ • (F.operator t v - v)
  rw [hdyn, add_sub_cancel_left]

/-- The source test space lies in the domain of the actual finite
generator, for every complex parameter. -/
theorem huaPickrellSymmetricTests_le_generatorDomain (s : ℂ) (n : ℕ) :
    huaPickrellSymmetricTests (n + 1) ≤ generatorDomain (huaPickrellFinite_isFeller s n).operator := by
  rintro _ ⟨f, hf, hsym, hK, rfl⟩
  exact mem_generatorDomain_iff.mpr
    ⟨_, huaPickrellFinite_hasGeneratorValue_symmetric s n (hf.of_le (by simp)) hsym hK⟩

/-- The actual finite generator leaves the smooth symmetric compact test
space invariant, as asserted in the proof of Theorem 5.3. -/
theorem huaPickrellSymmetricTests_generator_invariant (s : ℂ) (n : ℕ)
    {v g : C₀(Row (n + 1), ℝ)} (hv : v ∈ huaPickrellSymmetricTests (n + 1))
    (hg : HasGeneratorValue (huaPickrellFinite_isFeller s n).operator v g) :
    g ∈ huaPickrellSymmetricTests (n + 1) := by
  obtain ⟨f, hf, hsym, hK, rfl⟩ := hv
  have he := hg.unique
    (huaPickrellFinite_hasGeneratorValue_symmetric s n (hf.of_le (by simp)) hsym hK)
  rw [he]
  exact huaPickrellSymmetricGenerator_mem_tests s hf hsym hK

end ISDE.Finite
