module

public import LaguerreEvolution.Internal.ContinuousLocalItoFiniteEnergy
public import LaguerreEvolution.Internal.ScalarItoFormula
public import LaguerreEvolution.Internal.SynchronousItoDifference
public import LaguerreEvolution.Internal.AbsoluteDriftLimit
public import LaguerreEvolution.Internal.AbsoluteSignCalculus
public import LaguerreEvolution.Internal.LaguerreDriftDissipativity
import Mathlib.Tactic

/-! Finite-energy scalar Itô and exact absolute-value comparison for actual
unbounded Laguerre diffusions driven by the same Brownian motion. -/
@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ}

set_option backward.isDefEq.respectTransparency false in
lemma continuousLocalIto_eq_own_terminal
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0)
    (H : predictableL2Closure ℱ P)
    (hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T) :
    continuousLocalIto hB ℱ hBa hind K hKa hKc T =ᵐ[P]
      itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
  have henergy := ((Lp.memLp H.val).ae_eq hH).integrable_sq
  have he : finiteEnergyAdaptedInput ℱ K hKa hKc T henergy = H :=
    Subtype.ext (Lp.ext ((finiteEnergyAdaptedInput_spec ℱ K hKa hKc T henergy).1.trans hH.symm))
  simpa only [he] using continuousLocalIto_eq_finiteEnergy_terminal hB ℱ hBa hind K hKa hKc T henergy

set_option backward.isDefEq.respectTransparency false in
lemma scalar_ito_C2_finiteEnergy
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hXI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
      (fun ω => X T ω-X 0 ω-∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P]
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (henergy : ∀ T, Integrable (fun z =>
      horizonIntegrand (fun t ω => deriv f (X t ω)*K t ω) T z ^ 2) (volume.prod P)) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
      (∀ T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => deriv f (X t ω)*K t ω) T ∧
        I T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
      ∀ᵐ ω ∂P, ∀ T, f (X T ω)-f (X 0 ω) = I T ω+
        (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv f (X r.toNNReal ω)*a r.toNNReal ω)+
        (1/2 : ℝ)*∫ r in Ioc (0 : ℝ) (T : ℝ),
          iteratedDeriv 2 f (X r.toNNReal ω)*K r.toNNReal ω ^ 2 := by
  have hres (T) : (fun ω => X T ω-X 0 ω-∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P]
      continuousLocalIto hB ℱ hBa hind K hKa hKc T := by
    obtain ⟨H,hH,hX⟩ := hXI T
    exact hX.trans (continuousLocalIto_eq_own_terminal hB ℱ hBa hind K hKa hKc T H hH).symm
  obtain ⟨J,_hJa,_hJc,⟨G,hG,hJchar⟩,hIto⟩ :=
    scalar_ito_C2_continuous hB ℱ hBa hind X a K hXa hXc ha hKa hKc hres f hf
  have hfd : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  let L := fun t ω => deriv f (X t ω)*K t ω
  have hLa : StronglyAdapted ℱ L := fun t => (hfd.comp_stronglyMeasurable (hXa t)).mul (hKa t)
  have hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω) := by
    filter_upwards [hXc,hKc] with ω hx hk
    exact (hfd.comp hx).mul hk
  let I := continuousLocalIto hB ℱ hBa hind L hLa hLc
  obtain ⟨hIa,hIc,N,hN,hIchar⟩ := continuousLocalIto_spec hB ℱ hBa hind L hLa hLc
  have heq := continuous_local_ito_unique hB.toIsPreBrownianReal ℱ hBa hind L hLc J I G N
    (fun n => (hG n).2.2.1) (fun n => (hN n).2.2.1)
    (fun n => (hG n).2.2.2.2) (fun n => (hN n).2.2.2.2) hJchar hIchar
  refine ⟨I,hIa,continuousLocalIto_martingale_of_finiteEnergy hB ℱ hBa hind L hLa hLc henergy,
    hIc,(fun T => continuousLocalIto_memLp_of_finiteEnergy hB ℱ hBa hind L hLa hLc T (henergy T)),
    continuousLocalIto_own_terminal_of_finiteEnergy hB ℱ hBa hind L hLa hLc henergy,?_⟩
  filter_upwards [hIto,heq] with ω hi he T
  simpa only [he T] using hi T

set_option backward.isDefEq.respectTransparency false in
lemma predictableL2_dominated_tendsto
    (ℱ : Filtration ℝ≥0 mΩ) (F : ℕ → ℝ × Ω → ℝ) (g d : ℝ × Ω → ℝ)
    (H : ℕ → predictableL2Closure ℱ P) (G : predictableL2Closure ℱ P)
    (hH : ∀ n, ((H n).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] F n)
    (hG : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] g)
    (hd : MemLp d 2 (volume.prod P))
    (hb : ∀ n, ∀ᵐ z ∂volume.prod P, ‖F n z‖ ≤ ‖d z‖)
    (hlim : ∀ᵐ z ∂volume.prod P, Tendsto (fun n => F n z) atTop (𝓝 (g z))) :
    Tendsto H atTop (𝓝 G) := by
  have hF (n) : MemLp (F n) 2 (volume.prod P) := (Lp.memLp (H n).val).ae_eq (hH n)
  obtain ⟨hg,hconv⟩ := realL2_dominated_limit F g d hF hd hb hlim
  have he : hg.toLp g = G.val := Lp.ext (hg.coeFn_toLp.trans hG.symm)
  have hn (n) : (hF n).toLp (F n) = (H n).val :=
    Lp.ext ((hF n).coeFn_toLp.trans (hH n).symm)
  simp only [he,hn] at hconv
  exact tendsto_subtype_rng.mpr hconv

lemma laguerre_absolute_correction_bound (n : ℕ) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ iteratedDeriv 2 (dyadicAbsolute n) (x - y) *
        (laguerreItoDiffusion x - laguerreItoDiffusion y) ^ 2 ∧
      iteratedDeriv 2 (dyadicAbsolute n) (x - y) *
        (laguerreItoDiffusion x - laguerreItoDiffusion y) ^ 2 ≤ 8 / (n + 1 : ℝ) := by
  rw [iteratedDeriv_two_dyadicAbsolute]
  have hc := dyadicAbsoluteCurvature_nonneg n (x - y)
  refine ⟨mul_nonneg hc (sq_nonneg _), ?_⟩
  calc
    _ ≤ dyadicAbsoluteCurvature n (x - y) * (4 * |x - y|) :=
      mul_le_mul_of_nonneg_left (laguerreItoDiffusion_sub_sq_le x y hx hy) hc
    _ = 4 * (|x - y| * dyadicAbsoluteCurvature n (x - y)) := by ring
    _ ≤ 4 * (2 / (n + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (dyadicAbsolute_weighted_curvature_le n (x - y)) (by norm_num)
    _ = _ := by ring

lemma laguerre_absolute_correction_integral_bound (n : ℕ) (x y : ℝ≥0 → ℝ)
    (hxc : Continuous x) (hyc : Continuous y)
    (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t) (T : ℝ≥0) :
    0 ≤ (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ),
        iteratedDeriv 2 (dyadicAbsolute n) (x r.toNNReal - y r.toNNReal) *
          (laguerreItoDiffusion (x r.toNNReal) - laguerreItoDiffusion (y r.toNNReal)) ^ 2 ∧
      (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
        iteratedDeriv 2 (dyadicAbsolute n) (x r.toNNReal - y r.toNNReal) *
          (laguerreItoDiffusion (x r.toNNReal) - laguerreItoDiffusion (y r.toNNReal)) ^ 2) ≤
        4 * T / (n + 1 : ℝ) := by
  let q := fun r : ℝ => iteratedDeriv 2 (dyadicAbsolute n) (x r.toNNReal - y r.toNNReal) *
    (laguerreItoDiffusion (x r.toNNReal) - laguerreItoDiffusion (y r.toNNReal)) ^ 2
  have hcont : Continuous q :=
    ((((contDiff_dyadicAbsolute n).continuous_iteratedDeriv' 2).comp (hxc.sub hyc)).mul
      (((laguerreItoDiffusion_continuous.comp hxc).sub
        (laguerreItoDiffusion_continuous.comp hyc)).pow 2)).comp continuous_real_toNNReal
  have hi : IntegrableOn q (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hcont.intervalIntegrable 0 T)
  have hq (r : ℝ) : 0 ≤ q r ∧ q r ≤ 8 / (n + 1 : ℝ) :=
    laguerre_absolute_correction_bound n _ _ (hx _) (hy _)
  have hn : 0 ≤ ∫ r in Ioc (0 : ℝ) (T : ℝ), q r := integral_nonneg (fun r => (hq r).1)
  have hb := integral_mono hi (integrable_const (8 / (n + 1 : ℝ))) (fun r => (hq r).2)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero, smul_eq_mul] at hb
  change 0 ≤ (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), q r) ∧ _
  constructor
  · positivity
  · have hmul := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    convert hmul using 1
    ring

lemma tendsto_laguerre_absolute_correction_integral (x y : ℝ≥0 → ℝ)
    (hxc : Continuous x) (hyc : Continuous y)
    (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t) (T : ℝ≥0) :
    Tendsto (fun n => (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ),
      iteratedDeriv 2 (dyadicAbsolute n) (x r.toNNReal - y r.toNNReal) *
        (laguerreItoDiffusion (x r.toNNReal) - laguerreItoDiffusion (y r.toNNReal)) ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 4 * T / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 * T : ℝ)
  apply squeeze_zero_norm (fun n => ?_) hlim
  rw [Real.norm_eq_abs, abs_of_nonneg (laguerre_absolute_correction_integral_bound n x y hxc hyc hx hy T).1]
  exact (laguerre_absolute_correction_integral_bound n x y hxc hyc hx hy T).2


omit [IsProbabilityMeasure P] in
lemma horizonIntegrand_memLp_of_norm_le
    (K L : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hK : MemLp (horizonIntegrand K T) 2 (volume.prod P))
    (hLm : AEStronglyMeasurable (horizonIntegrand L T) (volume.prod P))
    (hb : ∀ t ω, ‖L t ω‖ ≤ ‖K t ω‖) :
    MemLp (horizonIntegrand L T) 2 (volume.prod P) := by
  apply hK.of_le hLm
  apply Eventually.of_forall
  intro z
  by_cases hz : z ∈ itoTimeWindow T
  · simpa only [horizonIntegrand,indicator_of_mem hz] using hb z.1.toNNReal z.2
  · simp only [horizonIntegrand,indicator_of_notMem hz,norm_zero,le_refl]

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_absolute_difference_ito
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (X Y a b : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (hX : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω)
    (hY : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Y t ω)
    (hXI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X t ω)) T ∧
      (fun ω => X T ω-X 0 ω-∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P]
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (hYI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (Y t ω)) T ∧
      (fun ω => Y T ω-Y 0 ω-∫ r in Ioc (0 : ℝ) (T : ℝ), b r.toNNReal ω) =ᵐ[P]
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
      (∀ T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => Real.sign (X t ω-Y t ω)*
            (laguerreItoDiffusion (X t ω)-laguerreItoDiffusion (Y t ω))) T ∧
        I T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
      (∀ T, (∫ ω, I T ω ∂P) = 0) ∧
      ∀ᵐ ω ∂P, ∀ T, |X T ω-Y T ω|-|X 0 ω-Y 0 ω| = I T ω+
        ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.sign (X r.toNNReal ω-Y r.toNNReal ω)*
          (a r.toNNReal ω-b r.toNNReal ω) := by
  let Z := fun t ω => X t ω-Y t ω
  let D := fun t ω => a t ω-b t ω
  let K := fun t ω => laguerreItoDiffusion (X t ω)-laguerreItoDiffusion (Y t ω)
  let L := fun t ω => Real.sign (Z t ω)*K t ω
  have hZa : StronglyAdapted ℱ Z := fun t => (hXa t).sub (hYa t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hXc,hYc] with ω hx hy
    exact hx.sub hy
  have hD : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => D r.toNNReal ω) volume s t := by
    filter_upwards [ha,hb] with ω haω hbω
    exact fun s t => (haω s t).sub (hbω s t)
  have hKa : StronglyAdapted ℱ K := fun t =>
    (laguerreItoDiffusion_continuous.comp_stronglyMeasurable (hXa t)).sub
      (laguerreItoDiffusion_continuous.comp_stronglyMeasurable (hYa t))
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [hXc,hYc] with ω hx hy
    exact (laguerreItoDiffusion_continuous.comp hx).sub (laguerreItoDiffusion_continuous.comp hy)
  have hZI := scalar_ito_representation_sub hB.toIsPreBrownianReal ℱ hBa hind X Y a b
    (fun t ω => laguerreItoDiffusion (X t ω)) (fun t ω => laguerreItoDiffusion (Y t ω))
    ha hb hXI hYI
  have hK2 (T) : MemLp (horizonIntegrand K T) 2 (volume.prod P) := by
    obtain ⟨H,hH,_hres⟩ := hZI T
    exact (Lp.memLp H.val).ae_eq hH
  have hLcont : Continuous (fun z : ℝ × ℝ => Real.sign (z.1-z.2)*
      (laguerreItoDiffusion z.1-laguerreItoDiffusion z.2)) :=
    signed_difference_continuous laguerreItoDiffusion laguerreItoDiffusion_continuous
  have hLa : StronglyAdapted ℱ L := fun t => hLcont.comp_stronglyMeasurable ((hXa t).prodMk (hYa t))
  have hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω) := by
    filter_upwards [hXc,hYc] with ω hx hy
    exact hLcont.comp (hx.prodMk hy)
  have hLb (t ω) : ‖L t ω‖ ≤ ‖K t ω‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (show ‖Real.sign (Z t ω)‖ ≤ 1 by simpa only [Real.norm_eq_abs] using real_sign_abs_le_one _)
      (norm_nonneg _)).trans_eq (one_mul _)
  have hLE (T) : Integrable (fun z => horizonIntegrand L T z ^ 2) (volume.prod P) :=
    (horizonIntegrand_memLp_of_norm_le K L T (hK2 T)
      (horizonIntegrand_aestronglyMeasurable_of_continuous_adapted ℱ L hLa hLc T) hLb).integrable_sq
  let I := continuousLocalIto hB ℱ hBa hind L hLa hLc
  have hIa : StronglyAdapted ℱ I := (continuousLocalIto_spec hB ℱ hBa hind L hLa hLc).1
  have hIc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω) := (continuousLocalIto_spec hB ℱ hBa hind L hLa hLc).2.1
  have hIm : Martingale I ℱ P := continuousLocalIto_martingale_of_finiteEnergy hB ℱ hBa hind L hLa hLc hLE
  have hI2 (T) : MemLp (I T) 2 P := continuousLocalIto_memLp_of_finiteEnergy hB ℱ hBa hind L hLa hLc T (hLE T)
  have hIH := continuousLocalIto_own_terminal_of_finiteEnergy hB ℱ hBa hind L hLa hLc hLE
  let J := fun T ω => |Z T ω|-|Z 0 ω|-
    ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.sign (Z r.toNNReal ω)*D r.toNNReal ω
  have hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω) := by
    filter_upwards [hZc,hD] with ω hz hd
    exact ((hz.abs.sub continuous_const).sub (timeIntegralPrimitive_continuous _
      (sign_drift_intervalIntegrable _ (fun t => D t ω) hz hd)))
  have heq (T : ℝ≥0) : I T =ᵐ[P] J T := by
    let Kn := fun m t ω => deriv (dyadicAbsolute m) (Z t ω)*K t ω
    have hna (m) : StronglyAdapted ℱ (Kn m) := by
      intro t
      change StronglyMeasurable[ℱ t] (fun ω => deriv (dyadicAbsolute m) (Z t ω)*K t ω)
      simp_rw [deriv_dyadicAbsolute]
      exact ((dyadicAbsoluteSlope_continuous m).comp_stronglyMeasurable (hZa t)).mul (hKa t)
    have hnc (m) : ∀ᵐ ω ∂P, Continuous (fun t => Kn m t ω) := by
      filter_upwards [hZc,hKc] with ω hz hk
      change Continuous (fun t => deriv (dyadicAbsolute m) (Z t ω)*K t ω)
      simp_rw [deriv_dyadicAbsolute]
      exact ((dyadicAbsoluteSlope_continuous m).comp hz).mul hk
    have hnb (m t ω) : ‖Kn m t ω‖ ≤ ‖K t ω‖ := by
      dsimp only [Kn]
      rw [norm_mul,deriv_dyadicAbsolute]
      exact (mul_le_mul_of_nonneg_right
        (show ‖dyadicAbsoluteSlope m (Z t ω)‖ ≤ 1 by
          simpa only [Real.norm_eq_abs] using dyadicAbsoluteSlope_abs_le_one m (Z t ω))
        (norm_nonneg _)).trans_eq (one_mul _)
    have hNE (m S) : Integrable (fun z => horizonIntegrand (Kn m) S z ^ 2) (volume.prod P) :=
      (horizonIntegrand_memLp_of_norm_le K (Kn m) S (hK2 S)
        (horizonIntegrand_aestronglyMeasurable_of_continuous_adapted ℱ (Kn m) (hna m) (hnc m) S)
        (hnb m)).integrable_sq
    choose M _hMa _hMm _hMc _hM2 hMH hIto using fun m =>
      scalar_ito_C2_finiteEnergy hB ℱ hBa hind Z D K hZa hZc hD hKa hKc hZI
        (dyadicAbsolute m) (contDiff_dyadicAbsolute m) (hNE m)
    choose H hH hM using fun m => hMH m T
    obtain ⟨G,hG,hIG⟩ := hIH T
    have hbraw (m) : ∀ᵐ z ∂volume.prod P,
        ‖horizonIntegrand (Kn m) T z‖ ≤ ‖horizonIntegrand K T z‖ := by
      apply Eventually.of_forall
      intro z
      by_cases hz : z ∈ itoTimeWindow T
      · simpa only [horizonIntegrand,indicator_of_mem hz] using hnb m z.1.toNNReal z.2
      · simp only [horizonIntegrand,indicator_of_notMem hz,norm_zero,le_refl]
    have hlim : ∀ᵐ z ∂volume.prod P, Tendsto (fun m => horizonIntegrand (Kn m) T z) atTop
        (𝓝 (horizonIntegrand L T z)) := by
      apply Eventually.of_forall
      intro z
      by_cases hz : z ∈ itoTimeWindow T
      · simpa only [horizonIntegrand,indicator_of_mem hz,Kn,deriv_dyadicAbsolute,L] using
          (tendsto_dyadicAbsoluteSlope (Z z.1.toNNReal z.2)).mul_const (K z.1.toNNReal z.2)
      · simp only [horizonIntegrand,indicator_of_notMem hz]
        exact tendsto_const_nhds
    have hconv := tendstoInMeasure_of_tendsto_Lp
      (itoTerminalIsometry_tendsto hB.toIsPreBrownianReal ℱ hBa hind atTop H G
        (predictableL2_dominated_tendsto ℱ (fun m => horizonIntegrand (Kn m) T)
          (horizonIntegrand L T) (horizonIntegrand K T) H G hH hG (hK2 T) hbraw hlim))
    obtain ⟨ns,hns,hterm⟩ := hconv.exists_seq_tendsto_ae
    filter_upwards [hterm,ae_all_iff.mpr hM,ae_all_iff.mpr hIto,hIG,hXc,hYc,hX,hY,hD] with
      ω htermω hMω hItoω hIGω hxc hyc hx hy hdω
    have hz : Continuous (fun t => Z t ω) := hxc.sub hyc
    have hφ := ((tendsto_dyadicAbsolute (Z T ω)).sub
      (tendsto_dyadicAbsolute (Z 0 ω))).comp hns.tendsto_atTop
    have hd := (tendsto_dyadicSlope_drift_integral _ (fun t => D t ω) hz hdω T).comp hns.tendsto_atTop
    have hq : Tendsto (fun m => (1/2 : ℝ)*∫ r in Ioc (0 : ℝ) (T : ℝ),
        dyadicAbsoluteCurvature (ns m) (Z r.toNNReal ω)*K r.toNNReal ω ^ 2) atTop (𝓝 0) := by
      simpa only [iteratedDeriv_two_dyadicAbsolute,Z,K,Function.comp_def] using
        (tendsto_laguerre_absolute_correction_integral _ _ hxc hyc hx hy T).comp hns.tendsto_atTop
    have hl := (hφ.sub hd).sub hq
    have hsame : ∀ m, (dyadicAbsolute (ns m) (Z T ω)-dyadicAbsolute (ns m) (Z 0 ω)-
        (∫ r in Ioc (0 : ℝ) (T : ℝ), dyadicAbsoluteSlope (ns m) (Z r.toNNReal ω)*D r.toNNReal ω))-
        (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (T : ℝ),
          dyadicAbsoluteCurvature (ns m) (Z r.toNNReal ω)*K r.toNNReal ω ^ 2) =
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind (H (ns m)) ω := by
      intro m
      have hi := hItoω (ns m) T
      have hm := hMω (ns m)
      simp only [deriv_dyadicAbsolute,iteratedDeriv_two_dyadicAbsolute] at hi
      linarith only [hi,hm]
    have hh := tendsto_nhds_unique htermω (hl.congr' (Eventually.of_forall hsame))
    change I T ω = |Z T ω|-|Z 0 ω|-_
    simpa only [sub_zero] using hIGω.trans hh
  have hcommon := continuous_process_indistinguishable I J hIc hJc heq
  refine ⟨I,hIa,hIm,hIc,hI2,hIH,
    continuousLocalIto_zero_mean_of_finiteEnergy hB ℱ hBa hind L hLa hLc hLE,?_⟩
  filter_upwards [hcommon] with ω hω T
  have h := hω T
  change I T ω = |Z T ω|-|Z 0 ω|-_ at h
  change |Z T ω|-|Z 0 ω| = I T ω+_
  linarith only [h]

end LaguerreGeneral.Internal
