import ISDE.Finite.AlternatingTransitionTests
import ISDE.Finite.VandermondeTransform
import LaguerreEvolution.Internal.LaguerreSourceTransitionFamily
import LaguerreEvolution.Internal.ScalarItoFormula
import MatrixBougerol.ContinuousAdaptedPrimitive
import MatrixBougerol.ContinuousLocalItoLocality
import MatrixBougerol.GeneralLocalSDEUniqueness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Compact localization for the unscaled finite-particle equation.
The drift agrees with a global Lipschitz extension on any compact set
of strictly decreasing positive configurations. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousLocalItoLocality (continuousLocalIto_prefix_locality)
open MatrixBougerol.DeterministicExponentialIto (continuousLocalIto_of_zero)

/-- The source drift is smooth on the strict positive chamber. -/
theorem contDiffOn_unscaledInteractingDrift (η : ℝ) (N : ℕ) (m : WithTop ℕ∞) :
    ContDiffOn ℝ m (unscaledInteractingDrift η (N := N)) (strictPositiveFiniteChamber N) := by
  apply contDiffOn_pi.mpr
  intro i
  have he (j : Fin N) : ContDiffOn ℝ m (fun x : Fin N → ℝ => x j) (strictPositiveFiniteChamber N) :=
    (contDiff_pi.mp contDiff_id j).contDiffOn
  unfold unscaledInteractingDrift
  apply ((contDiffOn_const.mul (he i)).add contDiffOn_const).add
  apply ContDiffOn.sum
  intro j _
  by_cases hji : j = i
  · simpa only [ISDE.interaction, ite_eq_left hji] using
      (contDiffOn_const : ContDiffOn ℝ m (fun _ : Fin N → ℝ => (0 : ℝ)) (strictPositiveFiniteChamber N))
  · simp only [ISDE.interaction, ite_eq_right hji]
    exact ((he i).mul (he j)).div ((he i).sub (he j))
      (fun x hx => sub_ne_zero.mpr (hx.1.injective.ne (Ne.symm hji)))

/-- On every compact subset of the strict chamber the source drift is
Lipschitz in the sup norm on coordinate vectors. -/
theorem exists_lipschitzOnWith_unscaledInteractingDrift (η : ℝ) {N : ℕ} {K : Set (Fin N → ℝ)}
    (hK : IsCompact K) (hKs : K ⊆ strictPositiveFiniteChamber N) :
    ∃ L : ℝ≥0, LipschitzOnWith L (unscaledInteractingDrift η) K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro x hx
  obtain ⟨L, U, hU, hL⟩ := (((contDiffOn_unscaledInteractingDrift η N 1).contDiffAt
    ((isOpen_strictPositiveFiniteChamber N).mem_nhds (hKs hx))).exists_lipschitzOnWith)
  exact ⟨L, U, nhdsWithin_le_nhds hU, hL⟩

/-- A globally Lipschitz cutoff for the unscaled drift, agreeing on the
entire prescribed compact set, including its boundary. -/
theorem exists_unscaledInteractingDrift_cutoff (η : ℝ) {N : ℕ} {K : Set (Fin N → ℝ)}
    (hK : IsCompact K) (hKs : K ⊆ strictPositiveFiniteChamber N) :
    ∃ b : (Fin N → ℝ) → Fin N → ℝ, ∃ L : ℝ≥0,
      LipschitzWith L b ∧ EqOn (unscaledInteractingDrift η) b K := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_unscaledInteractingDrift η hK hKs
  obtain ⟨b, hb, heq⟩ := hL.extend_pi
  exact ⟨b, L, hb, heq⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {N : ℕ}

/-- The coordinate stochastic integral in the unscaled equation (79).
Coordinate `i` is driven by Brownian motion `i` with coefficient `X_i`. -/
noncomputable def unscaledParticleLocalIto (D : SourceBrownianBasis N Ω P)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hXa : StronglyAdapted D.filtration X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (i : Fin N) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
    (fun t ω => X t ω i)
    (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ h => (continuous_apply i).comp h)

/-- On a common Brownian basis, a globally Lipschitz extension of the
unscaled drift has pathwise uniqueness with the original diagonal noise. -/
theorem unscaledParticleCutoff_pathwise_unique (D : SourceBrownianBasis N Ω P)
    (b : (Fin N → ℝ) → Fin N → ℝ) (L : ℝ≥0) (hb : LipschitzWith L b)
    (ξ : Ω → Fin N → ℝ)
    (X Y : ℝ≥0 → Ω → Fin N → ℝ)
    (hXa : StronglyAdapted D.filtration X) (hYa : StronglyAdapted D.filtration Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) i, X T ω i = ξ ω i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i) + unscaledParticleLocalIto D X hXa hXc i T ω)
    (hY : ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) i, Y T ω i = ξ ω i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω) i) + unscaledParticleLocalIto D Y hYa hYc i T ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  let σ (x : Fin N → ℝ) (i j : Fin N) := if j = i then x i else 0
  have hσ (i j : Fin N) : LipschitzWith 1 (fun x => σ x i j) := by
    by_cases h : j = i
    · simpa only [σ, h, ite_true] using (LipschitzWith.eval (α := fun _ : Fin N => ℝ) i)
    · simpa only [σ, h, ite_false] using
        ((LipschitzWith.const (α := Fin N → ℝ) (0 : ℝ)).weaken (by positivity : (0 : ℝ≥0) ≤ 1))
  have hito (Z : ℝ≥0 → Ω → Fin N → ℝ) (hZa : StronglyAdapted D.filtration Z)
      (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) (i : Fin N) :
      ∀ᵐ ω ∂P, ∀ T, (∑ j, continuousLocalIto (D.brownian j) D.filtration
        (D.adapted j) (D.independent j) (fun t ω => σ (Z t ω) i j)
        (fun t => (hσ i j).continuous.comp_stronglyMeasurable (hZa t))
        (hZc.mono fun _ hc => (hσ i j).continuous.comp hc) T ω) =
        unscaledParticleLocalIto D Z hZa hZc i T ω := by
    have hzero (j : Fin N) (h : j ≠ i) :=
      continuousLocalIto_of_zero (D.brownian j) D.filtration (D.adapted j) (D.independent j)
        (fun t ω => σ (Z t ω) i j)
        (fun t => (hσ i j).continuous.comp_stronglyMeasurable (hZa t))
        (hZc.mono fun _ hc => (hσ i j).continuous.comp hc)
        (fun _ _ => ite_eq_right h)
    have hz (j : Fin N) : ∀ᵐ ω ∂P, j ≠ i → ∀ T,
        continuousLocalIto (D.brownian j) D.filtration (D.adapted j) (D.independent j)
          (fun t ω => σ (Z t ω) i j)
          (fun t => (hσ i j).continuous.comp_stronglyMeasurable (hZa t))
          (hZc.mono fun _ hc => (hσ i j).continuous.comp hc) T ω = 0 := by
      by_cases h : j = i
      · exact Eventually.of_forall fun _ hj => (hj h).elim
      · exact (hzero j h).mono fun _ he _ => he
    filter_upwards [ae_all_iff.mpr hz] with ω hω
    intro T
    rw [Finset.sum_eq_single i]
    · unfold unscaledParticleLocalIto
      apply congrFun (congrFun (MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
        (D.brownian i) D.filtration (D.adapted i) (D.independent i) _ _ _ _ _ _ ?_) T) ω
      funext t w
      simp [σ]
    · exact fun j _ hj => hω j hj T
    · simp
  apply MatrixBougerol.GeneralLocalSDEUniqueness.globally_lipschitz_pathwise_unique
    N N D.B D.brownian D.filtration D.adapted D.independent D.cross D.joint
    b σ L 1 (fun i => by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      exact (dist_le_pi_dist (b x) (b y) i).trans (hb.dist_le_mul x y))
    hσ ξ X Y hXa hYa hXc hYc
  · intro i T
    filter_upwards [hX, hito X hXa hXc i] with ω he hi
    rw [hi T]
    exact he T i
  · intro i T
    filter_upwards [hY, hito Y hYa hYc i] with ω he hi
    rw [hi T]
    exact he T i

/-- The original unscaled equation has pathwise uniqueness among
solutions confined to a given compact subset of the strict chamber. -/
theorem unscaledParticle_pathwise_unique_of_staysIn (D : SourceBrownianBasis N Ω P)
    (η : ℝ) {K : Set (Fin N → ℝ)} (hK : IsCompact K) (hKs : K ⊆ strictPositiveFiniteChamber N)
    (ξ : Ω → Fin N → ℝ)
    (X Y : ℝ≥0 → Ω → Fin N → ℝ)
    (hXa : StronglyAdapted D.filtration X) (hYa : StronglyAdapted D.filtration Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hXK : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ K) (hYK : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ K)
    (hX : ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) i, X T ω i = ξ ω i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), unscaledInteractingDrift η (X r.toNNReal ω) i) +
        unscaledParticleLocalIto D X hXa hXc i T ω)
    (hY : ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) i, Y T ω i = ξ ω i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), unscaledInteractingDrift η (Y r.toNNReal ω) i) +
        unscaledParticleLocalIto D Y hYa hYc i T ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  obtain ⟨b, L, hb, heq⟩ := exists_unscaledInteractingDrift_cutoff η hK hKs
  have replace_drift (Z : ℝ≥0 → Ω → Fin N → ℝ) (ω : Ω) (hZ : ∀ t, Z t ω ∈ K) (T : ℝ≥0) (i : Fin N) :
      (∫ r in Ioc (0 : ℝ) (T : ℝ), unscaledInteractingDrift η (Z r.toNNReal ω) i) =
        ∫ r in Ioc (0 : ℝ) (T : ℝ), b (Z r.toNNReal ω) i :=
    integral_congr_ae (Eventually.of_forall fun r => congrFun (heq (hZ r.toNNReal)) i)
  apply unscaledParticleCutoff_pathwise_unique D b L hb ξ X Y hXa hYa hXc hYc
  · filter_upwards [hXK,hX] with ω hk he T i
    rw [← replace_drift X ω hk T i]
    exact he T i
  · filter_upwards [hYK,hY] with ω hk he T i
    rw [← replace_drift Y ω hk T i]
    exact he T i

private noncomputable def particleLogCutoff (δ x : ℝ) : ℝ :=
  Real.smoothTransition (x / δ - 1) * Real.log x

private theorem contDiff_particleLogCutoff {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 (particleLogCutoff δ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hδ] with y hy
    have hs : y / δ - 1 ≤ 0 := by
      have hdiv : y / δ ≤ 1 := (div_le_iff₀ hδ).mpr (by simpa using hy.le)
      linarith only [hdiv]
    simp only [particleLogCutoff, Real.smoothTransition.zero_of_nonpos hs, zero_mul]
  · have hc : ContDiff ℝ 2 (fun y : ℝ => Real.smoothTransition (y / δ - 1)) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.div_const δ).sub contDiff_const)
    exact hc.contDiffAt.mul (Real.contDiffAt_log.mpr hx)

private theorem particleLogCutoff_jets {δ x : ℝ} (hδ : 0 < δ) (hx : 2 * δ < x) :
    particleLogCutoff δ x = Real.log x ∧
      deriv (particleLogCutoff δ) x = x⁻¹ ∧
      iteratedDeriv 2 (particleLogCutoff δ) x = -(x⁻¹ ^ 2) := by
  have heq : particleLogCutoff δ =ᶠ[𝓝 x] Real.log := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hs : 1 ≤ y / δ - 1 := by
      have hdiv : 2 ≤ y / δ := (le_div_iff₀ hδ).mpr hy.le
      linarith only [hdiv]
    simp only [particleLogCutoff, Real.smoothTransition.one_of_one_le hs, one_mul]
  refine ⟨heq.eq_of_nhds, heq.deriv_eq.trans (Real.deriv_log x), ?_⟩
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
    heq.deriv.deriv_eq, show deriv Real.log = (fun y : ℝ => y⁻¹) from funext Real.deriv_log]
  have hx0 : x ≠ 0 := (by linarith only [hδ, hx] : 0 < x).ne'
  rw [(hasDerivAt_inv hx0).deriv, inv_pow]

/-- The stochastic integral of the constant one against the selected particle driver. -/
noncomputable def particleOneIto (D : SourceBrownianBasis N Ω P) (i : Fin N) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
    (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
    (Eventually.of_forall fun _ => continuous_const)

/-- The logarithmic particle equation up to any compact strict-chamber prefix. -/
theorem particle_log_equation_on_prefix (D : SourceBrownianBasis N Ω P)
    (η : ℝ) (H : WithTop ℝ≥0) {K : Set (Fin N → ℝ)}
    (b : (Fin N → ℝ) → Fin N → ℝ) (hb : Continuous b) (hbK : EqOn (unscaledInteractingDrift η) b K)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hXa : StronglyAdapted D.filtration X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (i : Fin N)
    (hX : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) ≤ H → (∀ s ≤ T, X s ω ∈ K) →
      X T ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (T : ℝ), unscaledInteractingDrift η (X r.toNNReal ω) i) =
        unscaledParticleLocalIto D X hXa hXc i T ω)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : ∀ x ∈ K, 2 * δ < x i) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) ≤ H → (∀ s ≤ T, X s ω ∈ K) → ∀ t ≤ T,
      Real.log (X t ω i) - Real.log (X 0 ω i) = particleOneIto D i t ω +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (X r.toNNReal ω) i /
          X r.toNNReal ω i) - (t : ℝ) / 2 := by
  let U := fun t ω => X t ω i
  have hUa : StronglyAdapted D.filtration U :=
    fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) :=
    hXc.mono fun _ h => (continuous_apply i).comp h
  let a := fun t ω => b (X t ω) i
  have hba : StronglyAdapted D.filtration a := fun t =>
    ((continuous_apply i).comp hb).comp_stronglyMeasurable (hXa t)
  have hbc : ∀ᵐ ω ∂P, Continuous (fun t => a t ω) :=
    hXc.mono fun _ hc => ((continuous_apply i).comp hb).comp hc
  obtain ⟨hAa, hA0, hA⟩ := MatrixBougerol.ContinuousAdaptedPrimitive.adaptedTimePrimitive_joint_spec
    P D.filtration a hba hbc
  let M := unscaledParticleLocalIto D X hXa hXc i
  have hMs := continuousLocalIto_spec (D.brownian i) D.filtration (D.adapted i) (D.independent i) U hUa hUc
  have hM0 : M 0 =ᵐ[P] 0 :=
    continuousLocalIto_zero_time (D.brownian i) D.filtration (D.adapted i) (D.independent i) U hUa hUc
  let Z := fun t ω => U 0 ω + adaptedTimePrimitive a t ω + M t ω
  have hZa : StronglyAdapted D.filtration Z := fun t =>
    (((hUa 0).mono (D.filtration.mono bot_le)).add (hAa t)).add (hMs.1 t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hA,hMs.2.1] with ω ha hm
    exact (continuous_const.add ha.1).add hm
  have hZI (t : ℝ≥0) : (fun ω => Z t ω - Z 0 ω -
      ∫ r in Ioc (0 : ℝ) (t : ℝ), a r.toNNReal ω) =ᵐ[P] M t := by
    filter_upwards [hA,hM0] with ω ha hm
    change M 0 ω = 0 at hm
    dsimp only [Z]
    rw [ha.2.1 t, congrFun hA0 ω, hm]
    simp only [Pi.zero_apply]
    ring
  let f := particleLogCutoff δ
  have hf : ContDiff ℝ 2 f := contDiff_particleLogCutoff hδ
  obtain ⟨J, _, _, ⟨G, hG, hJ⟩, hFormula⟩ :=
    scalar_ito_C2_continuous (D.brownian i) D.filtration (D.adapted i) (D.independent i)
      Z a U hZa hZc (hA.mono fun _ h => h.2.2) hUa hUc hZI f hf
  let W := fun t ω => deriv f (Z t ω) * U t ω
  have hfd : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hWa : StronglyAdapted D.filtration W := fun t =>
    (hfd.comp_stronglyMeasurable (hZa t)).mul (hUa t)
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [hZc,hUc] with ω hz hu
    exact (hfd.comp hz).mul hu
  let I := continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i) W hWa hWc
  obtain ⟨_, _, L, hL, hI⟩ :=
    continuousLocalIto_spec (D.brownian i) D.filtration (D.adapted i) (D.independent i) W hWa hWc
  have hJI := continuous_local_ito_unique (D.brownian i).toIsPreBrownianReal D.filtration
    (D.adapted i) (D.independent i) W hWc J I G L
    (fun n => (hG n).2.2.1) (fun n => (hL n).2.2.1)
    (fun n => (hG n).2.2.2.2) (fun n => (hL n).2.2.2.2) hJ hI
  have hloc := continuousLocalIto_prefix_locality (D.brownian i) D.filtration (D.adapted i)
    (D.independent i) W (fun _ _ => 1) hWa (fun _ => stronglyMeasurable_const) hWc
    (Eventually.of_forall fun _ => continuous_const)
  filter_upwards [hX,hA,hFormula,hJI,hloc] with ω hX hA hF hEq hloc
  intro T hTH hT t ht
  have hZeq (s : ℝ≥0) (hs : s ≤ T) : Z s ω = X s ω i := by
    have heq := hX s ((WithTop.coe_le_coe.mpr hs).trans hTH) (fun r hr => hT r (hr.trans hs))
    have hI : (∫ r in Ioc (0 : ℝ) (s : ℝ), a r.toNNReal ω) =
        ∫ r in Ioc (0 : ℝ) (s : ℝ), unscaledInteractingDrift η (X r.toNNReal ω) i := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact (congrFun (hbK (hT _ ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hs))) i).symm
    change X s ω i - X 0 ω i - _ = M s ω at heq
    dsimp only [Z]
    rw [hA.2.1 s, hI]
    change X 0 ω i + _ + M s ω = _
    linarith only [heq]
  have hjets {s : ℝ≥0} (hs : s ≤ T) := particleLogCutoff_jets hδ (hsmall _ (hT s hs))
  have hn {s : ℝ≥0} (hs : s ≤ T) : X s ω i ≠ 0 :=
    (by linarith only [hδ, hsmall _ (hT s hs)] : 0 < X s ω i).ne'
  have hw (s : ℝ≥0) (hs : s ≤ T) : W s ω = 1 := by
    change deriv f (Z s ω) * X s ω i = 1
    rw [hZeq s hs, (hjets hs).2.1, inv_mul_cancel₀ (hn hs)]
  have hnoise : J t ω = particleOneIto D i t ω := (hEq t).trans (hloc T hw t ht)
  have h₁ : (∫ r in Ioc (0 : ℝ) (t : ℝ), deriv f (Z r.toNNReal ω) * a r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (X r.toNNReal ω) i / X r.toNNReal ω i := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrT : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    have hDrift := congrFun (hbK (hT _ hrT)) i
    change deriv f (Z r.toNNReal ω) * b (X r.toNNReal ω) i = _
    rw [hZeq _ hrT, (hjets hrT).2.1, ← hDrift]
    simp only [div_eq_mul_inv, mul_comm]
  have h₂ : (∫ r in Ioc (0 : ℝ) (t : ℝ), iteratedDeriv 2 f (Z r.toNNReal ω) * U r.toNNReal ω ^ 2) =
      -(t : ℝ) := by
    calc
      _ = ∫ _ in Ioc (0 : ℝ) (t : ℝ), (-1 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        have hrT : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
        change iteratedDeriv 2 f (Z r.toNNReal ω) * X r.toNNReal ω i ^ 2 = -1
        rw [hZeq _ hrT, (hjets hrT).2.2]
        field_simp [(hn hrT)]
      _ = _ := by simp [Real.volume_Ioc, measureReal_def]
  have he := hF t
  rw [hZeq t ht, hZeq 0 bot_le] at he
  have hft : f (X t ω i) = Real.log (X t ω i) := (hjets ht).1
  have hf0 : f (X 0 ω i) = Real.log (X 0 ω i) := (hjets bot_le).1
  rw [hft, hf0, hnoise, h₁, h₂] at he
  linarith only [he]

private theorem particle_eq_of_log_difference {K : Set (Fin N → ℝ)} (η : ℝ)
    (hK : IsCompact K) (hKs : K ⊆ strictPositiveFiniteChamber N)
    (X Y : ℝ≥0 → Fin N → ℝ) (hXc : Continuous X) (hYc : Continuous Y) (T : ℝ≥0)
    (hXK : ∀ t ≤ T, X t ∈ K) (hYK : ∀ t ≤ T, Y t ∈ K)
    (hI : ∀ t ≤ T, ∀ i,
      Real.log (X t i) - Real.log (Y t i) =
        (∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (X r.toNNReal) i / X r.toNNReal i) -
        ∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (Y r.toNNReal) i / Y r.toNNReal i) :
    ∀ t ≤ T, X t = Y t := by
  let E (x : Fin N → ℝ) (i : Fin N) := Real.exp (x i)
  let L (x : Fin N → ℝ) (i : Fin N) := Real.log (x i)
  let S := E ⁻¹' strictPositiveFiniteChamber N
  let K' := L '' K
  let g (x : Fin N → ℝ) (i : Fin N) := unscaledInteractingDrift η (E x) i / E x i
  have hE : ContDiff ℝ 1 E :=
    contDiff_pi.mpr fun i => Real.contDiff_exp.comp (contDiff_pi.mp contDiff_id i)
  have hS : IsOpen S := (isOpen_strictPositiveFiniteChamber N).preimage hE.continuous
  have hEL (x : Fin N → ℝ) (hx : x ∈ K) : E (L x) = x :=
    funext fun i => Real.exp_log ((hKs hx).2 i)
  have hK'S : K' ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    change E (L x) ∈ strictPositiveFiniteChamber N
    rw [hEL x hx]
    exact hKs hx
  have hL : ContinuousOn L K := continuousOn_pi.mpr fun i =>
    Real.continuousOn_log.comp (continuous_apply i).continuousOn fun x hx => by
      simpa only [mem_compl_iff, mem_singleton_iff] using ((hKs hx).2 i).ne'
  have hK' : IsCompact K' := hK.image_of_continuousOn hL
  have hg : ContDiffOn ℝ 1 g S := by
    have hg' : ContDiffOn ℝ 1 (unscaledInteractingDrift η ∘ E) S :=
      (contDiffOn_unscaledInteractingDrift η N 1).comp hE.contDiffOn (fun _ hx => hx)
    apply contDiffOn_pi.mpr
    intro i
    exact (contDiffOn_pi.mp hg' i).div (contDiffOn_pi.mp hE.contDiffOn i)
      (fun x _ => (Real.exp_pos (x i)).ne')
  obtain ⟨C, hC⟩ : ∃ C, LipschitzOnWith C g K' := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK'
    intro x hx
    obtain ⟨c,U,hU,hc⟩ := (hg.contDiffAt (hS.mem_nhds (hK'S hx))).exists_lipschitzOnWith
    exact ⟨c,U,nhdsWithin_le_nhds hU,hc⟩
  let A (Z : ℝ≥0 → Fin N → ℝ) (r : ℝ) := g (L (Z (min r.toNNReal T)))
  have hA (Z : ℝ≥0 → Fin N → ℝ) (hZ : Continuous Z) (hZK : ∀ t ≤ T, Z t ∈ K) :
      Continuous (A Z) :=
    hg.continuousOn.comp_continuous
      (hL.comp_continuous (hZ.comp (continuous_real_toNNReal.min continuous_const))
        (fun r => hZK _ (min_le_right _ _)))
      (fun r => hK'S (mem_image_of_mem L (hZK _ (min_le_right _ _))))
  have hAI (Z : ℝ≥0 → Fin N → ℝ) (hZK : ∀ t ≤ T, Z t ∈ K) (t : ℝ≥0) (ht : t ≤ T) (i : Fin N) :
      (∫ r in Ioc (0 : ℝ) (t : ℝ), A Z r i) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (Z r.toNNReal) i / Z r.toNNReal i := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrT : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    change g (L (Z (min r.toNNReal T))) i = unscaledInteractingDrift η (Z r.toNNReal) i / Z r.toNNReal i
    rw [min_eq_left hrT]
    dsimp only [g]
    rw [hEL _ (hZK _ hrT)]
  let a (r : ℝ) := A X r - A Y r
  have ha : Continuous a := (hA X hXc hXK).sub (hA Y hYc hYK)
  let p (u : ℝ) (i : Fin N) := ∫ r in (0 : ℝ)..u, a r i
  have hp (u : ℝ) : HasDerivAt p (a u) u := hasDerivAt_pi.mpr fun i => by
    have hc := (continuous_apply i).comp ha
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hpI (t : ℝ≥0) (ht : t ≤ T) : p (t : ℝ) = L (X t) - L (Y t) := by
    funext i
    have hix : IntervalIntegrable (fun r : ℝ => A X r i) volume 0 (t : ℝ) :=
      ((continuous_apply i).comp (hA X hXc hXK)).intervalIntegrable _ _
    have hiy : IntervalIntegrable (fun r : ℝ => A Y r i) volume 0 (t : ℝ) :=
      ((continuous_apply i).comp (hA Y hYc hYK)).intervalIntegrable _ _
    change (∫ r in (0 : ℝ)..(t : ℝ), A X r i - A Y r i) = Real.log (X t i) - Real.log (Y t i)
    rw [hI t ht i, intervalIntegral.integral_sub hix hiy]
    simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
    rw [hAI X hXK t ht i, hAI Y hYK t ht i]
  have hz : ∀ u ∈ Icc (0 : ℝ) (T : ℝ), p u = 0 := by
    apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := (C : ℝ))
      (f' := a) (continuous_iff_continuousAt.mpr (fun u => (hp u).continuousAt)).continuousOn
      (fun u _ => (hp u).hasDerivWithinAt)
    · funext i
      simp [p]
    · intro u hu
      have ht : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hu.2.le
      have hp' : p u = L (X u.toNNReal) - L (Y u.toNNReal) := by
        simpa only [Real.coe_toNNReal u hu.1] using hpI u.toNNReal ht
      change ‖g (L (X (min u.toNNReal T))) - g (L (Y (min u.toNNReal T)))‖ ≤ (C : ℝ) * ‖p u‖
      rw [min_eq_left ht, hp']
      simpa only [dist_eq_norm] using
        hC.dist_le_mul _ (mem_image_of_mem L (hXK _ ht)) _ (mem_image_of_mem L (hYK _ ht))
  intro t ht
  have h := sub_eq_zero.mp ((hpI t ht).symm.trans (hz (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩))
  simpa only [hEL _ (hXK _ ht), hEL _ (hYK _ ht)] using congrArg E h

/-- Same-driver pathwise uniqueness on any common compact prefix ending
at or before the given horizon. The horizon can also be infinite. -/
theorem unscaledParticle_pathwise_unique_on_compact_prefix_through
    (D : SourceBrownianBasis N Ω P) (η : ℝ) (H : WithTop ℝ≥0)
    {K : Set (Fin N → ℝ)} (hK : IsCompact K) (hKs : K ⊆ strictPositiveFiniteChamber N)
    (X Y : ℝ≥0 → Ω → Fin N → ℝ)
    (hXa : StronglyAdapted D.filtration X) (hYa : StronglyAdapted D.filtration Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (h0 : X 0 =ᵐ[P] Y 0)
    (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ H → (∀ s ≤ t, X s ω ∈ K) → ∀ i,
      X t ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (X r.toNNReal ω) i) =
        unscaledParticleLocalIto D X hXa hXc i t ω)
    (hY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ H → (∀ s ≤ t, Y s ω ∈ K) → ∀ i,
      Y t ω i - Y 0 ω i - (∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (Y r.toNNReal ω) i) =
        unscaledParticleLocalIto D Y hYa hYc i t ω) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) ≤ H → (∀ s ≤ T, X s ω ∈ K ∧ Y s ω ∈ K) →
      ∀ t ≤ T, X t ω = Y t ω := by
  have hδ (i : Fin N) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, 2 * δ < x i := by
    obtain ⟨r, hr, hrK⟩ := hK.exists_forall_le' (continuous_apply i).continuousOn
      (fun x hx => (hKs hx).2 i)
    exact ⟨r / 3, by positivity, fun x hx => by linarith only [hr, hrK x hx]⟩
  choose δ hδ hsmall using hδ
  obtain ⟨b, L, hb, hbK⟩ := exists_unscaledInteractingDrift_cutoff η hK hKs
  have hx := ae_all_iff.mpr fun i => particle_log_equation_on_prefix D η H b hb.continuous hbK X hXa hXc i
    (hX.mono fun _ he t ht hK => he t ht hK i) (hδ i) (hsmall i)
  have hy := ae_all_iff.mpr fun i => particle_log_equation_on_prefix D η H b hb.continuous hbK Y hYa hYc i
    (hY.mono fun _ he t ht hK => he t ht hK i) (hδ i) (hsmall i)
  filter_upwards [h0,hXc,hYc,hx,hy] with ω h0 hcX hcY hlogX hlogY
  intro T hTH hT
  apply particle_eq_of_log_difference η hK hKs (fun t => X t ω) (fun t => Y t ω) hcX hcY T
    (fun s hs => (hT s hs).1) (fun s hs => (hT s hs).2)
  intro t ht i
  have hx := hlogX i T hTH (fun s hs => (hT s hs).1) t ht
  have hy := hlogY i T hTH (fun s hs => (hT s hs).2) t ht
  have hz : Real.log (X 0 ω i) = Real.log (Y 0 ω i) := congrArg (fun x => Real.log (x i)) h0
  linarith only [hx, hy, hz]

/-- Same-driver pathwise uniqueness on every common compact prefix of the
strict positive chamber. One probability-one event works for all prefix
endpoints, so the result applies up to common exits from these compacts. -/
theorem unscaledParticle_pathwise_unique_on_compact_prefix (D : SourceBrownianBasis N Ω P)
    (η : ℝ) {K : Set (Fin N → ℝ)} (hK : IsCompact K) (hKs : K ⊆ strictPositiveFiniteChamber N)
    (X Y : ℝ≥0 → Ω → Fin N → ℝ)
    (hXa : StronglyAdapted D.filtration X) (hYa : StronglyAdapted D.filtration Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (h0 : X 0 =ᵐ[P] Y 0)
    (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (∀ s ≤ t, X s ω ∈ K) → ∀ i,
      X t ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (X r.toNNReal ω) i) =
        unscaledParticleLocalIto D X hXa hXc i t ω)
    (hY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (∀ s ≤ t, Y s ω ∈ K) → ∀ i,
      Y t ω i - Y 0 ω i - (∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (Y r.toNNReal ω) i) =
        unscaledParticleLocalIto D Y hYa hYc i t ω) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∀ s ≤ T, X s ω ∈ K ∧ Y s ω ∈ K) →
      ∀ t ≤ T, X t ω = Y t ω :=
  (unscaledParticle_pathwise_unique_on_compact_prefix_through D η ⊤ hK hKs X Y hXa hYa hXc hYc h0
    (hX.mono fun _ h t _ => h t) (hY.mono fun _ h t _ => h t)).mono fun _ h t => h t le_top

end ISDE.Finite
