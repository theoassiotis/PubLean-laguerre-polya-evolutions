import ISDE.Intertwiners.HuaPickrellBoundary
import OrbitalBeta.Foundations.OVPointConfiguration

/-! The probabilistic step from the finite small-square estimate in
Qiu, arXiv:1410.1167v1, Proposition 2.2, to the absence of a Gaussian
remainder in the Hua–Pickrell boundary law (Theorem 2.1). -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

/-- The sum of squares of the row points of absolute value at most `ε`
after dividing each coordinate by the rank `n+1`. -/
def huaPickrellFiniteSmallSquare (n : ℕ) (ε : ℝ) (b : Row (n + 1)) : ℝ :=
  ∑ j : Fin (n + 1), if |b.val j / (n + 1 : ℕ)| ≤ ε then (b.val j / (n + 1 : ℕ)) ^ 2 else 0

theorem measurable_huaPickrellFiniteSmallSquare (n : ℕ) (ε : ℝ) :
    Measurable (huaPickrellFiniteSmallSquare n ε) := by
  unfold huaPickrellFiniteSmallSquare
  apply Finset.measurable_sum
  intro j _
  have hj : Measurable (fun b : Row (n + 1) => b.val j / (n + 1 : ℕ)) :=
    ((measurable_pi_apply j).comp measurable_subtype_coe).div_const _
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hj) measurable_const)
    (hj.pow_const _) measurable_const

/-- The uniform finite-level estimate from Qiu, Proposition 2.2, restricted
to the cutoffs used to deduce Theorem 2.1. -/
def HuaPickrellFiniteSmallSquareBound (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n ε, 0 < ε → ε ≤ 1 →
    (∫⁻ b, ENNReal.ofReal (huaPickrellFiniteSmallSquare n ε b)
      ∂(huaPickrellSignedRow s hs n : Measure (Row (n + 1)))) ≤ ENNReal.ofReal (C * ε)

private def squareAwayFromZero (ε x : ℝ) : ℝ :=
  x ^ 2 * max 0 (min 1 (2 * |x| / ε - 1))

private theorem continuous_squareAwayFromZero (ε : ℝ) :
    Continuous (squareAwayFromZero ε) := by
  unfold squareAwayFromZero
  fun_prop

private theorem squareAwayFromZero_nonneg (ε x : ℝ) : 0 ≤ squareAwayFromZero ε x :=
  mul_nonneg (sq_nonneg x) (le_max_left _ _)

private theorem squareAwayFromZero_le (ε x : ℝ) : squareAwayFromZero ε x ≤ x ^ 2 := by
  unfold squareAwayFromZero
  have h : max 0 (min 1 (2 * |x| / ε - 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left h (sq_nonneg x)

private theorem squareAwayFromZero_eq_zero {ε x : ℝ} (hε : 0 < ε) (hx : |x| < ε / 2) :
    squareAwayFromZero ε x = 0 := by
  have h : 2 * |x| / ε ≤ 1 := (div_le_iff₀ hε).mpr (by linarith)
  unfold squareAwayFromZero
  rw [max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr h)), mul_zero]

private theorem squareAwayFromZero_eq_sq {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ |x|) :
    squareAwayFromZero ε x = x ^ 2 := by
  have h : 2 ≤ 2 * |x| / ε := (le_div_iff₀ hε).mpr (by linarith)
  have h' : 1 ≤ 2 * |x| / ε - 1 := by linarith
  unfold squareAwayFromZero
  rw [min_eq_left h', max_eq_right zero_le_one, mul_one]

set_option maxHeartbeats 1000000 in
/-- Any Gaussian remainder in an O–V limit is bounded by the lower
limit of the mass of small squared normalized coordinates. -/
theorem ofReal_gamma2_le_liminf_huaPickrellFiniteSmallSquare
    {a : Array} {ω : Omega} (hω : OVLimit a ω) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal ω.gamma2 ≤
      liminf (fun n => ENNReal.ofReal (huaPickrellFiniteSmallSquare n ε (a n))) atTop := by
  let ψ := squareAwayFromZero ε
  let D (n : ℕ) := deltaAt a n - ∑ j : Fin (n + 1), ψ ((a n).val j / (n + 1 : ℕ))
  let d := ω.delta - ((∑' k, ψ (ω.alphaPlus k)) + ∑' k, ψ (-ω.alphaMinus k))
  have hψ₀ : ∃ r > 0, ∀ x, |x| < r → ψ x = 0 :=
    ⟨ε / 2, by positivity, fun _ hx => squareAwayFromZero_eq_zero hε hx⟩
  have hD : Tendsto D atTop (𝓝 d) :=
    hω.2.2.2.sub
      (tendsto_normalized_point_test_of_ovLimit hω ψ
        (continuous_squareAwayFromZero ε) hψ₀)
  have hSum := summable_boundary_point_tests ω ψ hψ₀
  have hPlus : (∑' k, ψ (ω.alphaPlus k)) ≤ ∑' k, (ω.alphaPlus k) ^ 2 :=
    hSum.1.tsum_le_tsum (fun k => squareAwayFromZero_le ε (ω.alphaPlus k)) ω.plus_sq_summable
  have hMinus : (∑' k, ψ (-ω.alphaMinus k)) ≤ ∑' k, (ω.alphaMinus k) ^ 2 :=
    hSum.2.tsum_le_tsum
      (fun k => by simpa only [neg_sq] using squareAwayFromZero_le ε (-ω.alphaMinus k))
      ω.minus_sq_summable
  have hd : ω.gamma2 ≤ d := by
    dsimp [d, Omega.delta]
    linarith
  have hCut (n : ℕ) : D n ≤ huaPickrellFiniteSmallSquare n ε (a n) := by
    unfold D deltaAt huaPickrellFiniteSmallSquare
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    let x : ℝ := (a n).val j / (n + 1 : ℕ)
    change x ^ 2 - ψ x ≤ if |x| ≤ ε then x ^ 2 else 0
    split_ifs with hx
    · exact sub_le_self _ (squareAwayFromZero_nonneg ε x)
    · rw [show ψ x = x ^ 2 from squareAwayFromZero_eq_sq hε (le_of_lt (lt_of_not_ge hx)),
        sub_self]
  calc
    ENNReal.ofReal ω.gamma2 ≤ ENNReal.ofReal d := ENNReal.ofReal_mono hd
    _ = liminf (fun n => ENNReal.ofReal (D n)) atTop :=
      ((ENNReal.continuous_ofReal.tendsto d).comp hD).liminf_eq.symm
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun n => ENNReal.ofReal_mono (hCut n))

private theorem huaPickrellBoundaryEquilibrium_mix_marginal
    (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) (n : ℕ) :
    (unitaryOrbitalBoundary.mix (huaPickrellBoundaryEquilibrium s hs) : Measure Array).map
        (fun a => a n) = (huaPickrellSignedRow s hs n : Measure (Row (n + 1))) := by
  let μ := huaPickrellBoundaryEquilibrium s hs
  rw [← huaPickrellBoundaryEquilibrium_marginal s hs n]
  ext U hU
  rw [Measure.map_apply (measurable_pi_apply n) hU, Measure.bind_apply hU (Kernel.aemeasurable _),
    (unitaryOrbitalBoundary.mixture.2.1 μ).2 _ ((measurable_pi_apply n) hU)]
  apply lintegral_congr
  intro w
  rw [boundaryDACorner_apply, Measure.map_apply (measurable_pi_apply n) hU]

/-- Any common upper bound on the finite small-square expectations at a
fixed positive cutoff also bounds the expected Gaussian remainder. -/
theorem huaPickrellBoundaryEquilibrium_lintegral_gamma2_le
    (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) {ε : ℝ} (hε : 0 < ε) {B : ℝ≥0∞}
    (hSmall : ∀ n, (∫⁻ b, ENNReal.ofReal (huaPickrellFiniteSmallSquare n ε b)
      ∂(huaPickrellSignedRow s hs n : Measure (Row (n + 1)))) ≤ B) :
    (∫⁻ ω, ENNReal.ofReal ω.gamma2 ∂(huaPickrellBoundaryEquilibrium s hs : Measure Omega)) ≤ B := by
  let μ := huaPickrellBoundaryEquilibrium s hs
  let M : Measure Array := unitaryOrbitalBoundary.mix μ
  obtain ⟨recover, hRecover, _, hRecovery⟩ := unitaryOrbitalBoundary.recovery
  obtain ⟨hOV, hLaw⟩ := hRecovery μ
  have hRow n : Measurable (fun b => ENNReal.ofReal (huaPickrellFiniteSmallSquare n ε b)) :=
    (measurable_huaPickrellFiniteSmallSquare n ε).ennreal_ofReal
  let F (n : ℕ) (a : Array) := ENNReal.ofReal (huaPickrellFiniteSmallSquare n ε (a n))
  have hF (n : ℕ) : Measurable (F n) := (hRow n).comp (measurable_pi_apply n)
  change (∫⁻ ω, ENNReal.ofReal ω.gamma2 ∂(μ : Measure Omega)) ≤ B
  rw [← hLaw, lintegral_map measurable_gamma2.ennreal_ofReal hRecover]
  calc
    (∫⁻ a, ENNReal.ofReal (recover a).gamma2 ∂M) ≤ ∫⁻ a, liminf (fun n => F n a) atTop ∂M :=
      lintegral_mono_ae (hOV.mono fun _ h => ofReal_gamma2_le_liminf_huaPickrellFiniteSmallSquare h hε)
    _ ≤ liminf (fun n => ∫⁻ a, F n a ∂M) atTop := lintegral_liminf_le hF
    _ ≤ B := by
      apply liminf_le_of_frequently_le'
      apply Frequently.of_forall
      intro n
      calc
        (∫⁻ a, F n a ∂M) = ∫⁻ b, ENNReal.ofReal (huaPickrellFiniteSmallSquare n ε b)
            ∂(huaPickrellSignedRow s hs n : Measure (Row (n + 1))) := by
          rw [← huaPickrellBoundaryEquilibrium_mix_marginal s hs n,
            lintegral_map (hRow n) (measurable_pi_apply n)]
        _ ≤ B := hSmall n

/-- Qiu's Proposition 2.2 implies the absence of a Gaussian remainder
for the actual Hua–Pickrell boundary equilibrium. -/
theorem ae_huaPickrellBoundaryEquilibrium_gamma2_eq_zero
    (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) (hSmall : HuaPickrellFiniteSmallSquareBound s hs) :
    ∀ᵐ ω ∂(huaPickrellBoundaryEquilibrium s hs : Measure Omega), ω.gamma2 = 0 := by
  obtain ⟨C, _, hC⟩ := hSmall
  let μ : Measure Omega := huaPickrellBoundaryEquilibrium s hs
  let e (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have he (k : ℕ) : 0 < e k := by
    dsimp [e]
    positivity
  have he₁ (k : ℕ) : e k ≤ 1 := by
    dsimp [e]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [one_mul] using (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k) :
      (1 : ℝ) ≤ (k : ℝ) + 1)
  have hT : Tendsto (fun k => ENNReal.ofReal (C * e k)) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def, e] using
      (ENNReal.continuous_ofReal.tendsto (C * 0)).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
  have hZero : (∫⁻ ω, ENNReal.ofReal ω.gamma2 ∂μ) = 0 := by
    apply le_antisymm _ bot_le
    exact ge_of_tendsto' hT fun k =>
      huaPickrellBoundaryEquilibrium_lintegral_gamma2_le s hs (he k) (fun n => hC n (e k) (he k) (he₁ k))
  filter_upwards [(lintegral_eq_zero_iff measurable_gamma2.ennreal_ofReal).mp hZero] with ω hω
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hω) ω.gamma2_nonneg

end ISDE
