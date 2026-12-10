module

public import HuaPickrell.AdditivePaths
public import LaguerreEvolution.Internal.BoundedLipschitzVectorGlobalSDE
import Mathlib.Tactic

/-! Global strong processes for bounded gap cutoffs, on the specified Brownian basis. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory

namespace HuaPickrell

open LaguerreGeneral.Internal

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An additive equation in the ambient row space with bounded regular coefficients. -/
structure IsAmbientAdditiveSolutionFrom (D : BrownianBasis n Ω μ)
    (b : Fin n → (Fin n → ℝ) → ℝ)
    (x : Ω → Fin n → ℝ) (X : Time → Ω → Fin n → ℝ) : Prop where
  initial : X 0 =ᵐ[μ] x
  adapted : StronglyAdapted D.filtration X
  continuous : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)
  equation : ∀ᵐ ω ∂μ, ∀ (t : Time) i,
    X t ω i = x ω i + Real.sqrt 2 * (D.B i t ω - D.B i 0 ω) +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), b i (X r.toNNReal ω)

/-- Deterministic initial data are the constant specialization of the random-start contract. -/
abbrev IsAmbientAdditiveSolution (D : BrownianBasis n Ω μ)
    (b : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (X : Time → Ω → Fin n → ℝ) : Prop :=
  IsAmbientAdditiveSolutionFrom D b (fun _ => x) X

set_option backward.isDefEq.respectTransparency false in
theorem exists_ambientAdditiveSolutionFrom (D : BrownianBasis n Ω μ)
    (b : Fin n → (Fin n → ℝ) → ℝ) (x : Ω → Fin n → ℝ)
    (hx : StronglyMeasurable[D.filtration 0] x)
    (hx2 : ∀ i, MemLp (fun ω => x ω i) 2 μ)
    (hLip : ∀ i, ∃ L : ℝ≥0, LipschitzWith L (b i))
    (hBound : ∀ i, ∃ C : ℝ≥0, ∀ x, ‖b i x‖ ≤ (C : ℝ)) :
    ∃ X : Time → Ω → Fin n → ℝ, IsAmbientAdditiveSolutionFrom D b x X := by
  classical
  choose L hL using hLip
  choose C hC using hBound
  let K : ℝ≥0 := ⟨Real.sqrt 2, Real.sqrt_nonneg _⟩
  let k : Time → Ω → ℝ := fun _ _ => Real.sqrt 2
  have hkA : StronglyAdapted D.filtration k := fun _ => stronglyMeasurable_const
  have hkC : ∀ᵐ ω ∂μ, Continuous (fun t => k t ω) := Eventually.of_forall fun _ => continuous_const
  obtain ⟨X, J, hXa, hXc, _, hX0, _, hJc, hJ, hXeq, _, _⟩ :=
    exists_bounded_lipschitz_vector_global_sde n D.B D.brownian D.filtration D.adapted
      D.coordinateIncrementIndependent (fun y i => b i y) (fun _ _ => Real.sqrt 2)
      (∑ i, L i) 0
      (fun i => (hL i).weaken (Finset.single_le_sum (fun j _ => show (0 : ℝ≥0) ≤ L j from zero_le)
        (Finset.mem_univ i)))
      (fun _ => LipschitzWith.const _) (∑ i, C i) K
      (fun y i => (hC i y).trans (by
        exact_mod_cast Finset.single_le_sum (fun j _ => (C j).coe_nonneg) (Finset.mem_univ i)))
      (fun _ _ => by
        change ‖Real.sqrt 2‖ ≤ Real.sqrt 2
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)])
      x hx hx2
  have hNoise (i : Fin n) : ∀ᵐ ω ∂μ, ∀ t : Time,
      J t ω i = Real.sqrt 2 * (D.B i t ω - D.B i 0 ω) := by
    have h := continuousLocalIto_prefix_bounded_agreement (D.brownian i) D.filtration
      (D.adapted i) (D.coordinateIncrementIndependent i) k hkA hkC k hkA hkC K
      (Eventually.of_forall fun _ _ => by
        change ‖Real.sqrt 2‖ ≤ Real.sqrt 2
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)])
      (fun t ω => J t ω i) (hJc.mono fun _ hc => (continuous_apply i).comp hc)
      ((hJ i).2.2.1)
    have he := LocalIto.eq_const (D.brownian i) D.filtration (D.adapted i)
      (D.coordinateIncrementIndependent i) k hkA hkC (Real.sqrt 2)
      (Eventually.of_forall fun _ _ => rfl)
    filter_upwards [h, he] with ω hh heω
    intro t
    exact (hh t (fun _ _ => rfl) t le_rfl).symm.trans (heω t)
  refine ⟨X, hX0, hXa, hXc, ?_⟩
  filter_upwards [hXeq, ae_all_iff.mpr hNoise] with ω hx hn
  intro t i
  have h := hx t i
  rw [hn i t] at h
  linarith only [h]

theorem exists_ambientAdditiveSolution (D : BrownianBasis n Ω μ)
    (b : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hLip : ∀ i, ∃ L : ℝ≥0, LipschitzWith L (b i))
    (hBound : ∀ i, ∃ C : ℝ≥0, ∀ x, ‖b i x‖ ≤ (C : ℝ)) :
    ∃ X : Time → Ω → Fin n → ℝ, IsAmbientAdditiveSolution D b x X :=
  exists_ambientAdditiveSolutionFrom D b (fun _ => x) stronglyMeasurable_const
    (fun i => memLp_const (x i)) hLip hBound

noncomputable def clippedGap (ε d : ℝ) : ℝ := 2 / max d ε

private theorem clippedGap_lipschitz {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ≥0, LipschitzWith L (clippedGap ε) := by
  have hmax : LipschitzWith 1 (fun d : ℝ => max d ε) := LipschitzWith.id.max_const ε
  refine ⟨⟨2 / ε ^ 2, by positivity⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  let u := max x ε
  let v := max y ε
  have hu : 0 < u := he.trans_le (le_max_right _ _)
  have hv : 0 < v := he.trans_le (le_max_right _ _)
  have huv : ε ^ 2 ≤ u * v := by
    rw [pow_two]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) he.le hu.le
  have hdiff : 2 / u - 2 / v = 2 * (v - u) / (u * v) := by
    field_simp [hu.ne', hv.ne']
  change dist (2 / u) (2 / v) ≤ (2 / ε ^ 2) * dist x y
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos (mul_pos hu hv), abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm v u]
  calc
    _ ≤ (2 * |u - v|) / ε ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) huv
    _ ≤ _ := by
      rw [show 2 * |u - v| / ε ^ 2 = (2 / ε ^ 2) * |u - v| by ring]
      have hh := hmax.dist_le_mul x y
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hh
      exact mul_le_mul_of_nonneg_left hh (by positivity)

private theorem clippedGap_bound {ε : ℝ} (he : 0 < ε) (x : ℝ) :
    ‖clippedGap ε x‖ ≤ 2 / ε := by
  unfold clippedGap
  rw [Real.norm_of_nonneg (div_nonneg (by norm_num) (he.le.trans (le_max_right _ _)))]
  exact div_le_div_of_nonneg_left (by norm_num) he (le_max_right _ _)

/-- The sign is taken from the index order, so the cutoff is Lipschitz even
on ambient rows for which the original gaps vanish. -/
noncomputable def clippedParticleDrift (s : ℂ) (n : ℕ) (ε : ℝ)
    (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.erase i,
    if j < i then clippedGap ε (x i - x j) else -clippedGap ε (x j - x i)) +
    lampertiRemainder s n i x

theorem clippedParticleDrift_agrees (s : ℂ) {ε : ℝ} (i : Fin n) (x : Chamber n)
    (hgap : ∀ j k : Fin n, j < k → ε ≤ x.val k - x.val j) :
    clippedParticleDrift s n ε i x.val = additiveParticleDrift s i x := by
  unfold clippedParticleDrift additiveParticleDrift reciprocalDrift
  apply congrArg (fun z => z + lampertiRemainder s n i x.val)
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hji : j < i
  · simp only [hji, ite_true, clippedGap, max_eq_left (hgap j i hji)]
  · have hij : i < j := lt_of_le_of_ne (le_of_not_gt hji) (Finset.ne_of_mem_erase hj).symm
    simp only [hji, ite_false, clippedGap, max_eq_left (hgap i j hij)]
    rw [← neg_sub (x.val j) (x.val i), div_neg]

theorem clippedParticleDrift_lipschitz (s : ℂ) {ε : ℝ} (he : 0 < ε) (i : Fin n) :
    ∃ L : ℝ≥0, LipschitzWith L (clippedParticleDrift s n ε i) := by
  obtain ⟨L, hL⟩ := clippedGap_lipschitz he
  have hLip (j : Fin n) : LipschitzWith (L * (1 + 1))
      (fun x : Fin n → ℝ => if j < i then clippedGap ε (x i - x j) else
        -clippedGap ε (x j - x i)) := by
    by_cases hji : j < i
    · simp only [hji, ite_true]
      exact hL.comp ((LipschitzWith.eval i).sub (LipschitzWith.eval j))
    · simp only [hji, ite_false]
      exact (hL.comp ((LipschitzWith.eval j).sub (LipschitzWith.eval i))).neg
  obtain ⟨L', hL'⟩ := exists_lipschitz_lampertiRemainder s n i
  exact ⟨_, (lipschitz_finset_sum hLip (Finset.univ.erase i)).add hL'⟩

theorem clippedParticleDrift_bounded (s : ℂ) {ε : ℝ} (he : 0 < ε) (i : Fin n) :
    ∃ C : ℝ≥0, ∀ x, ‖clippedParticleDrift s n ε i x‖ ≤ (C : ℝ) := by
  have hBound (j : Fin n) (x : Fin n → ℝ) :
      ‖if j < i then clippedGap ε (x i - x j) else -clippedGap ε (x j - x i)‖ ≤ 2 / ε := by
    split_ifs
    · exact clippedGap_bound he _
    · simpa only [norm_neg] using clippedGap_bound he (x j - x i)
  obtain ⟨C, hC⟩ := exists_bound_lampertiRemainder s n i
  refine ⟨⟨(n : ℝ) * (2 / ε) + |C|, by positivity⟩, fun y => ?_⟩
  unfold clippedParticleDrift
  refine (norm_add_le _ _).trans (add_le_add ?_ ((hC y).trans (le_abs_self C)))
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, (2 / ε) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hBound j y)
    _ ≤ (n : ℝ) * (2 / ε) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcard : (Finset.univ.erase i).card ≤ n := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.erase i)
      exact_mod_cast hcard

theorem exists_clippedParticleSolution (s : ℂ) {ε : ℝ} (he : 0 < ε)
    (D : BrownianBasis n Ω μ) (x : Fin n → ℝ) :
    ∃ X : Time → Ω → Fin n → ℝ, IsAmbientAdditiveSolution D (clippedParticleDrift s n ε) x X :=
  exists_ambientAdditiveSolution D _ x (clippedParticleDrift_lipschitz s he)
    (clippedParticleDrift_bounded s he)

theorem exists_clippedParticleSolutionFrom (s : ℂ) {ε : ℝ} (he : 0 < ε)
    (D : BrownianBasis n Ω μ) (x : Ω → Fin n → ℝ)
    (hx : StronglyMeasurable[D.filtration 0] x)
    (hx2 : ∀ i, MemLp (fun ω => x ω i) 2 μ) :
    ∃ X : Time → Ω → Fin n → ℝ,
      IsAmbientAdditiveSolutionFrom D (clippedParticleDrift s n ε) x X :=
  exists_ambientAdditiveSolutionFrom D _ x hx hx2 (clippedParticleDrift_lipschitz s he)
    (clippedParticleDrift_bounded s he)

omit [IsProbabilityMeasure μ] in
set_option backward.isDefEq.respectTransparency false in
/-- Two additive paths with the same initial row and noise agree throughout any
prefix on which the two drifts agree along the second path. -/
theorem ambientAdditiveSolutionFrom_agree_on_prefix (D : BrownianBasis n Ω μ)
    {b c : Fin n → (Fin n → ℝ) → ℝ} {x : Ω → Fin n → ℝ} {X Y : Time → Ω → Fin n → ℝ}
    (hLip : ∀ i, ∃ L : ℝ≥0, LipschitzWith L (b i))
    (hX : IsAmbientAdditiveSolutionFrom D b x X) (hY : IsAmbientAdditiveSolutionFrom D c x Y) :
    ∀ᵐ ω ∂μ, ∀ T : Time, (∀ t ≤ T, ∀ i, b i (Y t ω) = c i (Y t ω)) →
      ∀ t ≤ T, X t ω = Y t ω := by
  classical
  choose L hL using hLip
  let M : ℝ≥0 := ∑ i, L i
  have hM (i : Fin n) : LipschitzWith M (b i) := (hL i).weaken
    (Finset.single_le_sum (fun j _ => show (0 : ℝ≥0) ≤ L j from zero_le) (Finset.mem_univ i))
  filter_upwards [hX.continuous, hY.continuous, hX.equation, hY.equation]
    with ω hx hy heX heY
  intro T hAgree
  let U := fun r : ℝ => X r.toNNReal ω
  let V := fun r : ℝ => Y r.toNNReal ω
  let d := fun r : ℝ => ‖U r - V r‖
  have hU : Continuous U := hx.comp continuous_real_toNNReal
  have hV : Continuous V := hy.comp continuous_real_toNNReal
  have hd : Continuous d := (hU.sub hV).norm
  have hnon : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), 0 ≤ d t := fun _ _ => norm_nonneg _
  have hδ (i : Fin n) : Continuous (fun r => b i (U r) - b i (V r)) :=
    ((hM i).continuous.comp hU).sub ((hM i).continuous.comp hV)
  have hq (r : ℝ) (i : Fin n) : ‖b i (U r) - b i (V r)‖ ≤ (M : ℝ) * d r := by
    exact (hM i).dist_le_mul (U r) (V r)
  have hb : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), d t ≤ 0 + (M : ℝ) * ∫ r in (0 : ℝ)..t, d r := by
    intro t ht
    rw [zero_add]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg M.coe_nonneg
      (intervalIntegral.integral_nonneg ht.1 fun _ _ => norm_nonneg _))).mpr
    intro i
    have hEq : U t i - V t i = ∫ r in (0 : ℝ)..t, (b i (U r) - b i (V r)) := by
      have hterm : (∫ r in Ioc (0 : ℝ) t, c i (V r)) =
          ∫ r in Ioc (0 : ℝ) t, b i (V r) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        exact (hAgree r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans ht.2)) i).symm
      have h1 := heX t.toNNReal i
      have h2 := heY t.toNNReal i
      rw [Real.coe_toNNReal t ht.1] at h1 h2
      change U t i = _ + _ + ∫ r in Ioc (0 : ℝ) t, b i (U r) at h1
      change V t i = _ at h2
      change _ = _ + _ + ∫ r in Ioc (0 : ℝ) t, c i (V r) at h2
      rw [hterm] at h2
      have hBu : IntervalIntegrable (fun r => b i (U r)) volume 0 t :=
        ((hM i).continuous.comp hU).intervalIntegrable 0 t
      have hBv : IntervalIntegrable (fun r => b i (V r)) volume 0 t :=
        ((hM i).continuous.comp hV).intervalIntegrable 0 t
      rw [intervalIntegral.integral_sub hBu hBv]
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      linarith only [h1, h2]
    change ‖U t i - V t i‖ ≤ _
    rw [hEq]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht.1 ((hδ i).norm.intervalIntegrable 0 t)
      (hd.intervalIntegrable 0 t |>.const_mul _) (fun r _ => hq r i)
  intro t ht
  have hr := continuous_volterra_le_exp d hd 0 M (T : ℝ) le_rfl M.coe_nonneg hnon hb
    (t : ℝ) ⟨t.coe_nonneg, ht⟩
  rw [zero_mul] at hr
  have he : U (t : ℝ) = V (t : ℝ) :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hr (norm_nonneg _)))
  simpa only [U, V, Real.toNNReal_coe] using he

omit [IsProbabilityMeasure μ] in
/-- Agreement of the gap-cutoff processes on any prefix where the second remains
in the common ordered region. -/
theorem clippedParticleSolutionFrom_agree_on_prefix (s : ℂ) {ε δ : ℝ}
    (hε : 0 < ε) (D : BrownianBasis n Ω μ)
    {x : Ω → Fin n → ℝ} {X Y : Time → Ω → Fin n → ℝ}
    (hX : IsAmbientAdditiveSolutionFrom D (clippedParticleDrift s n ε) x X)
    (hY : IsAmbientAdditiveSolutionFrom D (clippedParticleDrift s n δ) x Y) :
    ∀ᵐ ω ∂μ, ∀ T : Time,
      (∀ t ≤ T, ∀ i j : Fin n, i < j → max ε δ ≤ Y t ω j - Y t ω i) →
      ∀ t ≤ T, X t ω = Y t ω := by
  filter_upwards [ambientAdditiveSolutionFrom_agree_on_prefix D (clippedParticleDrift_lipschitz s hε) hX hY]
    with ω hω
  intro T hSep
  apply hω T
  intro t ht i
  have hordered : StrictMono (Y t ω) := fun j k hjk =>
    sub_pos.mp (hε.trans_le ((le_max_left ε δ).trans (hSep t ht j k hjk)))
  let y : Chamber n := ⟨Y t ω, hordered.monotone⟩
  exact (clippedParticleDrift_agrees s i y (fun j k hjk =>
    (le_max_left ε δ).trans (hSep t ht j k hjk))).trans
    (clippedParticleDrift_agrees s i y (fun j k hjk =>
      (le_max_right ε δ).trans (hSep t ht j k hjk))).symm

omit [IsProbabilityMeasure μ] in
theorem ambientAdditive_agree_on_prefix (D : BrownianBasis n Ω μ)
    {b c : Fin n → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {X Y : Time → Ω → Fin n → ℝ}
    (hLip : ∀ i, ∃ L : ℝ≥0, LipschitzWith L (b i))
    (hX : IsAmbientAdditiveSolution D b x X) (hY : IsAmbientAdditiveSolution D c x Y) :
    ∀ᵐ ω ∂μ, ∀ T : Time, (∀ t ≤ T, ∀ i, b i (Y t ω) = c i (Y t ω)) →
      ∀ t ≤ T, X t ω = Y t ω :=
  ambientAdditiveSolutionFrom_agree_on_prefix D hLip hX hY

omit [IsProbabilityMeasure μ] in
theorem clippedParticleSolution_agree_on_prefix (s : ℂ) {ε δ : ℝ}
    (hε : 0 < ε) (D : BrownianBasis n Ω μ)
    {x : Fin n → ℝ} {X Y : Time → Ω → Fin n → ℝ}
    (hX : IsAmbientAdditiveSolution D (clippedParticleDrift s n ε) x X)
    (hY : IsAmbientAdditiveSolution D (clippedParticleDrift s n δ) x Y) :
    ∀ᵐ ω ∂μ, ∀ T : Time,
      (∀ t ≤ T, ∀ i j : Fin n, i < j → max ε δ ≤ Y t ω j - Y t ω i) →
      ∀ t ≤ T, X t ω = Y t ω :=
  clippedParticleSolutionFrom_agree_on_prefix s hε D hX hY

end HuaPickrell
