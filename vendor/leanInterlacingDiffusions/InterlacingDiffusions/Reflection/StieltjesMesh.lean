module

public import InterlacingDiffusions.Reflection.QuadraticVariation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Actual first-order uniform mesh limits for the regulator Stieltjes measures.
The proof uses the actual interval mass and compact uniform continuity of the
weight. No absolute continuity with respect to time is required.
Reuse: Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace InterlacingDiffusions.Reflection

/-- Left-point sum against actual Stieltjes increments; mesh zero is empty. -/
def uniformStieltjesSum (k : StieltjesFunction ℝ≥0) (L : ℝ≥0 → ℝ)
    (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, L (uniformTime T n i) *
    (k (uniformTime T n (i + 1)) - k (uniformTime T n i))

@[simp] theorem uniformStieltjesSum_zero (k : StieltjesFunction ℝ≥0)
    (L : ℝ≥0 → ℝ) (T : ℝ≥0) : uniformStieltjesSum k L T 0 = 0 := by
  simp [uniformStieltjesSum]

@[simp] theorem uniformStieltjesSum_zero_horizon (k : StieltjesFunction ℝ≥0)
    (L : ℝ≥0 → ℝ) (n : ℕ) : uniformStieltjesSum k L 0 n = 0 := by
  simp [uniformStieltjesSum, uniformTime]

theorem stieltjes_measure_singleton_zero (k : StieltjesFunction ℝ≥0) :
    k.measure {0} = 0 := by
  rw [k.measure_singleton, leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le)]
  simp

/-- Splitting an actual integral at two ordered prefix points. -/
private theorem stieltjes_integral_increment (k : StieltjesFunction ℝ≥0)
    {L : ℝ≥0 → ℝ} {T a b : ℝ≥0} (hL : IntegrableOn L (Icc 0 T) k.measure)
    (hab : a ≤ b) (hb : b ≤ T) :
    (∫ t in Ioc a b, L t ∂k.measure) =
      (∫ t in Ioc 0 b, L t ∂k.measure) - (∫ t in Ioc 0 a, L t ∂k.measure) := by
  have h₁ : IntegrableOn L (Ioc 0 a) k.measure := hL.mono_set (by
    intro t ht; exact ⟨zero_le, ht.2.trans (hab.trans hb)⟩)
  have h₂ : IntegrableOn L (Ioc a b) k.measure := hL.mono_set (by
    intro t ht; exact ⟨zero_le, ht.2.trans hb⟩)
  have h := setIntegral_union (μ := k.measure) (f := L)
    (Ioc_disjoint_Ioc_of_le (show a ≤ a from le_rfl)) measurableSet_Ioc h₁ h₂
  rw [Ioc_union_Ioc_eq_Ioc (show 0 ≤ a from zero_le) hab] at h
  linarith

private theorem sum_uniform_stieltjes_integral (k : StieltjesFunction ℝ≥0)
    {L : ℝ≥0 → ℝ} {T : ℝ≥0} (hL : IntegrableOn L (Icc 0 T) k.measure)
    {n : ℕ} (hn : n ≠ 0) :
    (∑ i ∈ Finset.range n,
      ∫ t in Ioc (uniformTime T n i) (uniformTime T n (i + 1)), L t ∂k.measure) =
      ∫ t in Icc 0 T, L t ∂k.measure := by
  calc
    _ = ∑ i ∈ Finset.range n,
        ((∫ t in Ioc 0 (uniformTime T n (i + 1)), L t ∂k.measure) -
         (∫ t in Ioc 0 (uniformTime T n i), L t ∂k.measure)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact stieltjes_integral_increment k hL (monotone_uniformTime T n (Nat.le_succ i))
        (uniformTime_mem T (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).2
    _ = ∫ t in Icc 0 T, L t ∂k.measure := by
      rw [Finset.sum_range_sub (fun i => ∫ t in Ioc 0 (uniformTime T n i), L t ∂k.measure) n]
      have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
      simp only [uniformTime, div_mul_cancel₀ T hn', Nat.cast_zero, mul_zero,
        Ioc_self, setIntegral_empty, sub_zero]
      exact (integral_Icc_eq_integral_Ioc' (stieltjes_measure_singleton_zero k)).symm

/-- Uniform left sums converge to integration against the actual Stieltjes
measure. The zero-mesh and zero-horizon conventions are included. -/
theorem tendsto_uniformStieltjesSum (k : StieltjesFunction ℝ≥0) (_hk : Continuous k)
    {L : ℝ≥0 → ℝ} {T : ℝ≥0} (hL : ContinuousOn L (Icc 0 T)) :
    Tendsto (uniformStieltjesSum k L T) atTop
      (𝓝 (∫ t in Icc 0 T, L t ∂k.measure)) := by
  have hLi : IntegrableOn L (Icc 0 T) k.measure := hL.integrableOn_Icc
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let V : ℝ := k T - k 0
  have hV : 0 ≤ V := sub_nonneg.mpr (k.mono (show 0 ≤ T from zero_le))
  let η : ℝ := ε / (V + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hL
  obtain ⟨δ, hδ, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  have hsmall : ∀ᶠ n : ℕ in atTop, (T : ℝ) / n < δ :=
    (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hlocal (i : ℕ) (hi : i < n) :
      |L (uniformTime T n i) * (k (uniformTime T n (i + 1)) - k (uniformTime T n i)) -
        (∫ t in Ioc (uniformTime T n i) (uniformTime T n (i + 1)), L t ∂k.measure)| ≤
        η * (k (uniformTime T n (i + 1)) - k (uniformTime T n i)) := by
    let a := uniformTime T n i
    let b := uniformTime T n (i + 1)
    have hab : a ≤ b := monotone_uniformTime T n (Nat.le_succ i)
    have hbT : b ≤ T := (uniformTime_mem T (Nat.succ_le_of_lt hi)).2
    have hfinite : k.measure (Ioc a b) < ∞ := by
      rw [k.measure_Ioc]; exact ENNReal.ofReal_lt_top
    have hreal : k.measure.real (Ioc a b) = k b - k a := by
      rw [Measure.real, k.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (k.mono hab))]
    have hconst : IntegrableOn (fun _ : ℝ≥0 => L a) (Ioc a b) k.measure :=
      integrableOn_const hfinite.ne
    have hsub : IntegrableOn L (Ioc a b) k.measure := hLi.mono_set (by
      intro t ht; exact ⟨zero_le, ht.2.trans hbT⟩)
    have heq : L a * (k b - k a) - (∫ t in Ioc a b, L t ∂k.measure) =
        ∫ t in Ioc a b, (L a - L t) ∂k.measure := by
      rw [integral_sub hconst hsub, setIntegral_const, hreal, smul_eq_mul, mul_comm]
    change |L a * (k b - k a) - (∫ t in Ioc a b, L t ∂k.measure)| ≤ η * (k b - k a)
    rw [heq, ← Real.norm_eq_abs, ← hreal]
    apply norm_setIntegral_le_of_norm_le_const hfinite
    intro t ht
    have hdist : dist a t ≤ dist b a := by
      rw [NNReal.dist_eq, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast ht.1.le)),
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))]
      have htb : (t : ℝ) ≤ b := by exact_mod_cast ht.2
      linarith
    have hmesh : dist a t < δ := lt_of_le_of_lt hdist (by
      change dist (uniformTime T n (i + 1)) (uniformTime T n i) < δ
      rw [uniformTime_dist]; exact hN n (by omega))
    have hc := hcontrol a (uniformTime_mem T hi.le) t ⟨zero_le, ht.2.trans hbT⟩ hmesh
    simpa only [Real.dist_eq, Real.norm_eq_abs] using hc.le
  have hsum := sum_uniform_stieltjes_integral k hLi hn0
  rw [Real.dist_eq, uniformStieltjesSum, ← hsum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        |L (uniformTime T n i) * (k (uniformTime T n (i + 1)) - k (uniformTime T n i)) -
          (∫ t in Ioc (uniformTime T n i) (uniformTime T n (i + 1)), L t ∂k.measure)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n,
        η * (k (uniformTime T n (i + 1)) - k (uniformTime T n i)) := by
      exact Finset.sum_le_sum (fun i hi => hlocal i (Finset.mem_range.mp hi))
    _ = η * V := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => k (uniformTime T n i)) n]
      have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn0
      simp [uniformTime, div_mul_cancel₀ T hn', V]
    _ < ε := by
      have hid : η * (V + 1) = ε := by
        dsimp [η]; exact div_mul_cancel₀ _ (by linarith)
      nlinarith

/-- The actual lower-minus-upper correction has the difference of the two
Stieltjes integrals as its first-order weighted mesh limit. -/
theorem tendsto_uniformStieltjesNetSum (kL kU : StieltjesFunction ℝ≥0)
    (hkL : Continuous kL) (hkU : Continuous kU)
    {L : ℝ≥0 → ℝ} {T : ℝ≥0} (hL : ContinuousOn L (Icc 0 T)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, L (uniformTime T n i) *
      ((kL (uniformTime T n (i + 1)) - kU (uniformTime T n (i + 1))) -
        (kL (uniformTime T n i) - kU (uniformTime T n i)))) atTop
      (𝓝 ((∫ t in Icc 0 T, L t ∂kL.measure) -
        (∫ t in Icc 0 T, L t ∂kU.measure))) := by
  have h := (tendsto_uniformStieltjesSum kL hkL hL).sub
    (tendsto_uniformStieltjesSum kU hkU hL)
  convert h using 1
  ext n
  rw [uniformStieltjesSum, uniformStieltjesSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- First-order mesh limit for the actual net regulator of a two-wall solution. -/
theorem TwoWallSolution.net_uniformWeightedSum_tendsto {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) {L : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hL : ContinuousOn L (Icc 0 T)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, L (uniformTime T n i) *
      (S.net (uniformTime T n (i + 1)) - S.net (uniformTime T n i))) atTop
      (𝓝 ((∫ t in Icc 0 T, L t ∂S.lowerPush.measure) -
        (∫ t in Icc 0 T, L t ∂S.upperPush.measure))) :=
  tendsto_uniformStieltjesNetSum S.lowerPush S.upperPush S.continuous_lower S.continuous_upper hL

/-- Continuous spatial weights evaluated along a continuous state path give the
same actual signed Stieltjes limit. In particular the weight may be `Df(X)`. -/
theorem tendsto_uniformStieltjesNetSum_comp (kL kU : StieltjesFunction ℝ≥0)
    (hkL : Continuous kL) (hkU : Continuous kU)
    {X : ℝ≥0 → ℝ} {T : ℝ≥0} (hX : ContinuousOn X (Icc 0 T))
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, g (X (uniformTime T n i)) *
      ((kL (uniformTime T n (i + 1)) - kU (uniformTime T n (i + 1))) -
        (kL (uniformTime T n i) - kU (uniformTime T n i)))) atTop
      (𝓝 ((∫ t in Icc 0 T, g (X t) ∂kL.measure) -
        (∫ t in Icc 0 T, g (X t) ∂kU.measure))) :=
  tendsto_uniformStieltjesNetSum kL kU hkL hkU (hg.comp_continuousOn hX)

/-- The scalar C² Itô first-order regulator weight is the continuous path
`deriv f (X t)`, integrated against the actual lower and upper measures. -/
theorem tendsto_uniformStieltjesNetSum_deriv (kL kU : StieltjesFunction ℝ≥0)
    (hkL : Continuous kL) (hkU : Continuous kU)
    {X : ℝ≥0 → ℝ} {T : ℝ≥0} (hX : ContinuousOn X (Icc 0 T))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, deriv f (X (uniformTime T n i)) *
      ((kL (uniformTime T n (i + 1)) - kU (uniformTime T n (i + 1))) -
        (kL (uniformTime T n i) - kU (uniformTime T n i)))) atTop
      (𝓝 ((∫ t in Icc 0 T, deriv f (X t) ∂kL.measure) -
        (∫ t in Icc 0 T, deriv f (X t) ∂kU.measure))) :=
  tendsto_uniformStieltjesNetSum_comp kL kU hkL hkU hX (hf.continuous_deriv (by norm_num))

end InterlacingDiffusions.Reflection
