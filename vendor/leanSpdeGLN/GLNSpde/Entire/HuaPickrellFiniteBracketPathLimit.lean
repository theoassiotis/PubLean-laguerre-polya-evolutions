import GLNSpde.Entire.HuaPickrellFiniteDriftPathLimit
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! The finite Hua–Pickrell marked variance and cross brackets on compact
prefixes of the signed reciprocal-coordinate paths. -/

noncomputable section

open Filter Set
open scoped Topology

namespace GLNSpde
open Draft

/-- Distinct signed ranks occupy distinct actual row indices at all sufficiently
large levels, including when they are counted from opposite ends. -/
theorem eventually_ne_hpFiniteMarkedRowIndex {i j : ZeroIndex} (h : i ≠ j) :
    ∀ᶠ n in atTop, hpFiniteMarkedRowIndex n i ≠ hpFiniteMarkedRowIndex n j := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      filter_upwards [eventually_ge_atTop (i + j + 1)] with n hn
      have hi : i < n+1 := by omega
      have hj : j < n+1 := by omega
      intro he
      have he' := congrArg Fin.val he
      simp [hpFiniteMarkedRowIndex, hi, hj] at he'
      exact h (congrArg Sum.inl (by omega : i = j))
    | inr j =>
      filter_upwards [eventually_ge_atTop (i + j + 1)] with n hn
      have hi : i < n+1 := by omega
      have hj : j < n+1 := by omega
      intro he
      have he' := congrArg Fin.val he
      simp [hpFiniteMarkedRowIndex, hi, hj] at he'
      omega
  | inr i =>
    cases j with
    | inl j =>
      filter_upwards [eventually_ge_atTop (i + j + 1)] with n hn
      have hi : i < n+1 := by omega
      have hj : j < n+1 := by omega
      intro he
      have he' := congrArg Fin.val he
      simp [hpFiniteMarkedRowIndex, hi, hj] at he'
      omega
    | inr j =>
      filter_upwards [eventually_ge_atTop (i + j + 1)] with n hn
      have hi : i < n+1 := by omega
      have hj : j < n+1 := by omega
      intro he
      have he' := congrArg Fin.val he
      simp [hpFiniteMarkedRowIndex, hi, hj] at he'
      exact h (congrArg Sum.inr he')

/-- The time-wise diagonal bracket of the raw row, divided by the rank
squared, is `2 * (y² + rank⁻²)` in the scaled coordinate. -/
theorem hpFinite_scaledVariance {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    hpFiniteDiffusion x i * hpFiniteDiffusion x i / (n : ℝ)^2 =
      2 * ((scaledRow x i)^2 + ((n : ℝ)⁻¹)^2) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  unfold hpFiniteDiffusion scaledRow
  rw [← sq, Real.sq_sqrt (by positivity : 0 ≤ 2 * (x i ^ 2 + 1))]
  field_simp [hn]

/-- Uniform compact-prefix convergence of the actual scaled marked
coordinates. Only nonvanishing of the limiting mark is required. -/
theorem tendstoUniformlyOn_hpFinite_markedCoordinate (x : ∀ n, Path (W (n+1)))
    (p : Path (LP (1/2))) (j : ZeroIndex) (T : Time)
    (hP : Tendsto (fun n => (finiteSignedPolynomial (n+1)).comp (x n)) atTop (𝓝 p))
    (hNZ : ∀ t ≤ T, signedParticle (signedCanonicalHomeomorph.symm (p t)) j ≠ 0) :
    TendstoUniformlyOn (fun n t => scaledRow (x n t).val (hpFiniteMarkedRowIndex n j))
      (fun t => signedParticle (signedCanonicalHomeomorph.symm (p t)) j) atTop (Icc 0 T) := by
  let Y : C(LP (1/2), ℝ) := ⟨fun f => signedParticle (signedCanonicalHomeomorph.symm f) j,
    (continuous_apply j).comp (continuous_signedParticle.comp signedCanonicalHomeomorph.symm.continuous)⟩
  let P (n : ℕ) := (finiteSignedPolynomial (n+1)).comp (x n)
  have hY : Tendsto (fun n => Y.comp (P n)) atTop (𝓝 (Y.comp p)) :=
    (ContinuousMap.continuous_postcomp Y).continuousAt.tendsto.comp hP
  have hU := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hY) (Icc 0 T) isCompact_Icc
  exact hU.congr (eventually_eqOn_hpFinite_markedCoordinate x p j T hP hNZ)

/-- The actual normalized off-diagonal brackets vanish eventually and the
actual normalized diagonal bracket converges to `2*yᵢ²` on each compact prefix. -/
theorem tendstoUniformlyOn_hpFinite_markedBracketDensity (x : ∀ n, Path (W (n+1)))
    (p : Path (LP (1/2))) (i j : ZeroIndex) (T : Time)
    (hP : Tendsto (fun n => (finiteSignedPolynomial (n+1)).comp (x n)) atTop (𝓝 p))
    (hNZ : ∀ t ≤ T, signedParticle (signedCanonicalHomeomorph.symm (p t)) i ≠ 0) :
    TendstoUniformlyOn (fun n t =>
      (if hpFiniteMarkedRowIndex n i = hpFiniteMarkedRowIndex n j then
        hpFiniteDiffusion (x n t).val (hpFiniteMarkedRowIndex n i) *
          hpFiniteDiffusion (x n t).val (hpFiniteMarkedRowIndex n j) else 0) / (((n+1 : ℕ) : ℝ)^2))
      (fun t => if i = j then 2 * (signedParticle (signedCanonicalHomeomorph.symm (p t)) i)^2 else 0)
      atTop (Icc 0 T) := by
  by_cases he : i = j
  · subst j
    let Y : C(LP (1/2), ℝ) := ⟨fun f => signedParticle (signedCanonicalHomeomorph.symm f) i,
      (continuous_apply i).comp (continuous_signedParticle.comp signedCanonicalHomeomorph.symm.continuous)⟩
    let ε (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ)⁻¹
    let P (n : ℕ) := (finiteSignedPolynomial (n+1)).comp (x n)
    have hε : Tendsto ε atTop (𝓝 0) := by
      simpa only [ε, Nat.cast_add, Nat.cast_one, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hY : Tendsto (fun n => Y.comp (P n)) atTop (𝓝 (Y.comp p)) :=
      (ContinuousMap.continuous_postcomp Y).continuousAt.tendsto.comp hP
    let Q (n : ℕ) := (ContinuousMap.const Time (ε n)).prodMk (Y.comp (P n))
    let q := (ContinuousMap.const Time (0 : ℝ)).prodMk (Y.comp p)
    have hQ : Tendsto Q atTop (𝓝 q) :=
      ContinuousMap.continuous_prodMk_const.continuousAt.tendsto.comp (hε.prodMk_nhds hY)
    let a : C(ℝ × ℝ, ℝ) := ⟨fun v => 2 * (v.2^2 + v.1^2), by fun_prop⟩
    have hA : Tendsto (fun n => a.comp (Q n)) atTop (𝓝 (a.comp q)) :=
      (ContinuousMap.continuous_postcomp a).continuousAt.tendsto.comp hQ
    have hU := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hA) (Icc 0 T) isCompact_Icc
    refine (hU.congr ?_).congr_right ?_
    · filter_upwards [eventually_eqOn_hpFinite_markedCoordinate x p i T hP hNZ] with n hn t ht
      let k := hpFiniteMarkedRowIndex n i
      change 2 * ((Y (P n t))^2 + (ε n)^2) =
        (if k = k then hpFiniteDiffusion (x n t).val k * hpFiniteDiffusion (x n t).val k else 0) / _
      rw [ite_eq_left rfl, hpFinite_scaledVariance]
      exact congrArg (fun r : ℝ => 2 * (r^2 + (ε n)^2)) (hn ht)
    · intro t ht
      change 2 * ((Y (p t))^2 + (0 : ℝ)^2) = _
      simp [Y]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [eventually_ne_hpFiniteMarkedRowIndex he] with n hn t ht
    simpa [he, hn] using hδ

end GLNSpde
