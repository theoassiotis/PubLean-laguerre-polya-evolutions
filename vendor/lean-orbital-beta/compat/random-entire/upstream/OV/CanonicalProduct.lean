module

public import OV.Definitions

@[expose] public section

open Filter Finset Metric Set
open scoped Topology

namespace OV

@[simp] theorem factor_zero : factor 0 = 1 := by simp [factor]

theorem factor_entire : Differentiable ℂ factor := by
  unfold factor
  fun_prop

/-- A quadratic estimate sufficient for normally convergent genus-one products. -/
theorem norm_factor_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖factor w - 1‖ ≤ 3 * ‖w‖ ^ 2 := by
  have h₁ := Complex.norm_exp_sub_one_sub_id_le hw
  have h₂ := Complex.norm_exp_sub_one_le hw
  calc
    ‖factor w - 1‖ = ‖(Complex.exp w - 1 - w) - w * (Complex.exp w - 1)‖ := by
      congr 1
      unfold factor
      ring
    _ ≤ ‖Complex.exp w - 1 - w‖ + ‖w‖ * ‖Complex.exp w - 1‖ := by
      simpa only [norm_mul] using norm_sub_le (Complex.exp w - 1 - w)
        (w * (Complex.exp w - 1))
    _ ≤ ‖w‖ ^ 2 + ‖w‖ * (2 * ‖w‖) :=
      add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    _ = 3 * ‖w‖ ^ 2 := by ring

/-- Square summability implies that the absolute reciprocal-root coordinates vanish. -/
theorem tendsto_abs_of_summable_sq {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) :
    Tendsto (fun i => |a i|) atTop (𝓝 0) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp ha.tendsto_atTop_zero
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h

/-- Canonical products converge uniformly on every compact subset of the plane,
including compact sets meeting their zeros. -/
theorem canonicalProduct_hasProdUniformlyOn {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun i z => factor (z * (a i : ℂ))) (canonicalProduct a) K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let S := max R 1
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKbound : ∀ z ∈ K, ‖z‖ ≤ S := by
    intro z hz
    have := hR hz
    exact (by simpa only [mem_closedBall, dist_zero_right] using this : ‖z‖ ≤ R).trans
      (le_max_left _ _)
  have hsmall : ∀ᶠ i in atTop, |a i| ≤ S⁻¹ :=
    (tendsto_abs_of_summable_sq ha).eventually_le_const (inv_pos.mpr hS)
  have hbound : ∀ᶠ i in atTop, ∀ z ∈ K,
      ‖factor (z * (a i : ℂ)) - 1‖ ≤ (3 * S ^ 2) * (a i) ^ 2 := by
    filter_upwards [hsmall] with i hi z hz
    have hn : ‖z * (a i : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        ‖z‖ * |a i| ≤ S * S⁻¹ := mul_le_mul (hKbound z hz) hi (abs_nonneg _) hS.le
        _ = 1 := mul_inv_cancel₀ hS.ne'
    calc
      ‖factor (z * (a i : ℂ)) - 1‖ ≤ 3 * ‖z * (a i : ℂ)‖ ^ 2 := norm_factor_sub_one_le hn
      _ = 3 * ‖z‖ ^ 2 * (a i) ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      _ ≤ (3 * S ^ 2) * (a i) ^ 2 := by gcongr; exact hKbound z hz
  have hcts : ∀ i, ContinuousOn (fun z : ℂ => factor (z * (a i : ℂ)) - 1) K := by
    intro i
    exact ((factor_entire.continuous.comp (continuous_id.mul continuous_const)).sub
      continuous_const).continuousOn
  have h := (ha.mul_left (3 * S ^ 2)).hasProdUniformlyOn_nat_one_add hK hbound hcts
  convert! h using 1 <;> simp only [add_sub_cancel]
  rfl

theorem canonicalProduct_hasProdLocallyUniformlyOn {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) :
    HasProdLocallyUniformlyOn (fun i z => factor (z * (a i : ℂ)))
      (canonicalProduct a) Set.univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  exact canonicalProduct_hasProdUniformlyOn ha hK

/-- The usual ordered partial products converge locally uniformly. -/
theorem canonicalProduct_tendstoLocallyUniformlyOn {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) :
    TendstoLocallyUniformlyOn (fun n z => ∏ i ∈ range n, factor (z * (a i : ℂ)))
      (canonicalProduct a) atTop Set.univ :=
  (canonicalProduct_hasProdLocallyUniformlyOn ha).tendstoLocallyUniformlyOn_finsetRange

/-- The convergent canonical product is entire. -/
theorem canonicalProduct_entire {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) :
    Differentiable ℂ (canonicalProduct a) := by
  rw [← differentiableOn_univ]
  apply (canonicalProduct_tendstoLocallyUniformlyOn ha).differentiableOn _ isOpen_univ
  apply Eventually.of_forall
  intro n
  apply Differentiable.differentiableOn
  unfold factor
  fun_prop

@[simp] theorem canonicalProduct_zero (a : ℕ → ℝ) : canonicalProduct a 0 = 1 := by
  simp [canonicalProduct]

/-- The explicit function of equation (1) is entire, with no convergence
assumptions on any approximating sequence. -/
theorem E_entire (ω : Parameters) : Differentiable ℂ (E ω) := by
  have hn : Summable (fun i => (-ω.neg i) ^ 2) := by
    simpa only [neg_sq] using ω.neg_sq_summable
  exact ((by fun_prop : Differentiable ℂ
    (fun z : ℂ => Complex.exp (-(ω.gamma1 : ℂ) * z - (ω.gamma2 : ℂ) / 2 * z ^ 2))).mul
      (canonicalProduct_entire ω.pos_sq_summable)).mul (canonicalProduct_entire hn)

@[simp] theorem E_zero (ω : Parameters) : E ω 0 = 1 := by simp [E]

end OV
