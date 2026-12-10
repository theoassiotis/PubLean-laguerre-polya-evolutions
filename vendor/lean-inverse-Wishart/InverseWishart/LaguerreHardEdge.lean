module

public import InverseWishart.LaguerreMehlerHeine
public import InverseWishart.BesselIntegral
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The projection sum in Proposition 4.2 converges to the regular Bessel integral. -/

@[expose] public section

open scoped BigOperators Topology
open Filter Finset MeasureTheory Set

namespace InverseWishart

open Draft

private noncomputable def meshIndex (N : ℕ) (t : ℝ) : ℕ :=
  Nat.ceil ((N : ℝ) * t)

private noncomputable def meshPoint (N : ℕ) (t : ℝ) : ℝ :=
  (meshIndex N t : ℝ) / (N : ℝ)

private theorem measurable_meshIndex (N : ℕ) : Measurable (meshIndex N) :=
  Nat.measurable_ceil.comp (measurable_const.mul measurable_id)

/-- The mesh uses the right endpoint on each interval of length 1/N. -/
private theorem meshIndex_eq (N : ℕ) (hN : 0 < N) (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)) :
    meshIndex N t = j + 1 := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [meshIndex, Nat.ceil_eq_iff (Nat.succ_ne_zero j), Nat.succ_sub_one]
  refine ⟨?_, ?_⟩
  · simpa only [mul_comm t] using (div_lt_iff₀ hN').mp ht.1
  · simpa only [mul_comm t] using (le_div_iff₀ hN').mp ht.2

private theorem integral_meshIndex (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, f (meshIndex N t)) =
      (∑ j ∈ range N, f (j + 1)) / (N : ℝ) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let a := fun j : ℕ => (j : ℝ) / (N : ℝ)
  let F := fun t : ℝ => f (meshIndex N t)
  have ha (j : ℕ) : a j ≤ a (j + 1) := by
    dsimp [a]
    gcongr
    omega
  have hc (j : ℕ) : EqOn F (fun _ => f (j + 1)) (Set.Ioc (a j) (a (j + 1))) :=
    fun _ ht => congrArg f (meshIndex_eq N hN j ht)
  have hI (j : ℕ) : IntervalIntegrable F volume (a j) (a (j + 1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ha j)]
    have hi : IntegrableOn (fun _ : ℝ => f (j + 1)) (Set.Ioc (a j) (a (j + 1))) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    exact hi.congr_fun (hc j).symm measurableSet_Ioc
  have hs := intervalIntegral.sum_integral_adjacent_intervals (f := F) (a := a) (n := N)
    (fun j _ => hI j)
  have hzero : a 0 = 0 := by simp [a]
  have hone : a N = 1 := div_self hN'.ne'
  rw [hzero, hone] at hs
  rw [← hs, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_of_le (ha j),
    setIntegral_congr_fun measurableSet_Ioc (hc j),
    ← intervalIntegral.integral_of_le (ha j), intervalIntegral.integral_const, smul_eq_mul]
  dsimp [a]
  push_cast
  ring

private theorem meshPoint_bounds (N : ℕ) (hN : 0 < N) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    t ≤ meshPoint N t ∧ meshPoint N t ≤ 1 ∧ meshPoint N t ≤ t + 1 / (N : ℝ) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_⟩
  · apply (le_div_iff₀ hN').mpr
    rw [mul_comm t]
    exact Nat.le_ceil _
  · apply (div_le_iff₀ hN').mpr
    rw [one_mul]
    exact_mod_cast (Nat.ceil_le.mpr
      (mul_le_of_le_one_right hN'.le ht.2) : meshIndex N t ≤ N)
  · apply (div_le_iff₀ hN').mpr
    have h := (Nat.ceil_lt_add_one (mul_nonneg hN'.le ht.1.le)).le
    change (meshIndex N t : ℝ) ≤ (N : ℝ) * t + 1 at h
    rwa [add_mul, div_mul_cancel₀ 1 hN'.ne', mul_comm t]

private theorem tendsto_meshPoint {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun N : ℕ => meshPoint N t) atTop (𝓝 t) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add t
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact (eventually_gt_atTop (0 : ℕ)).mono fun N hN => (meshPoint_bounds N hN ht).1
  · exact (eventually_gt_atTop (0 : ℕ)).mono fun N hN => (meshPoint_bounds N hN ht).2.2

private theorem tendsto_meshIndex {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => meshIndex N t) atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  exact tendsto_atTop_mono (fun N => Nat.le_ceil ((N : ℝ) * t))
    (tendsto_natCast_atTop_atTop.atTop_mul_const ht)

private theorem continuous_regularWave (ν : ℝ) (hν : -1 < ν) (n : ℕ) :
    Continuous (laguerreMehlerHeineWave ν n) := by
  have hp : Continuous (fun z : ℝ => monicLaguerre ν n (z / (n : ℝ))) := by
    simp_rw [← eval_monicLaguerrePolynomial ν hν n]
    exact (monicLaguerrePolynomial ν n).continuous.comp (continuous_id.div_const _)
  unfold laguerreMehlerHeineWave laguerreMehlerHeinePolynomial
  fun_prop

private theorem regularWave_bound (ν : ℝ) (hν : -1 < ν) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n z, z ∈ Set.Icc 0 R → |laguerreMehlerHeineWave ν n z| ≤ C) ∧
      (∀ z, z ∈ Set.Icc 0 R → |laguerreMehlerHeineLimit ν z| ≤ C) := by
  classical
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).bddAbove_image
    (continuous_laguerreMehlerHeineLimit ν).abs.continuousOn
  have hb (z : ℝ) (hz : z ∈ Set.Icc 0 R) : |laguerreMehlerHeineLimit ν z| ≤ B :=
    hB (mem_image_of_mem _ hz)
  have hU := Metric.tendstoUniformlyOn_iff.mp (laguerreMehlerHeineWave_uniform ν hν R)
    1 zero_lt_one
  obtain ⟨m, hm⟩ := eventually_atTop.mp hU
  have hbounded (n : ℕ) : ∃ A : ℝ, ∀ z ∈ Set.Icc 0 R, |laguerreMehlerHeineWave ν n z| ≤ A := by
    obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).bddAbove_image
      (continuous_regularWave ν hν n).abs.continuousOn
    exact ⟨A, fun z hz => hA (mem_image_of_mem _ hz)⟩
  choose A hA using hbounded
  let S := ∑ n ∈ range m, max (A n) 0
  have hS : 0 ≤ S := sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨max B 0 + 2 + S, by positivity, ?_, ?_⟩
  · intro n z hz
    by_cases hn : m ≤ n
    · have Hd : dist (laguerreMehlerHeineLimit ν z) (laguerreMehlerHeineWave ν n z) < 1 :=
        hm n hn z hz
      rw [Real.dist_eq, abs_sub_comm] at Hd
      have Hd' := abs_sub_abs_le_abs_sub (laguerreMehlerHeineWave ν n z) (laguerreMehlerHeineLimit ν z)
      linarith [hb z hz, le_max_left B 0]
    · have hn' : n ∈ range m := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
      have H : max (A n) 0 ≤ S :=
        single_le_sum (f := fun k => max (A k) 0) (fun _ _ => le_max_right _ _) hn'
      linarith [hA n z hz, le_max_left (A n) 0, le_max_right B 0]
  · intro z hz
    linarith [hb z hz, le_max_left B 0]


private theorem tendsto_regularWave (ν : ℝ) (hν : -1 < ν) (R : ℝ)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {z : ℕ → ℝ} {w : ℝ}
    (hz : Tendsto z atTop (𝓝 w)) (hmem : ∀ᶠ n in atTop, z n ∈ Set.Icc 0 R) :
    Tendsto (fun n => laguerreMehlerHeineWave ν (m n) (z n)) atTop
      (𝓝 (laguerreMehlerHeineLimit ν w)) := by
  have hu : TendstoUniformlyOn (fun n => laguerreMehlerHeineWave ν (m n))
      (laguerreMehlerHeineLimit ν) atTop (Set.Icc 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact hm.eventually (Metric.tendstoUniformlyOn_iff.mp
      (laguerreMehlerHeineWave_uniform ν hν R) ε hε)
  exact hu.tendsto_comp (continuous_laguerreMehlerHeineLimit ν).continuousAt.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hz, hmem⟩)

private abbrev KernelPoint := Positive × Positive

private noncomputable def regularPrefactor (ν : ℝ) (p : KernelPoint) : ℝ :=
  (p.1.val / 4) ^ (ν / 2) * (p.2.val / 4) ^ (ν / 2) / 4

private theorem continuous_regularPrefactor (ν : ℝ) : Continuous (regularPrefactor ν) := by
  have hc₁ : Continuous (fun p : KernelPoint => (p.1.val / 4) ^ (ν / 2)) :=
    ((continuous_subtype_val.comp continuous_fst).div_const 4).rpow_const
      (fun p => Or.inl (div_pos p.1.property (by norm_num)).ne')
  have hc₂ : Continuous (fun p : KernelPoint => (p.2.val / 4) ^ (ν / 2)) :=
    ((continuous_subtype_val.comp continuous_snd).div_const 4).rpow_const
      (fun p => Or.inl (div_pos p.2.property (by norm_num)).ne')
  exact (hc₁.mul hc₂).div_const 4

private noncomputable def regularIntegrand (ν : ℝ) (p : KernelPoint) (t : ℝ) : ℝ :=
  t ^ ν * laguerreMehlerHeineLimit ν (t * (p.1.val / 4)) *
    laguerreMehlerHeineLimit ν (t * (p.2.val / 4))

private noncomputable def meshSummand (ν : ℝ) (N : ℕ) (p : KernelPoint) (n : ℕ) : ℝ :=
  ((n : ℝ) / (N : ℝ)) ^ ν *
    laguerreMehlerHeineWave ν n ((n : ℝ) / (N : ℝ) * (p.1.val / 4)) *
    laguerreMehlerHeineWave ν n ((n : ℝ) / (N : ℝ) * (p.2.val / 4))

private theorem measurable_regularIntegrand (ν : ℝ) (p : KernelPoint) :
    Measurable (regularIntegrand ν p) := by
  have hx := (continuous_laguerreMehlerHeineLimit ν).comp (continuous_id.mul_const (p.1.val / 4))
  have hy := (continuous_laguerreMehlerHeineLimit ν).comp (continuous_id.mul_const (p.2.val / 4))
  exact ((measurable_id.pow_const ν).mul hx.measurable).mul hy.measurable

private theorem scaledArg_mem_Icc {R t : ℝ} {x : Positive}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hx : x.val / 4 ≤ R) :
    t * (x.val / 4) ∈ Set.Icc 0 R := by
  have h₀ : 0 ≤ x.val / 4 := div_nonneg x.property.le (by norm_num)
  exact ⟨mul_nonneg ht h₀, (mul_le_of_le_one_left h₀ ht₁).trans hx⟩

private theorem rpow_mesh_le (ν : ℝ) {t a : ℝ} (ht : 0 < t) (hta : t ≤ a) (ha : a ≤ 1) :
    a ^ ν ≤ 1 + t ^ ν := by
  by_cases hν : 0 ≤ ν
  · exact (Real.rpow_le_one (ht.le.trans hta) ha hν).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg ht.le ν))
  · exact (Real.rpow_le_rpow_of_nonpos ht hta (le_of_not_ge hν)).trans
      (le_add_of_nonneg_left zero_le_one)

private theorem tendsto_meshIntegral (ν : ℝ) (hν : -1 < ν) (R : ℝ)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {p : ℕ → KernelPoint} {q : KernelPoint}
    (hp : Tendsto p atTop (𝓝 q))
    (hR : ∀ n, (p n).1.val / 4 ≤ R ∧ (p n).2.val / 4 ≤ R) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..1, meshSummand ν (r n) (p n) (meshIndex (r n) t))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, regularIntegrand ν q t)) := by
  obtain ⟨B, hB, hw, _⟩ := regularWave_bound ν hν R
  let F := fun n t => meshSummand ν (r n) (p n) (meshIndex (r n) t)
  have hx : Tendsto (fun n => (p n).1.val / 4) atTop (𝓝 (q.1.val / 4)) :=
    ((continuous_subtype_val.comp continuous_fst).div_const 4).continuousAt.tendsto.comp hp
  have hy : Tendsto (fun n => (p n).2.val / 4) atTop (𝓝 (q.2.val / 4)) :=
    ((continuous_subtype_val.comp continuous_snd).div_const 4).continuousAt.tendsto.comp hp
  have hR0 : ∀ᶠ n in atTop, 0 < r n := hr.eventually (eventually_gt_atTop (0 : ℕ))
  simp only [intervalIntegral.integral_of_le zero_le_one]
  change Tendsto (fun n => ∫ t in Set.Ioc (0 : ℝ) 1, F n t) _
    (𝓝 (∫ t in Set.Ioc (0 : ℝ) 1, regularIntegrand ν q t))
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun t : ℝ => (1 + t ^ ν) * (B * B))
  · exact Eventually.of_forall fun n => ((measurable_of_countable (meshSummand ν (r n) (p n))).comp
      (measurable_meshIndex (r n))).aestronglyMeasurable
  · filter_upwards [hR0] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨htm, hm₁, _⟩ := meshPoint_bounds (r n) hn ht
    have hm₀ : 0 ≤ meshPoint (r n) t := ht.1.le.trans htm
    have hX := hw (meshIndex (r n) t) _ (scaledArg_mem_Icc hm₀ hm₁ (hR n).1)
    have hY := hw (meshIndex (r n) t) _ (scaledArg_mem_Icc hm₀ hm₁ (hR n).2)
    change ‖(meshPoint (r n) t) ^ ν * _ * _‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hm₀ ν)]
    calc
      _ ≤ (1 + t ^ ν) * B * B :=
        mul_le_mul (mul_le_mul (rpow_mesh_le ν ht.1 htm hm₁) hX (abs_nonneg _)
          (add_nonneg zero_le_one (Real.rpow_nonneg ht.1.le ν))) hY (abs_nonneg _)
          (mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg ht.1.le ν)) hB.le)
      _ = _ := by ring
  · exact (integrable_const (1 : ℝ) |>.add
      ((intervalIntegral.intervalIntegrable_rpow' hν).1 :
        Integrable (fun t : ℝ => t ^ ν) (volume.restrict (Set.Ioc 0 1)))).mul_const (B * B)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hi := (tendsto_meshIndex ht.1).comp hr
    have hm := (tendsto_meshPoint ht).comp hr
    have hpt (j : ℕ) (hj : 0 < r j) :
       0 ≤ meshPoint (r j) t ∧ meshPoint (r j) t ≤ 1 := by
      obtain ⟨h₁, h₂, _⟩ := meshPoint_bounds (r j) hj ht
      exact ⟨ht.1.le.trans h₁, h₂⟩
    have hxt := tendsto_regularWave ν hν R hi (hm.mul hx)
      (hR0.mono fun j hj => scaledArg_mem_Icc (hpt j hj).1 (hpt j hj).2 (hR j).1)
    have hyt := tendsto_regularWave ν hν R hi (hm.mul hy)
      (hR0.mono fun j hj => scaledArg_mem_Icc (hpt j hj).1 (hpt j hj).2 (hR j).2)
    exact ((hm.rpow_const (Or.inl ht.1.ne')).mul hxt).mul hyt

private theorem tendsto_regularIntegral (ν : ℝ) (hν : -1 < ν) (R : ℝ)
    {p : ℕ → KernelPoint} {q : KernelPoint} (hp : Tendsto p atTop (𝓝 q))
    (hR : ∀ n, (p n).1.val / 4 ≤ R ∧ (p n).2.val / 4 ≤ R) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..1, regularIntegrand ν (p n) t)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, regularIntegrand ν q t)) := by
  obtain ⟨B, hB, _, hw⟩ := regularWave_bound ν hν R
  have hx : Tendsto (fun n => (p n).1.val / 4) atTop (𝓝 (q.1.val / 4)) :=
    ((continuous_subtype_val.comp continuous_fst).div_const 4).continuousAt.tendsto.comp hp
  have hy : Tendsto (fun n => (p n).2.val / 4) atTop (𝓝 (q.2.val / 4)) :=
    ((continuous_subtype_val.comp continuous_snd).div_const 4).continuousAt.tendsto.comp hp
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply tendsto_integral_of_dominated_convergence (bound := fun t : ℝ => (t ^ ν) * (B * B))
  · exact fun n => (measurable_regularIntegrand ν (p n)).aestronglyMeasurable
  · exact ((intervalIntegral.intervalIntegrable_rpow' hν).1 :
        Integrable (fun t : ℝ => t ^ ν) (volume.restrict (Set.Ioc 0 1))).mul_const (B * B)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hX := hw _ (scaledArg_mem_Icc ht.1.le ht.2 (hR n).1)
    have hY := hw _ (scaledArg_mem_Icc ht.1.le ht.2 (hR n).2)
    dsimp [regularIntegrand]
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le ν)]
    calc
      _ ≤ t ^ ν * B * B := mul_le_mul (mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg ht.1.le ν))
        hY (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg ht.1.le ν) hB.le)
      _ = _ := by ring
  · apply Eventually.of_forall
    intro t
    have hlim := continuous_laguerreMehlerHeineLimit ν
    exact (tendsto_const_nhds.mul (hlim.continuousAt.tendsto.comp (hx.const_mul t))).mul
      (hlim.continuousAt.tendsto.comp (hy.const_mul t))


private noncomputable def zeroContribution (ν : ℝ) (N : ℕ) (p : KernelPoint) : ℝ :=
  if hN : 0 < N then
    (1 / (4 * (N : ℝ))) * laguerreWavefunction ν 0 (hardEdgeLocation hN p.1) *
      laguerreWavefunction ν 0 (hardEdgeLocation hN p.2)
  else 0

/-- The integral of the right-endpoint step function includes one endpoint
beyond the projection sum. Subtract that endpoint and add the degree-zero term. -/
private theorem kernel_eq_meshIntegral (ν : ℝ) (hν : -1 < ν)
    {N : ℕ} (hN : 0 < N) (p : KernelPoint) :
    hardEdgeLaguerreKernel ν N p.1 p.2 =
      zeroContribution ν N p + regularPrefactor ν p *
        ((∫ t in (0 : ℝ)..1, meshSummand ν N p (meshIndex N t)) -
          meshSummand ν N p N / (N : ℝ)) := by
  let f := meshSummand ν N p
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hshift : ∑ j ∈ range N, f (j + 1) =
      (∑ j ∈ (range N).erase 0, f j) + f N := by
    have h₁ := Finset.sum_range_succ' f N
    have h₂ := Finset.sum_range_succ f N
    have h₃ := Finset.sum_erase_add (range N) f (Finset.mem_range.mpr hN)
    linarith
  rw [integral_meshIndex N hN, zeroContribution, dite_eq_left hN, regularPrefactor]
  change hardEdgeLaguerreKernel ν N p.1 p.2 =
    (1 / (4 * (N : ℝ))) * laguerreWavefunction ν 0 (hardEdgeLocation hN p.1) *
      laguerreWavefunction ν 0 (hardEdgeLocation hN p.2) +
      (p.1.val / 4) ^ (ν / 2) * (p.2.val / 4) ^ (ν / 2) / 4 *
        ((∑ j ∈ range N, f (j + 1)) / (N : ℝ) - f N / (N : ℝ))
  rw [hshift, hardEdgeLaguerreKernel_eq_mehlerHeine_sum ν hν hN]
  change (1 / (4 * (N : ℝ))) *
      (laguerreWavefunction ν 0 (hardEdgeLocation hN p.1) *
        laguerreWavefunction ν 0 (hardEdgeLocation hN p.2) +
        (p.1.val / 4) ^ (ν / 2) * (p.2.val / 4) ^ (ν / 2) *
          ∑ j ∈ (range N).erase 0, f j) = _
  field_simp [hN']
  ring

private theorem tendsto_lastMeshTerm (ν : ℝ) (hν : -1 < ν) (R : ℝ)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {p : ℕ → KernelPoint} {q : KernelPoint}
    (hp : Tendsto p atTop (𝓝 q))
    (hR : ∀ n, (p n).1.val / 4 ≤ R ∧ (p n).2.val / 4 ≤ R) :
    Tendsto (fun n => meshSummand ν (r n) (p n) (r n) / (r n : ℝ)) atTop (𝓝 0) := by
  have hx : Tendsto (fun n => (p n).1.val / 4) atTop (𝓝 (q.1.val / 4)) :=
    ((continuous_subtype_val.comp continuous_fst).div_const 4).continuousAt.tendsto.comp hp
  have hy : Tendsto (fun n => (p n).2.val / 4) atTop (𝓝 (q.2.val / 4)) :=
    ((continuous_subtype_val.comp continuous_snd).div_const 4).continuousAt.tendsto.comp hp
  have hxt := tendsto_regularWave ν hν R hr hx (Eventually.of_forall fun n =>
    ⟨div_nonneg (p n).1.property.le (by norm_num), (hR n).1⟩)
  have hyt := tendsto_regularWave ν hν R hr hy (Eventually.of_forall fun n =>
    ⟨div_nonneg (p n).2.property.le (by norm_num), (hR n).2⟩)
  have hscale := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hr
  have hlim := (hxt.mul hyt).mul hscale
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
  have hn' : (r n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Function.comp_apply, meshSummand, div_self hn', Real.one_rpow, one_mul,
    div_eq_mul_inv]

private theorem tendsto_zeroContribution (ν : ℝ) (hν : -1 < ν) {C : Set KernelPoint}
    (hC : IsCompact C) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {p : ℕ → KernelPoint}
    (hpC : ∀ n, p n ∈ C) :
    Tendsto (fun n => zeroContribution ν (r n) (p n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hu := Metric.tendstoUniformlyOn_iff.mp
    (hardEdgeLaguerre_zero_term_tendsto ν hν hC) ε hε
  filter_upwards [hr.eventually hu] with n hn
  rw [dist_comm]
  exact hn (p n) (hpC n)

private theorem tendsto_hardEdgeLaguerreKernel_on_seq (ν : ℝ) (hν : -1 < ν)
    {C : Set KernelPoint} (hC : IsCompact C) (R : ℝ) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {p : ℕ → KernelPoint} {q : KernelPoint} (hp : Tendsto p atTop (𝓝 q)) (hpC : ∀ n, p n ∈ C)
    (hR : ∀ n, (p n).1.val / 4 ≤ R ∧ (p n).2.val / 4 ≤ R) :
    Tendsto (fun n => hardEdgeLaguerreKernel ν (r n) (p n).1 (p n).2)
      atTop (𝓝 (regularPrefactor ν q * ∫ t in (0 : ℝ)..1, regularIntegrand ν q t)) := by
  have h₀ := tendsto_zeroContribution ν hν hC hr hpC
  have h₁ := (continuous_regularPrefactor ν).continuousAt.tendsto.comp hp
  have h₂ := tendsto_meshIntegral ν hν R hr hp hR
  have h₃ := tendsto_lastMeshTerm ν hν R hr hp hR
  have h := h₀.add (h₁.mul (h₂.sub h₃))
  rw [sub_zero, zero_add] at h
  apply h.congr'
  filter_upwards [hr.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
  exact (kernel_eq_meshIntegral ν hν hn (p n)).symm

/-- The compact-uniform hard-edge kernel limit in Proposition 4.2, with the
exact scaling and diagonal of Definition 1.5. -/
theorem laguerreHardEdgeLimit : LaguerreHardEdgeLimit := by
  intro ν hν C hC
  obtain ⟨Rx, hRx⟩ := hC.bddAbove_image
    ((continuous_subtype_val.comp continuous_fst).div_const (4 : ℝ)).continuousOn
  obtain ⟨Ry, hRy⟩ := hC.bddAbove_image
    ((continuous_subtype_val.comp continuous_snd).div_const (4 : ℝ)).continuousOn
  let R := max Rx Ry
  have hR (p : KernelPoint) (hp : p ∈ C) : p.1.val / 4 ≤ R ∧ p.2.val / 4 ≤ R :=
    ⟨(hRx (mem_image_of_mem _ hp)).trans (le_max_left _ _),
      (hRy (mem_image_of_mem _ hp)).trans (le_max_right _ _)⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  have hfreq : ∃ᶠ n in atTop, ∃ p ∈ C,
      ε ≤ dist (besselKernel ν p.1 p.2) (hardEdgeLaguerreKernel ν n p.1 p.2) := by
    intro he
    apply hn
    filter_upwards [he] with n hn p hp
    exact lt_of_not_ge (fun h => hn ⟨p, hp, h⟩)
  obtain ⟨r, hr, hbad⟩ := exists_seq_forall_of_frequently hfreq
  choose p hpC hbad using hbad
  obtain ⟨q, hqC, σ, hσ, hp⟩ := hC.tendsto_subseq hpC
  have hRC (n : ℕ) := hR (p (σ n)) (hpC (σ n))
  have hfinite := tendsto_hardEdgeLaguerreKernel_on_seq ν hν hC R
    (hr.comp hσ.tendsto_atTop) hp (fun n => hpC (σ n)) hRC
  have hlimit := ((continuous_regularPrefactor ν).continuousAt.tendsto.comp hp).mul
    (tendsto_regularIntegral ν hν R hp hRC)
  have hBseq (n : ℕ) : besselKernel ν (p (σ n)).1 (p (σ n)).2 =
      regularPrefactor ν (p (σ n)) * ∫ t in (0 : ℝ)..1, regularIntegrand ν (p (σ n)) t :=
    besselKernel_eq_integral_mehlerHeine ν hν _ _
  have hBlim : Tendsto (fun n => besselKernel ν (p (σ n)).1 (p (σ n)).2) atTop
      (𝓝 (regularPrefactor ν q * ∫ t in (0 : ℝ)..1, regularIntegrand ν q t)) :=
    hlimit.congr (fun n => (hBseq n).symm)
  have hdist := hBlim.dist hfinite
  rw [dist_self] at hdist
  exact hε.not_ge (ge_of_tendsto' hdist (fun n => hbad (σ n)))

end InverseWishart
