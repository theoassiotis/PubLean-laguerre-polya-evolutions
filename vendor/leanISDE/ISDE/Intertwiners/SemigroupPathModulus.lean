import ISDE.Intertwiners.FellerNormContinuity
import ISDE.Intertwiners.PathIncrementMoment
import ISDE.Intertwiners.PathModulusProbability

/-! Uniform convergence of Feller semigroups gives a common modulus of
continuity for each pulled-back test. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace ISDE

private theorem exists_closed_window_of_lim_zero {a : Time → ℝ}
    (ha : Tendsto a (𝓝 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : Time, 0 < δ ∧ ∀ t ≤ δ, a t < ε := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (ha (Iio_mem_nhds hε))
  let d : Time := (r/2).toNNReal
  have hd : (d:ℝ) = r/2 := Real.coe_toNNReal _ (half_pos hr).le
  refine ⟨d, NNReal.coe_pos.mp (by rw [hd]; exact half_pos hr), fun t ht => hb ?_⟩
  have ht' : (t:ℝ) ≤ r/2 := by rw [← hd]; exact_mod_cast ht
  change |(t:ℝ) - ((0:Time):ℝ)| < r
  simpa using ht'.trans_lt (half_lt_self hr)

variable {S : Type*} {E : ℕ → Type*}
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [T2Space S]
  [SecondCountableTopology S] [LocallyCompactSpace S]
  [∀ n, TopologicalSpace (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] [∀ n, T2Space (E n)]
  [∀ n, SecondCountableTopology (E n)] [∀ n, LocallyCompactSpace (E n)]
  {P : MarkovSemigroup S} {Pₙ : ∀ n, MarkovSemigroup (E n)}
  (F : IsFeller P) (Fn : ∀ n, IsFeller (Pₙ n))
  (π : ∀ n, C₀(S, ℝ) →L[ℝ] C₀(E n, ℝ))

/-- The uniform approximation of finite Feller semigroups on pulled-back tests. -/
def UniformSemigroupApproximation : Prop :=
  ∀ (f : C₀(S, ℝ)) (T : Time) (ε : ℝ), 0 < ε →
    ∀ᶠ n in atTop, ∀ t ≤ T, ‖(Fn n).operator t (π n f) - π n (F.operator t f)‖ < ε

variable (hπ : ∀ n f, ‖π n f‖ ≤ ‖f‖) (hApprox : UniformSemigroupApproximation F Fn π)

include F hApprox hπ in
/-- Every pulled-back test has a common small-time window at all finite levels. -/
theorem exists_uniform_small_time_of_semigroupApproximation
    (f : C₀(S, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : Time, 0 < δ ∧ ∀ (n : ℕ) (t : Time), t ≤ δ →
      ‖(Fn n).operator t (π n f) - π n f‖ < ε := by
  obtain ⟨d,hd,hde⟩ := exists_closed_window_of_lim_zero
    (tendsto_iff_norm_sub_tendsto_zero.mp (F.tendsto_operator_zero_norm f)) (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hApprox f 1 (ε / 2) (half_pos hε))
  choose δ hδ hδe using fun n => exists_closed_window_of_lim_zero
    (tendsto_iff_norm_sub_tendsto_zero.mp ((Fn n).tendsto_operator_zero_norm (π n f))) hε
  let d' := (Finset.range (N+1)).inf' Finset.nonempty_range_add_one δ
  have hd' : 0 < d' := (Finset.lt_inf'_iff _).mpr fun i _ => hδ i
  refine ⟨min 1 (min d d'), lt_min zero_lt_one (lt_min hd hd'), fun n t ht => ?_⟩
  have ht1 : t ≤ 1 := ht.trans (min_le_left _ _)
  have htd : t ≤ d := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htd' : t ≤ d' := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  change ‖(Fn n).operator t (π n f) - π n f‖ < ε
  by_cases hn : N ≤ n
  · have hTri := norm_sub_le_norm_sub_add_norm_sub ((Fn n).operator t (π n f))
      (π n (F.operator t f)) (π n f)
    have hEnd : ‖π n (F.operator t f) - π n f‖ < ε/2 := by
      rw [← map_sub]
      exact (hπ n _).trans_lt (hde _ htd)
    exact hTri.trans_lt (by linarith [hN n hn t ht1,hEnd])
  · have hmem : n ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
    exact hδe n t (htd'.trans (Finset.inf'_le δ hmem))

variable [∀ n, MetrizableSpace (E n)] (Q : ∀ n, PathFamily (Pₙ n))
  (hπsq : ∀ n (f : C₀(S, ℝ)), π n (f * f) = π n f * π n f)

include F Fn hπ hApprox hπsq in
private theorem exists_uniform_stopped_window_of_semigroupApproximation (f : C₀(S, ℝ)) (hf : ‖f‖ ≤ 1)
    {ε r : ℝ≥0} (hε : 0 < ε) (hr : 0 < r) :
    ∃ d : Time, 0 < d ∧ d ≤ 1/2 ∧ ∀ n (ν : ProbabilityMeasure (E n))
      (τ : Path (E n) → Time), IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)) →
      let μ := pathLaw (Q n) ν
      let g := π n f
      μ.toMeasure {p | ∃ u ≤ d, (ε:ℝ) < ‖g (p (τ p+u)) - g (p (τ p))‖} ≤ (r:ℝ≥0∞) := by
  let κ : ℝ := min ((ε:ℝ)/2) (((ε:ℝ)*(r:ℝ)/4)^2/3)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨d,hd,hdb⟩ := exists_uniform_small_time_of_semigroupApproximation F Fn π hπ hApprox f hκ
  obtain ⟨d',hd',hd'b⟩ := exists_uniform_small_time_of_semigroupApproximation F Fn π hπ hApprox (f*f) hκ
  let T := min (1/2:Time) (min d d')
  refine ⟨T,lt_min (by norm_num) (lt_min hd hd'),min_le_left _ _,fun n ν τ hτ => ?_⟩
  let G := Fn n
  let g := π n f
  have hg : ‖g‖ ≤ 1 := (hπ n f).trans hf
  have hT : T ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hT' : T ≤ d' := (min_le_right _ _).trans (min_le_right _ _)
  refine ((Q n).strongMarkov ν).measure_stopped_oscillation_le_of_semigroup_bounds G hτ T g hg hε hr ?_ ?_
  · intro u hu
    exact ((hdb n u (hu.trans hT)).le).trans (min_le_left _ _)
  · have hmul : π n (f*f) = g*g := hπsq n f
    have h₁ : ‖G.operator T (g*g) - g*g‖ < κ := by rw [← hmul]; exact hd'b n T hT'
    have h₂ : ‖G.operator T g - g‖ < κ := hdb n T hT
    have hb : κ ≤ ((ε:ℝ)*(r:ℝ)/4)^2/3 := min_le_right _ _
    linarith

include F Fn hπ hApprox hπsq in
/-- The uniform semigroup approximation gives a common scalar path modulus
for every starting probability at every finite level. -/
theorem exists_uniform_test_modulus_of_semigroupApproximation (f : C₀(S, ℝ)) (hf : ‖f‖ ≤ 1)
    (T : Time) {ε : ℝ} (hε : 0 < ε) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ d : Time, 0 < d ∧ ∀ n (ν : ProbabilityMeasure (E n)),
      let μ := pathLaw (Q n) ν
      let g := π n f
      μ.toMeasure (pathOscillationEvent g.toContinuousMap T d ε) ≤ r := by
  obtain ⟨b,hb,hSum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hr.ne'
    (fun _ : Unit => (1:ℝ≥0∞)) (by simp)
  let a : ℝ≥0 := b ()
  have ha : 0 < a := hb ()
  have ha' : (a:ℝ≥0∞) < r := by simpa [a] using hSum
  let e : ℝ≥0 := (ε/3).toNNReal
  have he : (e:ℝ) = ε/3 := Real.coe_toNNReal _ (by positivity)
  have he' : 0 < e := NNReal.coe_pos.mp (by rw [he]; positivity)
  let r₀ := a/4
  obtain ⟨d₀,hd₀,hd₀le,h₀⟩ := exists_uniform_stopped_window_of_semigroupApproximation F Fn π hπ hApprox Q hπsq f hf
    (ε := e/2) (r := r₀) (half_pos he') (div_pos ha (by norm_num))
  have hd₀' : 0 < (d₀:ℝ) := by exact_mod_cast hd₀
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (2*(T:ℝ)/(d₀:ℝ)))
  have hNpos : 0 < N := by exact_mod_cast (le_max_left _ _).trans_lt hN
  have hLarge : 2*(T:ℝ) ≤ (N:ℝ)*(d₀:ℝ) :=
    ((div_lt_iff₀ hd₀').mp ((le_max_right _ _).trans_lt hN)).le
  let r₁ := a / (2*(N:ℝ≥0))
  have hr₁ : 0 < r₁ := div_pos ha (by positivity)
  obtain ⟨d₁,hd₁,hd₁le,h₁⟩ := exists_uniform_stopped_window_of_semigroupApproximation F Fn π hπ hApprox Q hπsq f hf
    (ε := e/2) (r := r₁) (half_pos he') hr₁
  have hd (d : Time) (hd : d ≤ 1/2) : T+d < T+1 := by
    gcongr
    exact hd.trans_lt (by norm_num)
  refine ⟨d₁,hd₁,fun n ν => ?_⟩
  dsimp only
  let μ := pathLaw (Q n) ν
  let g := π n f
  have hMeas := measure_pathOscillationEvent_le_of_stopped μ.toMeasure g.toContinuousMap
    (NNReal.coe_pos.mpr he') T (T+1) d₀ d₁ hd₀ (hd _ hd₀le) (hd _ hd₁le) N hNpos hLarge
    (r₀:ℝ≥0∞) (r₁:ℝ≥0∞) (h₀ n ν) (h₁ n ν)
  have hε' : 3*(e:ℝ) = ε := by rw [he]; ring
  rw [hε'] at hMeas
  have hBudget : 2*r₀ + (N:ℝ≥0)*r₁ = a := by
    apply NNReal.coe_injective
    simp only [r₀,r₁, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat]
    have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
    field_simp
    ring
  have hB : 2*(r₀:ℝ≥0∞) + (N:ℝ≥0∞)*(r₁:ℝ≥0∞) = (a:ℝ≥0∞) := by exact_mod_cast hBudget
  exact hMeas.trans (hB.trans_le ha'.le)


end ISDE
