module

public import HuaPickrell.BrownianBasis
public import HuaPickrell.Statements
import Mathlib.Tactic

/-! Consequences of the exact strong solution and transition-law contracts in Lemma 4.2. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HuaPickrell

universe u

theorem isOpen_setOf_strict (n : ℕ) : IsOpen {x : Chamber n | Strict x} := by
  simp only [Strict, StrictMono, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · have hi : Continuous (fun x : Chamber n => x.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    have hj : Continuous (fun x : Chamber n => x.val j) :=
      (continuous_apply j).comp continuous_subtype_val
    simpa [hij] using isOpen_lt hi hj
  · simp [hij]

theorem dense_setOf_strict (n : ℕ) : Dense {x : Chamber n | Strict x} := by
  intro x
  let move (ε : Time) : Chamber n :=
    ⟨fun i => x.val i + (ε : ℝ) * (i.val : ℝ), by
      intro i j hij
      exact add_le_add (x.property hij) (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) ε.coe_nonneg)⟩
  have hcont : Continuous move := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_const.add (continuous_subtype_val.mul continuous_const)
  have hzero : move 0 = x := by
    apply Subtype.ext
    funext i
    simp [move]
  have hlim : Tendsto move (𝓝[>] (0 : Time)) (𝓝 x) := by
    rw [← hzero]
    exact hcont.continuousAt.continuousWithinAt
  apply mem_closure_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  intro i j hij
  have hpos : 0 < (ε : ℝ) := hε
  exact add_lt_add_of_le_of_lt (x.property hij.le)
    (mul_lt_mul_of_pos_left (by exact_mod_cast hij) hpos)

private theorem measurableSet_strict (n : ℕ) : MeasurableSet {x : Chamber n | Strict x} :=
  (isOpen_setOf_strict n).measurableSet

theorem measure_map_eq_kernel_of_initial {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {D : BrownianBasis n Ω μ} {X : Time → Ω → E} {P : MarkovSemigroup E}
    {x : E} (h : HasTransitionLaw D P X) (h0 : X 0 =ᵐ[μ] fun _ => x) (t : Time) :
    μ.map (X t) = P.kernel t x := by
  ext U hU
  have he := h 0 t univ MeasurableSet.univ U hU
  simp only [zero_add, Measure.restrict_univ] at he
  rw [he]
  calc
    _ = ∫⁻ _ : Ω, P.kernel t x U ∂μ :=
      lintegral_congr_ae (h0.mono fun _ heq => by rw [heq])
    _ = _ := by simp

theorem strict_entry_of_realizesHPSDE {n : ℕ} {s : ℂ} {P : MarkovSemigroup (Chamber n)}
    (h : RealizesHPSDE.{u} s n P) {t : Time} (ht : 0 < t) (x : Chamber n) :
    P.kernel t x {y | Strict y} = 1 := by
  obtain ⟨Ω, m, μ, hμ, ⟨D⟩⟩ := exists_brownianBasis.{u} n
  let _ : MeasurableSpace Ω := m
  have : IsProbabilityMeasure μ := hμ
  obtain ⟨X, hX, hmarkov⟩ := h Ω μ D x
  rw [← measure_map_eq_kernel_of_initial hmarkov hX.1.1.initial t]
  have hmeas : Measurable (X t) :=
    ((hX.1.1.adapted t).mono (D.filtration.le t)).measurable
  rw [Measure.map_apply hmeas (measurableSet_strict n)]
  rw [← measure_univ (μ := μ)]
  apply measure_congr
  filter_upwards [hX.2.1] with ω hω
  simp [hω t ht]

/-- Pathwise uniqueness on a single actual Brownian basis determines the semigroup. -/
theorem finiteHPSemigroup_unique {s : ℂ} {n : ℕ}
    {P Q : MarkovSemigroup (Chamber n)}
    (hP : IsFiniteHPSemigroup.{u} s n P) (hQ : IsFiniteHPSemigroup.{u} s n Q) :
    P = Q := by
  obtain ⟨Ω, m, μ, hμ, ⟨D⟩⟩ := exists_brownianBasis.{u} n
  let _ : MeasurableSpace Ω := m
  have : IsProbabilityMeasure μ := hμ
  have hkernel : P.kernel = Q.kernel := by
    funext t
    ext x : 1
    obtain ⟨X, hX, hPX⟩ := hP.choose_spec.choose_spec.2.2 Ω μ D x
    obtain ⟨Y, hY, hQY⟩ := hQ.choose_spec.choose_spec.2.2 Ω μ D x
    have hXY : X t =ᵐ[μ] Y t := (hX.2.2 Y hY.1).mono fun ω hω => hω t
    rw [← measure_map_eq_kernel_of_initial hPX hX.1.1.initial t,
      ← measure_map_eq_kernel_of_initial hQY hY.1.1.initial t]
    exact Measure.map_congr hXY
  cases P
  cases Q
  cases hkernel
  rfl

end HuaPickrell
