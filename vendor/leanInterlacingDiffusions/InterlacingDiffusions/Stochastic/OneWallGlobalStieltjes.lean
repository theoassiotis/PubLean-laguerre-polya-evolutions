module

public import InterlacingDiffusions.Stochastic.OneWallGlobalExistenceUpper
public import InterlacingDiffusions.Reflection.Stopped
import Mathlib.Tactic

/-! Canonical actual Stieltjes representatives of globally continuous increasing
one-wall push paths, and global contact support from their proved local actual
certificates. The original adapted raw real processes are unchanged. No
measurability of the map into Stieltjes functions, null completion or version
hypothesis is assumed. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace InterlacingDiffusions.Stochastic

/-- The original continuous increasing zero-initial path itself on its good
samples, and the zero Stieltjes function on all other samples. -/
def continuousMonotoneStieltjes (K : ℝ≥0 → ℝ) : StieltjesFunction ℝ≥0 :=
  if h : Continuous K ∧ Monotone K ∧ K 0 = 0 then
    { toFun := K
      mono' := h.2.1
      right_continuous' := fun _ => h.1.continuousAt.continuousWithinAt }
  else 0

lemma continuous_continuousMonotoneStieltjes (K : ℝ≥0 → ℝ) :
    Continuous (continuousMonotoneStieltjes K) := by
  unfold continuousMonotoneStieltjes
  split_ifs with h
  · exact h.1
  · exact continuous_const

lemma continuousMonotoneStieltjes_zero (K : ℝ≥0 → ℝ) :
    continuousMonotoneStieltjes K 0 = 0 := by
  unfold continuousMonotoneStieltjes
  split_ifs with h
  · exact h.2.2
  · rfl

lemma continuousMonotoneStieltjes_apply_of_regular (K : ℝ≥0 → ℝ)
    (h : Continuous K ∧ Monotone K ∧ K 0 = 0) (t : ℝ≥0) :
    continuousMonotoneStieltjes K t = K t := by
  simp [continuousMonotoneStieltjes, h]

/-- Local contact certificates agreeing with an actual Stieltjes function
identify its global contact support. The proof uses actual stopped measures. -/
theorem stieltjes_global_contact_of_local (K : StieltjesFunction ℝ≥0)
    (X w : ℝ≥0 → ℝ)
    (hlocal : ∀ T : ℝ≥0, ∃ k : StieltjesFunction ℝ≥0,
      (∀ t, t ≤ T → k t = K t) ∧
      ∀ᵐ t ∂k.measure.restrict (Iic T), X t = w t) :
    ∀ᵐ t ∂K.measure, X t = w t := by
  have hp (n : ℕ) : ∀ᵐ t ∂K.measure.restrict (Iic (n : ℝ≥0)), X t = w t := by
    obtain ⟨k, heq, hc⟩ := hlocal n
    have hstop : Reflection.stoppedStieltjes K n = Reflection.stoppedStieltjes k n := by
      ext t
      exact (heq (min t n) (min_le_right _ _)).symm
    rw [← Reflection.stoppedStieltjes_measure K n, hstop,
      Reflection.stoppedStieltjes_measure k n]
    exact hc
  have hall : ∀ᵐ t ∂K.measure, ∀ n : ℕ, t ∈ Iic (n : ℝ≥0) → X t = w t :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' measurableSet_Iic).mp (hp n)
  filter_upwards [hall] with t ht
  apply ht ⌈(t : ℝ)⌉₊
  exact_mod_cast Nat.le_ceil (t : ℝ)

section Solutions
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {ξ : Ω → ℝ} {l u : Ω → C(ℝ≥0, ℝ)}

/-- Canonical Stieltjes representative; the original adapted real push is
retained, with simultaneous all-time equality proved on one full event. -/
def OneLowerWallGlobalSolution.pushStieltjes
    (S : OneLowerWallGlobalSolution P B hB ℱ hBa hind σ b ξ l) (ω : Ω) :
    StieltjesFunction ℝ≥0 := continuousMonotoneStieltjes (fun t => S.push t ω)

/-- The canonical actual measure of the raw lower push has global contact
support. No new measurability or completion hypothesis occurs. -/
theorem OneLowerWallGlobalSolution.pushStieltjes_spec
    (S : OneLowerWallGlobalSolution P B hB ℱ hBa hind σ b ξ l) :
    (∀ ω, Continuous (S.pushStieltjes ω)) ∧
    (∀ ω, S.pushStieltjes ω 0 = 0) ∧
    (∀ᵐ ω ∂P, ∀ t, S.pushStieltjes ω t = S.push t ω) ∧
    ∀ᵐ ω ∂P, ∀ᵐ t ∂(S.pushStieltjes ω).measure, S.path t ω = l ω t := by
  refine ⟨fun ω => continuous_continuousMonotoneStieltjes _,
    fun ω => continuousMonotoneStieltjes_zero _, ?_, ?_⟩
  · filter_upwards [S.continuous_push, S.monotone_push] with ω hc hm t
    exact continuousMonotoneStieltjes_apply_of_regular _ ⟨hc, hm, S.push_zero ω⟩ t
  · filter_upwards [S.continuous_push, S.monotone_push, S.local_regulator] with ω hc hm hlocal
    apply stieltjes_global_contact_of_local (S.pushStieltjes ω) (fun t => S.path t ω) (l ω)
    intro T
    obtain ⟨k, _hk, _h0, heq, hcontact⟩ := hlocal T
    refine ⟨k, ?_, hcontact⟩
    intro t ht
    exact (heq t ht).trans
      (continuousMonotoneStieltjes_apply_of_regular _ ⟨hc, hm, S.push_zero ω⟩ t).symm

/-- The actual lower regulator measure gives no mass to strict noncontact. -/
theorem OneLowerWallGlobalSolution.pushStieltjes_contact_null
    (S : OneLowerWallGlobalSolution P B hB ℱ hBa hind σ b ξ l) :
    ∀ᵐ ω ∂P, (S.pushStieltjes ω).measure {t | l ω t < S.path t ω} = 0 := by
  filter_upwards [S.pushStieltjes_spec.2.2.2] with ω h
  have hnull : (S.pushStieltjes ω).measure {t | S.path t ω ≠ l ω t} = 0 := ae_iff.mp h
  exact measure_mono_null (fun t ht => ne_of_gt ht) hnull

/-- Upper-wall canonical Stieltjes representative of the unchanged raw push. -/
def OneUpperWallGlobalSolution.pushStieltjes
    (S : OneUpperWallGlobalSolution P B hB ℱ hBa hind σ b ξ u) (ω : Ω) :
    StieltjesFunction ℝ≥0 := continuousMonotoneStieltjes (fun t => S.push t ω)

/-- Upper-wall counterpart of the actual global contact correspondence. -/
theorem OneUpperWallGlobalSolution.pushStieltjes_spec
    (S : OneUpperWallGlobalSolution P B hB ℱ hBa hind σ b ξ u) :
    (∀ ω, Continuous (S.pushStieltjes ω)) ∧
    (∀ ω, S.pushStieltjes ω 0 = 0) ∧
    (∀ᵐ ω ∂P, ∀ t, S.pushStieltjes ω t = S.push t ω) ∧
    ∀ᵐ ω ∂P, ∀ᵐ t ∂(S.pushStieltjes ω).measure, S.path t ω = u ω t := by
  refine ⟨fun ω => continuous_continuousMonotoneStieltjes _,
    fun ω => continuousMonotoneStieltjes_zero _, ?_, ?_⟩
  · filter_upwards [S.continuous_push, S.monotone_push] with ω hc hm t
    exact continuousMonotoneStieltjes_apply_of_regular _ ⟨hc, hm, S.push_zero ω⟩ t
  · filter_upwards [S.continuous_push, S.monotone_push, S.local_regulator] with ω hc hm hlocal
    apply stieltjes_global_contact_of_local (S.pushStieltjes ω) (fun t => S.path t ω) (u ω)
    intro T
    obtain ⟨k, _hk, _h0, heq, hcontact⟩ := hlocal T
    refine ⟨k, ?_, hcontact⟩
    intro t ht
    exact (heq t ht).trans
      (continuousMonotoneStieltjes_apply_of_regular _ ⟨hc, hm, S.push_zero ω⟩ t).symm

/-- The actual upper regulator measure gives no mass to strict noncontact. -/
theorem OneUpperWallGlobalSolution.pushStieltjes_contact_null
    (S : OneUpperWallGlobalSolution P B hB ℱ hBa hind σ b ξ u) :
    ∀ᵐ ω ∂P, (S.pushStieltjes ω).measure {t | S.path t ω < u ω t} = 0 := by
  filter_upwards [S.pushStieltjes_spec.2.2.2] with ω h
  have hnull : (S.pushStieltjes ω).measure {t | S.path t ω ≠ u ω t} = 0 := ae_iff.mp h
  exact measure_mono_null (fun t ht => ne_of_lt ht) hnull

end Solutions

end InterlacingDiffusions.Stochastic
