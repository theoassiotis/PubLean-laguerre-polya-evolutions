module

public import MatrixBougerol.L2FiniteDriverPicardStep
public import LaguerreEvolution.Internal.CoupledMeanSquareBounds
public import LaguerreEvolution.Internal.PicardExponentialProfile
import Mathlib.Tactic

/-! # Expected-energy and exponential profiles for unbounded Picard steps -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal MatrixBougerol.L2FiniteDriverPicardStep

namespace MatrixBougerol.L2PicardMomentProfile

theorem norm_moment_le_of_centered_cap
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (n : ℕ)
    (ξ Y : Ω → Fin n → ℝ) (hξ2 : MemLp ξ 2 P) (hY2 : MemLp Y 2 P)
    (C : ℝ) (hC : ∀ i, (∫ ω, (Y ω i - ξ ω i) ^ 2 ∂P) ≤ C) :
    (∫ ω, ‖Y ω‖ ^ 2 ∂P) ≤
      2 * (∑ i : Fin n, ∫ ω, ξ ω i ^ 2 ∂P) + 2 * (n : ℝ) * C := by
  have hint (i : Fin n) : Integrable (fun ω => 2 * ξ ω i ^ 2 +
      2 * (Y ω i - ξ ω i) ^ 2) P :=
    ((hξ2.eval i).integrable_sq.const_mul 2).add
      (((hY2.eval i).sub (hξ2.eval i)).integrable_sq.const_mul 2)
  calc
    _ ≤ ∫ ω, ∑ i : Fin n, (2 * ξ ω i ^ 2 + 2 * (Y ω i - ξ ω i) ^ 2) ∂P := by
      apply integral_mono hY2.norm.integrable_sq (integrable_finsetSum _ fun i _ => hint i)
      intro ω
      apply (finite_pi_norm_sq_le_sum_sq n (Y ω)).trans
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [sq_nonneg (ξ ω i - (Y ω i - ξ ω i))]
    _ = ∑ i : Fin n, (2 * (∫ ω, ξ ω i ^ 2 ∂P) +
        2 * (∫ ω, (Y ω i - ξ ω i) ^ 2 ∂P)) := by
      rw [integral_finsetSum _ (fun i _ => hint i)]
      apply Finset.sum_congr rfl
      intro i _
      have hip : Integrable (fun ω => (Y ω i - ξ ω i) ^ 2) P := by
        simpa only [Pi.sub_apply] using ((hY2.eval i).sub (hξ2.eval i)).integrable_sq
      rw [integral_add ((hξ2.eval i).integrable_sq.const_mul 2)
        (hip.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ ∑ i : Fin n, (2 * (∫ ω, ξ ω i ^ 2 ∂P) + 2 * C) := by
      apply Finset.sum_le_sum
      intro i _
      linarith only [hC i]
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem horizon_energy_eq_timeIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    (K : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hK : MemLp (horizonIntegrand K T) 2 (volume.prod P)) :
    (∫ z, horizonIntegrand K T z ^ 2 ∂volume.prod P) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, K r.toNNReal ω ^ 2 ∂P := by
  rw [integral_prod _ hK.integrable_sq]
  calc
    _ = ∫ r : ℝ, (Ioc (0 : ℝ) (T : ℝ)).indicator
        (fun r => ∫ ω, K r.toNNReal ω ^ 2 ∂P) r := by
      apply integral_congr_ae
      exact Eventually.of_forall fun r => by
        by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ) <;>
          simp [horizonIntegrand, itoTimeWindow, hr]
    _ = _ := integral_indicator measurableSet_Ioc

theorem horizon_memLp_and_profile_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (hK2 : ∀ t, MemLp (K t) 2 P)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (T : ℝ≥0)
    (hcap : ∀ s, s ≤ T → (∫ ω, K s ω ^ 2 ∂P) ≤ w s) :
    MemLp (horizonIntegrand K T) 2 (volume.prod P) ∧
      (∫ z, horizonIntegrand K T z ^ 2 ∂volume.prod P) ≤
        ∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal := by
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn
    hw.continuousOn
  have hCcap (s : ℝ≥0) (hs : s ≤ T) :
      (∫ ω, K s ω ^ 2 ∂P) ≤ (⌈D⌉₊ : ℝ) :=
    (hcap s hs).trans ((le_abs_self _).trans ((hD s ⟨bot_le, hs⟩).trans (Nat.le_ceil D)))
  have hprod := (horizon_memLp_and_energy ℱ K hKa hKc hK2 T (⌈D⌉₊ : ℝ≥0) hCcap).1
  refine ⟨hprod, ?_⟩
  have hEint : IntegrableOn (fun r : ℝ => ∫ ω, K r.toNNReal ω ^ 2 ∂P)
      (Ioc (0 : ℝ) (T : ℝ)) volume := by
    apply (integrable_indicator_iff measurableSet_Ioc).mp
    have he := hprod.integrable_sq.integral_prod_left
    convert he using 1
    funext r
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ) <;>
      simp [horizonIntegrand, itoTimeWindow, hr]
  have hwint : IntegrableOn (fun r : ℝ => w r.toNNReal) (Ioc (0 : ℝ) (T : ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hw.comp continuous_real_toNNReal).intervalIntegrable 0 T)
  rw [horizon_energy_eq_timeIntegral K T hprod]
  apply integral_mono_ae hEint hwint
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hcap r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)

/-- Linear growth yields the actual horizon energy from a time-dependent
expected state-energy profile, without a coefficient amplitude bound. -/
theorem linearGrowth_profile_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : Continuous f) (C : ℝ≥0) (hg : ∀ z, ‖f z‖ ≤ (C : ℝ) * (1 + ‖z‖))
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hX2 : ∀ t, MemLp (X t) 2 P)
    (Φ : ℝ≥0 → ℝ) (hΦ : Continuous Φ) (T : ℝ≥0)
    (hcap : ∀ s, s ≤ T → (∫ ω, ‖X s ω‖ ^ 2 ∂P) ≤ Φ s) :
    MemLp (horizonIntegrand (fun t ω => f (X t ω)) T) 2 (volume.prod P) ∧
      (∫ z, horizonIntegrand (fun t ω => f (X t ω)) T z ^ 2 ∂volume.prod P) ≤
        2 * (C : ℝ) ^ 2 * ∫ r in Ioc (0 : ℝ) (T : ℝ), (1 + Φ r.toNNReal) := by
  have hKa : StronglyAdapted ℱ (fun t ω => f (X t ω)) :=
    fun t => hf.comp_stronglyMeasurable (hXa t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => f (X t ω)) :=
    hXc.mono fun _ h => hf.comp h
  have hK2 (t) : MemLp (fun ω => f (X t ω)) 2 P :=
    (linearGrowth_moment_bound n f hf C (∫ ω, ‖X t ω‖ ^ 2 ∂P).toNNReal hg
      (X t) (hX2 t) (Real.le_coe_toNNReal _)).1
  have hKcap (s) (hs : s ≤ T) :
      (∫ ω, f (X s ω) ^ 2 ∂P) ≤ 2 * (C : ℝ) ^ 2 * (1 + Φ s) := by
    have hnonneg : 0 ≤ Φ s := (integral_nonneg fun _ => sq_nonneg _).trans (hcap s hs)
    exact (linearGrowth_moment_bound n f hf C ⟨Φ s, hnonneg⟩ hg (X s)
      (hX2 s) (hcap s hs)).2
  obtain ⟨hm, he⟩ := horizon_memLp_and_profile_energy ℱ _ hKa hKc hK2
    (fun s => 2 * (C : ℝ) ^ 2 * (1 + Φ s))
    (continuous_const.mul (continuous_const.add hΦ)) T hKcap
  exact ⟨hm, by simpa only [integral_const_mul] using he⟩
/-- The moment estimate consumes the actual coefficient integral classes and
literal step equation. Integrability follows from linear growth and the profile. -/
theorem finite_driver_successor_moment_profile_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsPreBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → ℝ) (σ : (Fin n → ℝ) → Fin m → ℝ) (Cb Cσ : ℝ≥0)
    (hb : Continuous b) (hσ : ∀ a, Continuous (fun z => σ z a))
    (hbg : ∀ z, ‖b z‖ ≤ (Cb : ℝ) * (1 + ‖z‖))
    (hσg : ∀ z a, ‖σ z a‖ ≤ (Cσ : ℝ) * (1 + ‖z‖))
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hX2 : ∀ t, MemLp (X t) 2 P)
    (Φ : ℝ≥0 → ℝ) (hΦ : Continuous Φ) (T : ℝ≥0)
    (hcap : ∀ s, s ≤ T → (∫ ω, ‖X s ω‖ ^ 2 ∂P) ≤ Φ s)
    (ξ U : Ω → ℝ) (hξ2 : MemLp ξ 2 P) (hU2 : MemLp U 2 P)
    (I : Fin m → Ω → ℝ) (H : Fin m → predictableL2Closure ℱ P)
    (hH : ∀ a, ((H a).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun t ω => σ (X t ω) a) T)
    (hI : ∀ a, I a =ᵐ[P] itoTerminalIsometry (hB a) ℱ (hBa a) (hind a) (H a))
    (hU : U =ᵐ[P] fun ω => ξ ω + (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω)) + ∑ a, I a ω) :
    (∫ ω, (U ω - ξ ω) ^ 2 ∂P) ≤
      4 * ((T : ℝ) * (Cb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2) *
        ∫ r in Ioc (0 : ℝ) (T : ℝ), (1 + Φ r.toNNReal) := by
  let D := fun t ω => b (X t ω)
  let A := adaptedTimePrimitive D T
  let F := ∫ r in Ioc (0 : ℝ) (T : ℝ), (1 + Φ r.toNNReal)
  have hDa : StronglyAdapted ℱ D := fun t => hb.comp_stronglyMeasurable (hXa t)
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := hXc.mono fun _ h => hb.comp h
  obtain ⟨hDp, hDe⟩ := linearGrowth_profile_energy ℱ n b hb Cb hbg X hXa hXc hX2 Φ hΦ T hcap
  obtain ⟨hA2, hAe⟩ := adaptedTimePrimitive_memLp_of_horizon_memLp ℱ D hDa hDc T hDp
  have hAe' : (∫ ω, A ω ^ 2 ∂P) ≤ 2 * (T : ℝ) * (Cb : ℝ) ^ 2 * F :=
    hAe.trans (by simpa only [F, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hDe T.coe_nonneg)
  have hI2 (a) : MemLp (I a) 2 P := (Lp.memLp _).ae_eq (hI a).symm
  have hIe (a) : (∫ ω, I a ω ^ 2 ∂P) ≤ 2 * (Cσ : ℝ) ^ 2 * F := by
    calc
      _ = ∫ ω, (itoTerminalIsometry (hB a) ℱ (hBa a) (hind a) (H a) ω) ^ 2 ∂P :=
        integral_congr_ae ((hI a).mono fun _ h => congrArg (fun x : ℝ => x ^ 2) h)
      _ = ∫ z, (H a).val z ^ 2 ∂volume.prod P :=
        itoTerminalIsometry_energy (hB a) ℱ (hBa a) (hind a) (H a)
      _ = ∫ z, horizonIntegrand (fun t ω => σ (X t ω) a) T z ^ 2 ∂volume.prod P :=
        integral_congr_ae ((hH a).mono fun _ h => congrArg (fun x : ℝ => x ^ 2) h)
      _ ≤ _ := (linearGrowth_profile_energy ℱ n (fun z => σ z a) (hσ a) Cσ
        (fun z => hσg z a) X hXa hXc hX2 Φ hΦ T hcap).2
  have hS2 : MemLp (fun ω => ∑ a, I a ω) 2 P := memLp_finsetSum _ fun a _ => hI2 a
  have hSe : (∫ ω, (∑ a, I a ω) ^ 2 ∂P) ≤ (m : ℝ) ^ 2 * (2 * (Cσ : ℝ) ^ 2 * F) := by
    calc
      _ ≤ ∫ ω, (m : ℝ) * ∑ a, I a ω ^ 2 ∂P := by
        apply integral_mono hS2.integrable_sq ((integrable_finsetSum _ fun a _ => (hI2 a).integrable_sq).const_mul _)
        intro ω
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun _ => (1 : ℝ)) (fun a => I a ω)
      _ = (m : ℝ) * ∑ a, ∫ ω, I a ω ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum _ (fun a _ => (hI2 a).integrable_sq)]
      _ ≤ (m : ℝ) * ∑ _a : Fin m, 2 * (Cσ : ℝ) ^ 2 * F :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hIe a) (Nat.cast_nonneg _)
      _ = _ := by simp; ring
  have heq : ∀ᵐ ω ∂P, U ω - ξ ω = A ω + ∑ a, I a ω := by
    filter_upwards [hU, (adaptedTimePrimitive_spec P D hDc).1] with ω hu ha
    change U ω - ξ ω = adaptedTimePrimitive D T ω + ∑ a, I a ω
    rw [ha T]
    linarith only [hu]
  calc
    _ ≤ ∫ ω, 2 * A ω ^ 2 + 2 * (∑ a, I a ω) ^ 2 ∂P := by
      apply integral_mono_ae (hU2.sub hξ2).integrable_sq
        ((hA2.integrable_sq.const_mul 2).add (hS2.integrable_sq.const_mul 2))
      filter_upwards [heq] with ω hω
      change (U ω - ξ ω) ^ 2 ≤ 2 * A ω ^ 2 + 2 * (∑ a, I a ω) ^ 2
      rw [hω]
      nlinarith only [sq_nonneg (A ω - ∑ a, I a ω)]
    _ = 2 * (∫ ω, A ω ^ 2 ∂P) + 2 * (∫ ω, (∑ a, I a ω) ^ 2 ∂P) := by
      rw [integral_add (hA2.integrable_sq.const_mul 2) (hS2.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * (2 * (T : ℝ) * (Cb : ℝ) ^ 2 * F) + 2 * ((m : ℝ) ^ 2 * (2 * (Cσ : ℝ) ^ 2 * F)) := by
      linarith only [hAe', hSe]
    _ = _ := by dsimp only [F]; ring
/-- The explicit common exponential rate controls both growth and differences.
The driver count enters quadratically; no driver orthogonality is used. -/
noncomputable def finiteDriverPicardRate (n m : ℕ) (Cb Cσ Lb Lσ : ℝ≥0) (T : ℝ≥0) : ℝ :=
  1 + max (16 * n * ((T : ℝ) * (Cb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2))
    (8 * n * ((T : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Lσ : ℝ) ^ 2))

lemma finiteDriverPicardRate_pos (n m : ℕ) (Cb Cσ Lb Lσ : ℝ≥0) (T : ℝ≥0) :
    0 < finiteDriverPicardRate n m Cb Cσ Lb Lσ T := by
  unfold finiteDriverPicardRate
  have : 0 ≤ 16 * (n : ℝ) * ((T : ℝ) * (Cb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2) := by positivity
  linarith only [le_max_left
    (16 * (n : ℝ) * ((T : ℝ) * (Cb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2))
    (8 * (n : ℝ) * ((T : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Lσ : ℝ) ^ 2)), this]

lemma finiteDriverPicardRate_growth (n m : ℕ) (Cb Cσ Lb Lσ : ℝ≥0) (T : ℝ≥0) :
    16 * n * ((T : ℝ) * (Cb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2) ≤
      finiteDriverPicardRate n m Cb Cσ Lb Lσ T := by
  exact (le_max_left _ _).trans (by unfold finiteDriverPicardRate; linarith)

lemma finiteDriverPicardRate_small (n m : ℕ) (Cb Cσ Lb Lσ : ℝ≥0) (T : ℝ≥0) :
    2 * n * ((T : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Lσ : ℝ) ^ 2) /
      finiteDriverPicardRate n m Cb Cσ Lb Lσ T ≤ 1 / 4 := by
  apply (div_le_iff₀ (finiteDriverPicardRate_pos n m Cb Cσ Lb Lσ T)).mpr
  have hh := le_max_right
    (16 * (n : ℝ) * ((T : ℝ) * (Cb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2))
    (8 * (n : ℝ) * ((T : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Lσ : ℝ) ^ 2))
  unfold finiteDriverPicardRate
  nlinarith only [hh]

lemma exponential_profile_quarter_step (C ρ A : ℝ) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hA : 0 ≤ A) (hsmall : C / ρ ≤ 1 / 4) (k : ℕ) (t : ℝ≥0) :
    C * (∫ r in Ioc (0 : ℝ) (t : ℝ),
      A * Real.exp (ρ * (r.toNNReal : ℝ)) * (1 / 4 : ℝ) ^ k) ≤
        A * Real.exp (ρ * t) * (1 / 4 : ℝ) ^ (k + 1) := by
  let D := A * (1 / 4 : ℝ) ^ k
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hi : (∫ r in Ioc (0 : ℝ) (t : ℝ),
      A * Real.exp (ρ * (r.toNNReal : ℝ)) * (1 / 4 : ℝ) ^ k) =
      D * ((Real.exp (ρ * t) - 1) / ρ) := by
    calc
      _ = ∫ r in Ioc (0 : ℝ) (t : ℝ), D * Real.exp (ρ * r) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.coe_toNNReal r (le_of_lt hr.1)]
        dsimp only [D]; ring
      _ = _ := by rw [integral_const_mul, integral_exponential_profile ρ hρ t]
  rw [hi]
  calc
    _ ≤ C * (D * Real.exp (ρ * t) / ρ) := by
      apply mul_le_mul_of_nonneg_left _ hC
      have : D * (Real.exp (ρ * t) - 1) ≤ D * Real.exp (ρ * t) := by linarith only [hD]
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right this hρ.le
    _ = (C / ρ) * (D * Real.exp (ρ * t)) := by ring
    _ ≤ (1 / 4 : ℝ) * (D * Real.exp (ρ * t)) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by dsimp only [D]; rw [pow_succ]; ring

lemma finite_driver_exponential_profile_step (n m : ℕ) (Cb Cσ Lb Lσ : ℝ≥0) (T : ℝ≥0)
    (A : ℝ) (hA : 0 ≤ A) (k : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
    let ρ := finiteDriverPicardRate n m Cb Cσ Lb Lσ T
    2 * n * ((t : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Lσ : ℝ) ^ 2) *
      (∫ r in Ioc (0 : ℝ) (t : ℝ), A * Real.exp (ρ * (r.toNNReal : ℝ)) * (1 / 4 : ℝ) ^ k) ≤
        A * Real.exp (ρ * t) * (1 / 4 : ℝ) ^ (k + 1) := by
  dsimp only
  have hi : 0 ≤ ∫ r in Ioc (0 : ℝ) (t : ℝ),
      A * Real.exp (finiteDriverPicardRate n m Cb Cσ Lb Lσ T * (r.toNNReal : ℝ)) * (1 / 4 : ℝ) ^ k :=
    integral_nonneg fun _ => by positivity
  apply le_trans (mul_le_mul_of_nonneg_right (show
    2 * (n : ℝ) * ((t : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Lσ : ℝ) ^ 2) ≤
    2 * (n : ℝ) * ((T : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Lσ : ℝ) ^ 2) by gcongr) hi)
  exact exponential_profile_quarter_step _ _ _ (by positivity)
    (finiteDriverPicardRate_pos n m Cb Cσ Lb Lσ T) hA
    (finiteDriverPicardRate_small n m Cb Cσ Lb Lσ T) k t

lemma exponential_moment_barrier (J C ρ A : ℝ) (hJ : J ≤ A) (hC : 0 ≤ C)
    (hρ : 0 < ρ) (hA : 1 ≤ A) (hrate : 2 * C ≤ ρ) (t : ℝ≥0) :
    J + C * (∫ r in Ioc (0 : ℝ) (t : ℝ), (1 + A * Real.exp (ρ * (r.toNNReal : ℝ)))) ≤
      A * Real.exp (ρ * t) := by
  have hAt : 0 ≤ A := by linarith
  have he : 0 ≤ Real.exp (ρ * t) - 1 := by
    have := Real.one_le_exp (show 0 ≤ ρ * t by positivity)
    linarith
  have ht : (t : ℝ) ≤ (Real.exp (ρ * t) - 1) / ρ := by
    apply (le_div_iff₀ hρ).mpr
    nlinarith only [Real.add_one_le_exp (ρ * t)]
  have hi : (∫ r in Ioc (0 : ℝ) (t : ℝ), (1 + A * Real.exp (ρ * (r.toNNReal : ℝ)))) =
      (t : ℝ) + A * ((Real.exp (ρ * t) - 1) / ρ) := by
    calc
      _ = ∫ r in Ioc (0 : ℝ) (t : ℝ), (1 + A * Real.exp (ρ * r)) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.coe_toNNReal r (le_of_lt hr.1)]
      _ = _ := by
        have hiA : IntegrableOn (fun r : ℝ => A * Real.exp (ρ * r)) (Ioc 0 (t : ℝ)) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
            ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).intervalIntegrable 0 t)
        rw [integral_add (integrable_const _) hiA, integral_const_mul,
          integral_exponential_profile ρ hρ t]
        simp [Real.volume_real_Ioc_of_le t.coe_nonneg]
  have hd : 0 ≤ (Real.exp (ρ * t) - 1) / ρ := div_nonneg he hρ.le
  have htw : (t : ℝ) + A * ((Real.exp (ρ * t) - 1) / ρ) ≤
      2 * A * ((Real.exp (ρ * t) - 1) / ρ) := by nlinarith only [ht, mul_nonneg (sub_nonneg.mpr hA) hd]
  have hc : 2 * C * ((Real.exp (ρ * t) - 1) / ρ) ≤ Real.exp (ρ * t) - 1 := by
    calc
      _ ≤ ρ * ((Real.exp (ρ * t) - 1) / ρ) := mul_le_mul_of_nonneg_right hrate hd
      _ = _ := by field_simp
  rw [hi]
  calc
    _ ≤ A + C * (2 * A * ((Real.exp (ρ * t) - 1) / ρ)) :=
      add_le_add hJ (mul_le_mul_of_nonneg_left htw hC)
    _ ≤ A + A * (Real.exp (ρ * t) - 1) := by nlinarith only [mul_le_mul_of_nonneg_left hc hAt]
    _ = _ := by ring
/-- Deterministic closure of the actual step energy estimate into a uniform
full-state exponential moment. The premise is a quantitative energy estimate,
not an SDE construction or a uniqueness assumption. -/
lemma norm_exponential_moment_preserved
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (n m : ℕ)
    (Cb Cσ Lb Lσ : ℝ≥0) (T t : ℝ≥0) (ht : t ≤ T)
    (ξ Y : Ω → Fin n → ℝ) (hξ2 : MemLp ξ 2 P) (hY2 : MemLp Y 2 P)
    (A : ℝ) (hA : 1 ≤ A) (hinit : 2 * (∑ i : Fin n, ∫ ω, ξ ω i ^ 2 ∂P) ≤ A)
    (hcenter : ∀ i, (∫ ω, (Y ω i - ξ ω i) ^ 2 ∂P) ≤
      4 * ((t : ℝ) * (Cb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2) *
      ∫ r in Ioc (0 : ℝ) (t : ℝ), (1 + A * Real.exp
        (finiteDriverPicardRate n m Cb Cσ Lb Lσ T * (r.toNNReal : ℝ)))) :
    (∫ ω, ‖Y ω‖ ^ 2 ∂P) ≤ A * Real.exp (finiteDriverPicardRate n m Cb Cσ Lb Lσ T * t) := by
  apply (norm_moment_le_of_centered_cap n ξ Y hξ2 hY2 _ hcenter).trans
  convert exponential_moment_barrier _
    (8 * n * ((t : ℝ) * (Cb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2))
    (finiteDriverPicardRate n m Cb Cσ Lb Lσ T) A hinit (by positivity)
    (finiteDriverPicardRate_pos n m Cb Cσ Lb Lσ T) hA
    (le_trans (by
      calc
        2 * (8 * (n : ℝ) * ((t : ℝ) * (Cb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2)) =
          16 * n * ((t : ℝ) * (Cb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2) := by ring
        _ ≤ 16 * n * ((T : ℝ) * (Cb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2) := by gcongr)
      (finiteDriverPicardRate_growth n m Cb Cσ Lb Lσ T)) t using 1; ring

end MatrixBougerol.L2PicardMomentProfile
