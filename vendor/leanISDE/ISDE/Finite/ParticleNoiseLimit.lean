import LaguerreEvolution.Internal.DominatedItoTerminalLimit
import LaguerreEvolution.Internal.ItoTimeShiftBounded
import LaguerreEvolution.Internal.ContinuousFiniteEnergyAdaptedInput
import MatrixBougerol.FiniteDriverDifferenceEnergy

/-! The actual canonical local Itô noise respects almost-sure locally
uniform convergence on one Brownian basis, at each fixed terminal time. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open LaguerreGeneral.Internal.ItoTimeShift (continuousLocalIto_eq_bounded_terminal)
open MatrixBougerol.ContinuousLocalItoLocality (continuousLocalIto_prefix_locality)
open MatrixBougerol.FiniteDriverDifferenceEnergy (continuousLocalIto_sub)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1200000 in
/-- Fixed-time convergence in measure of canonical Itô integrals with
the same driver and almost-sure locally uniform integrand convergence. -/
theorem continuousLocalIto_tendstoInMeasure_of_ae_locallyUniform
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun w => B t w - B s w) inferInstance) (ℱ s) P)
    (K : ℕ → ℝ≥0 → Ω → ℝ) (L : ℝ≥0 → Ω → ℝ)
    (hKa : ∀ n, StronglyAdapted ℱ (K n)) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ n, ∀ᵐ w ∂P, Continuous (fun t => K n t w))
    (hLc : ∀ᵐ w ∂P, Continuous (fun t => L t w))
    (hlim : ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      TendstoUniformlyOn (fun n t => K n t w) (fun t => L t w) atTop (Icc 0 T))
    (T : ℝ≥0) :
    TendstoInMeasure P (fun n => continuousLocalIto hB ℱ hBa hind (K n) (hKa n) (hKc n) T)
      atTop (continuousLocalIto hB ℱ hBa hind L hLa hLc T) := by
  let D (n : ℕ) (t : ℝ≥0) (w : Ω) := K n t w - L t w
  let C (n : ℕ) (t : ℝ≥0) (w : Ω) := realAmplitudeClip 1 (D n t w)
  have hDa (n : ℕ) : StronglyAdapted ℱ (D n) := fun t => (hKa n t).sub (hLa t)
  have hDc (n : ℕ) : ∀ᵐ w ∂P, Continuous (fun t => D n t w) :=
    ((hKc n).and hLc).mono fun _ h => h.1.sub h.2
  have hCa (n : ℕ) : StronglyAdapted ℱ (C n) := fun t =>
    (realAmplitudeClip_continuous 1).comp_stronglyMeasurable (hDa n t)
  have hCc (n : ℕ) : ∀ᵐ w ∂P, Continuous (fun t => C n t w) :=
    (hDc n).mono fun _ h => (realAmplitudeClip_continuous 1).comp h
  have hCb (n : ℕ) : ∀ᵐ w ∂P, ∀ t, ‖C n t w‖ ≤ ((1:ℝ≥0):ℝ) :=
    Eventually.of_forall fun w t => by simpa only [Nat.cast_one, NNReal.coe_one] using realAmplitudeClip_bound 1 (D n t w)
  let H (n : ℕ) : predictableL2Closure ℱ P := clippedAdaptedInput ℱ (D n) (hDa n) (hDc n) T 1
  have hC₀ : ∀ᵐ w ∂P, ∀ t : ℝ≥0, Tendsto (fun n => C n t w) atTop (𝓝 0) := by
    filter_upwards [hlim] with w hw t
    have hd := (hw t).tendsto_at ⟨zero_le, le_rfl⟩
    have hd' : Tendsto (fun n => D n t w) atTop (𝓝 0) := by
      simpa only [D, sub_self] using hd.sub_const (L t w)
    have hclip0 : realAmplitudeClip 1 0 = 0 := realAmplitudeClip_eq_of_bound 1 0 (by norm_num)
    simpa only [C, Function.comp_def, hclip0] using (realAmplitudeClip_continuous 1).tendsto 0 |>.comp hd'
  have hZero : (((0 : predictableL2Closure ℱ P).val : Lp ℝ 2 (volume.prod P)) : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun _ _ => 0) T := by
    convert Lp.coeFn_zero ℝ 2 (volume.prod P) using 1
    funext z
    simp [horizonIntegrand]
  have hTerm := ito_terminal_dominated_tendstoInMeasure hB.toIsPreBrownianReal ℱ hBa hind
    C (fun _ _ => 0) 1 T H 0
    (fun n => clippedAdaptedInput_coeFn ℱ (D n) (hDa n) (hDc n) T 1) hZero hCb hC₀
  let I (n : ℕ) := continuousLocalIto hB ℱ hBa hind (C n) (hCa n) (hCc n) T
  have hi : TendstoInMeasure P I atTop (fun _ => 0) := by
    apply hTerm.congr
    · intro n
      exact (continuousLocalIto_eq_bounded_terminal hB ℱ hBa hind (C n)
        (hCa n) (hCc n) 1 (hCb n) T).symm
    · rw [map_zero]
      exact Lp.coeFn_zero ℝ 2 P
  let J (n : ℕ) := continuousLocalIto hB ℱ hBa hind (D n) (hDa n) (hDc n) T
  have hJm (n : ℕ) : AEStronglyMeasurable (J n) P :=
    (((continuousLocalIto_spec hB ℱ hBa hind (D n) (hDa n) (hDc n)).1 T).mono (ℱ.le T)).aestronglyMeasurable
  have hEq : ∀ᵐ w ∂P, (fun n => J n w) =ᶠ[atTop] fun n => I n w := by
    have hLoc (n : ℕ) := continuousLocalIto_prefix_locality hB ℱ hBa hind (D n) (C n)
      (hDa n) (hCa n) (hDc n) (hCc n)
    filter_upwards [hlim, ae_all_iff.mpr hLoc] with w hw hloc
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hw T) 1 one_pos] with n hn
    apply hloc n T _ T le_rfl
    intro t ht
    have hd : ‖D n t w‖ < (1:ℝ) := by
      simpa only [D, dist_comm, dist_eq_norm] using hn t ⟨zero_le,ht⟩
    exact (realAmplitudeClip_eq_of_bound 1 _ (by simpa only [Nat.cast_one] using hd.le)).symm
  have hj : TendstoInMeasure P J atTop (fun _ => 0) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff hJm).mpr
    intro ns hns
    obtain ⟨ns',hns',hconv⟩ := (hi.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ns',hns',?_⟩
    filter_upwards [hconv,hEq] with w hconvw heqw
    exact hconvw.congr' (heqw.comp_tendsto (hns.tendsto_atTop.comp hns'.tendsto_atTop)).symm
  have hrel (n : ℕ) : J n =ᵐ[P] (fun w =>
      continuousLocalIto hB ℱ hBa hind (K n) (hKa n) (hKc n) T w -
        continuousLocalIto hB ℱ hBa hind L hLa hLc T w) :=
    (continuousLocalIto_sub hB ℱ hBa hind (K n) L (hKa n) hLa (hKc n) hLc).mono fun _ h => h T
  have hConv := (hj.congr_left hrel)
  rw [tendstoInMeasure_iff_norm] at hConv ⊢
  simpa only [sub_zero] using hConv

end ISDE.Finite
