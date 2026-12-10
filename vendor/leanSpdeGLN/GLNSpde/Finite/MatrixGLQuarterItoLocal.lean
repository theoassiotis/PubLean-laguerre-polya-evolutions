module

public import GLNSpde.Finite.MatrixGLQuarterIto
public import MatrixBougerol.ContinuousLocalItoLocality

/-! No amplitude bound is needed for quarter-time transport of the actual
continuous local Itô integral. Compact path bounds and proved prefix locality
reduce the statement to the actual bounded left-sum transport. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal MatrixBougerol.ContinuousLocalItoLocality
namespace GLNSpde
open Draft
set_option backward.isDefEq.respectTransparency false

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsBrownianReal B P) (F : Filtration Time mΩ)
    (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) P)
    (K : Time → Ω → ℝ) (hKa : StronglyAdapted F K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))

/-- Exact canonical local Itô transport under source quarter time, on one
probability-one event for every time and with no global moment or bound premise. -/
theorem matrixQuarterIto_eq : ∀ᵐ ω ∂P, ∀ T,
    matrixQuarterIto hB F hBa hind K hKa hKc T ω =
      2*continuousLocalIto hB F hBa hind K hKa hKc (T/4) ω := by
  let Kn := fun (n : ℕ) t ω => realAmplitudeClip n (K t ω)
  have hna (n : ℕ) : StronglyAdapted F (Kn n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa t)
  have hnc (n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n t ω) :=
    hKc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hnb (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, ‖Kn n t ω‖ ≤ ((n:ℝ≥0):ℝ) :=
    Filter.Eventually.of_forall fun ω t => realAmplitudeClip_bound n (K t ω)
  have he (n : ℕ) := matrixQuarterIto_eq_of_bounded hB F hBa hind (Kn n) (hna n) (hnc n) n (hnb n)
  have ho (n : ℕ) := continuousLocalIto_prefix_locality hB F hBa hind K (Kn n)
    hKa (hna n) hKc (hnc n)
  have hq (n : ℕ) := continuousLocalIto_prefix_locality (matrix_quarter_brownian hB)
    (matrixQuarterFiltration F) (matrix_quarter_adapted F B hBa)
    (fun s t hst => matrix_quarter_increment_indep F B hind hst)
    (fun t ω => K (t/4) ω) (fun t ω => Kn n (t/4) ω)
    (fun t => hKa (t/4)) (fun t => hna n (t/4))
    (hKc.mono fun _ h => h.comp (continuous_id.div_const 4))
    ((hnc n).mono fun _ h => h.comp (continuous_id.div_const 4))
  filter_upwards [hKc,ae_all_iff.mpr he,ae_all_iff.mpr ho,ae_all_iff.mpr hq] with ω hc he ho hq
  intro T
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0:Time) (T/4))).exists_bound_of_continuousOn hc.continuousOn
  let n : ℕ := ⌈D⌉₊
  have hb (s : Time) (hs : s ≤ T/4) : ‖K s ω‖ ≤ (n:ℝ) :=
    (hD s ⟨bot_le,hs⟩).trans (Nat.le_ceil D)
  have heq (s : Time) (hs : s ≤ T/4) : K s ω = Kn n s ω :=
    (realAmplitudeClip_eq_of_bound n _ (hb s hs)).symm
  have hQ := hq n T (fun s hs => heq (s/4) (by gcongr)) T le_rfl
  have hO := ho n (T/4) heq (T/4) le_rfl
  change matrixQuarterIto hB F hBa hind K hKa hKc T ω =
    matrixQuarterIto hB F hBa hind (Kn n) (hna n) (hnc n) T ω at hQ
  rw [hQ,he n T,hO]

end GLNSpde
