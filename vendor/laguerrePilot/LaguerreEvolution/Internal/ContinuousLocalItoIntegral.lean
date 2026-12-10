module

public import LaguerreEvolution.Internal.BoundedItoPrefixLocality
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Tactic

/-! Actual local continuous integrals from compatible amplitude-clipped bounded
integrals. No deterministic global/local bound on the original integrand is assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

def realAmplitudeClip (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)

lemma realAmplitudeClip_continuous (n : ℕ) : Continuous (realAmplitudeClip n) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma realAmplitudeClip_bound (n : ℕ) (x : ℝ) : ‖realAmplitudeClip n x‖ ≤ (n : ℝ) := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩

lemma realAmplitudeClip_eq_of_bound (n : ℕ) (x : ℝ) (hx : ‖x‖ ≤ (n : ℝ)) :
    realAmplitudeClip n x = x := by
  rw [Real.norm_eq_abs, abs_le] at hx
  simp only [realAmplitudeClip, min_eq_right hx.2, max_eq_right hx.1]

set_option backward.isDefEq.respectTransparency false in
lemma exists_continuous_local_ito {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∃ M : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ M ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧
        ∃ I : ℕ → ℝ≥0 → Ω → ℝ,
          (∀ n, StronglyAdapted ℱ (I n) ∧ Martingale (I n) ℱ P ∧
            (∀ᵐ ω ∂P, Continuous (fun t => I n t ω)) ∧ (∀ t, MemLp (I n t) 2 P) ∧
              ∀ T, ∃ H : predictableL2Closure ℱ P,
                (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
                  horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T ∧
                    I n T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
          ∀ᵐ ω ∂P, ∀ T (n : ℕ), (∀ s ≤ T, ‖K s ω‖ ≤ (n : ℝ)) →
            ∀ t ≤ T, M t ω = I n t ω := by
  let Kn := fun n t ω => realAmplitudeClip n (K t ω)
  have hna (n) : StronglyAdapted ℱ (Kn n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa t)
  have hnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n t ω) :=
    hKc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hnb (n) : ∀ᵐ ω ∂P, ∀ t, ‖Kn n t ω‖ ≤ ((n : ℝ≥0) : ℝ) := by
    exact Filter.Eventually.of_forall fun ω t => realAmplitudeClip_bound n (K t ω)
  have hex (n) := exists_global_bounded_ito_terminal hB ℱ hBa hind (Kn n) (hna n) (hnc n) n (hnb n)
  choose I hIa hIm hIc hI2 hIH using hex
  let M := fun t ω => limUnder atTop (fun n => I n t ω)
  have hMa : StronglyAdapted ℱ M := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact StronglyMeasurable.limUnder (fun n => hIa n t)
  have hloc (n m : ℕ) := bounded_ito_versions_prefix_locality_continuous hB.toIsPreBrownianReal ℱ hBa hind
    (Kn n) (Kn m) (hna n) (hna m) (hnc n) (hnc m) n m (hnb n) (hnb m)
    (I n) (I m) (hIc n) (hIc m) (hIH n) (hIH m)
  have hlocal := ae_all_iff.mpr (fun n : ℕ => ae_all_iff.mpr (fun m : ℕ => hloc n m))
  have hchar : ∀ᵐ ω ∂P, ∀ T (n : ℕ), (∀ s ≤ T, ‖K s ω‖ ≤ (n : ℝ)) →
      ∀ t ≤ T, M t ω = I n t ω := by
    filter_upwards [hlocal] with ω hω
    intro T n hb t ht
    have hevent : (fun m : ℕ => I m t ω) =ᶠ[atTop] (fun _ => I n t ω) := by
      filter_upwards [eventually_ge_atTop n] with m hnm
      symm
      apply hω n m T _ t ht
      intro s hs
      have hb' : ‖K s ω‖ ≤ (m : ℝ) := (hb s hs).trans (by exact_mod_cast hnm)
      exact (realAmplitudeClip_eq_of_bound n _ (hb s hs)).trans
        (realAmplitudeClip_eq_of_bound m _ hb').symm
    exact (tendsto_const_nhds.congr' hevent.symm).limUnder_eq
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
    filter_upwards [hchar, hKc, ae_all_iff.mpr hIc] with ω hω hKω hIω
    apply continuous_iff_continuousAt.mpr
    intro t
    let T : ℝ≥0 := t + 1
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hKω.continuousOn
    let n : ℕ := ⌈C⌉₊
    have hb (s : ℝ≥0) (hs : s ≤ T) : ‖K s ω‖ ≤ (n : ℝ) := (hC s ⟨bot_le, hs⟩).trans (Nat.le_ceil C)
    have htT : t < T := by dsimp only [T]; exact lt_add_one t
    have heq : (fun s => M s ω) =ᶠ[nhds t] (fun s => I n s ω) := by
      filter_upwards [eventually_lt_nhds htT] with s hs
      exact hω T n hb s hs.le
    exact (hIω n).continuousAt.congr_of_eventuallyEq heq
  exact ⟨M, hMa, hMc, I, fun n => ⟨hIa n, hIm n, hIc n, hI2 n, hIH n⟩, hchar⟩

set_option backward.isDefEq.respectTransparency false in
lemma continuous_local_ito_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (M N : ℝ≥0 → Ω → ℝ) (I J : ℕ → ℝ≥0 → Ω → ℝ)
    (hIc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => I n t ω))
    (hJc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => J n t ω))
    (hIH : ∀ n T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T ∧
          I n T =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hJH : ∀ n T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T ∧
          J n T =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hM : ∀ᵐ ω ∂P, ∀ T (n : ℕ), (∀ s ≤ T, ‖K s ω‖ ≤ (n : ℝ)) →
      ∀ t ≤ T, M t ω = I n t ω)
    (hN : ∀ᵐ ω ∂P, ∀ T (n : ℕ), (∀ s ≤ T, ‖K s ω‖ ≤ (n : ℝ)) →
      ∀ t ≤ T, N t ω = J n t ω) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω := by
  have heq (n : ℕ) (t : ℝ≥0) : I n t =ᵐ[P] J n t := by
    obtain ⟨H, hH, hI⟩ := hIH n t
    obtain ⟨G, hG, hJ⟩ := hJH n t
    have he : H = G := Subtype.ext (Lp.ext (hH.trans hG.symm))
    rw [he] at hI
    exact hI.trans hJ.symm
  have hi (n : ℕ) := continuous_process_indistinguishable (I n) (J n) (hIc n) (hJc n) (heq n)
  filter_upwards [hKc, hM, hN, ae_all_iff.mpr hi] with ω hKω hMω hNω hIJω
  intro t
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_bound_of_continuousOn hKω.continuousOn
  let n : ℕ := ⌈C⌉₊
  have hb (s : ℝ≥0) (hs : s ≤ t) : ‖K s ω‖ ≤ (n : ℝ) :=
    (hC s ⟨bot_le, hs⟩).trans (Nat.le_ceil C)
  exact (hMω t n hb t le_rfl).trans ((hIJω n t).trans (hNω t n hb t le_rfl).symm)

end LaguerreGeneral.Internal
