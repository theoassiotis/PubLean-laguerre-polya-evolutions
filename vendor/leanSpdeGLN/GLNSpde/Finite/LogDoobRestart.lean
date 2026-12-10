module

public import GLNSpde.Finite.LogDoobPath
public import GLNSpde.Finite.KilledLogMarkov
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartDeterministic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Restart of the finite-horizon logarithmic Doob transform. The whole
raw future increment path is independent of the earlier filtration, so the
restart sees the actual collision event and not only the terminal row. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal

namespace GLNSpde

variable {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}

abbrev LogRowPath (n : ℕ) := C(ℝ≥0, Fin n → ℝ)

/-- Recenter an actual continuous path at a deterministic earlier time. -/
def glLogFuturePath {X : ℝ≥0 → Ω → Fin n → ℝ}
    (hc : ∀ ω, Continuous (fun s => X s ω)) (s : ℝ≥0) (ω : Ω) : LogRowPath n :=
  ⟨fun u => X (s + u) ω - X s ω, ((hc ω).comp (continuous_const.add continuous_id)).sub
    continuous_const⟩

theorem measurable_glLogFuturePath {X : ℝ≥0 → Ω → Fin n → ℝ}
    (hX : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous (fun s => X s ω)) (s : ℝ≥0) :
    Measurable (glLogFuturePath hc s) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => (hX (s + t)).sub (hX s)

theorem indep_glLogFuturePath {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → Fin n → ℝ}
    (ha : Adapted F X) (hc : ∀ ω, Continuous (fun s => X s ω))
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => X t ω - X s ω) inferInstance) (F s) P)
    (s : ℝ≥0) :
    Indep (MeasurableSpace.comap (glLogFuturePath hc s) inferInstance) (F s) P := by
  apply indep_of_indep_of_le_left
    (InterlacingDiffusions.Stochastic.brownianFuture_indep_const_of_adapted ha hind s)
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  apply iSup_le
  intro u
  rw [MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun p : ℝ≥0 → Fin n → ℝ => p u) (measurable_pi_apply u) rfl

/-- The row at time `u` of a restarted path with starting point `z`. -/
def glLogRestarted {n : ℕ} (z : Fin n → ℝ) (u : ℝ≥0) (p : LogRowPath n) : Fin n → ℝ :=
  z + p u

def glLogRestartedOnPair (u : ℝ≥0) (q : (Fin n → ℝ) × LogRowPath n) : Fin n → ℝ :=
  glLogRestarted q.1 u q.2

private theorem measurableSet_collisionEvent_restart (T : ℝ≥0) :
    MeasurableSet (collisionEvent (glLogRestartedOnPair (n := n)) T) := by
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace ((Fin n → ℝ) × LogRowPath n)) :=
    Filtration.const _ _ le_rfl
  apply measurableSet_collisionEvent F
  · intro u
    exact (measurable_fst.add ((ContinuousMap.measurable_eval u).comp
      measurable_snd)).stronglyMeasurable
  · intro q
    exact continuous_const.add q.2.continuous

def glLogRestartPayoff (θ : ℝ) (T : ℝ≥0)
    (f : (Fin n → ℝ) → ℝ≥0∞) (q : (Fin n → ℝ) × LogRowPath n) : ℝ≥0∞ :=
  ((collisionEvent (glLogRestartedOnPair (n := n)) T)ᶜ).indicator
    (fun q => glLogDoobWeight θ T q.1 (glLogRestartedOnPair T q) * f (glLogRestartedOnPair T q)) q

theorem measurable_glLogRestartPayoff (θ : ℝ) (T : ℝ≥0) {f : (Fin n → ℝ) → ℝ≥0∞}
    (hf : Measurable f) : Measurable (glLogRestartPayoff θ T f) := by
  apply Measurable.indicator _ (measurableSet_collisionEvent_restart T).compl
  have hR : Measurable (glLogRestartedOnPair (n := n) T) :=
    measurable_fst.add ((ContinuousMap.measurable_eval T).comp measurable_snd)
  exact (((measurable_const.mul (continuous_glLogVandermonde.measurable.comp hR)).div
    (continuous_glLogVandermonde.measurable.comp measurable_fst)).ennreal_ofReal).mul (hf.comp hR)

private theorem collisionEvent_decompose {X : ℝ≥0 → Ω → Fin n → ℝ}
    (hc : ∀ ω, Continuous (fun s => X s ω)) {s T : ℝ≥0} (hsT : s ≤ T) (ω : Ω) :
    ω ∈ collisionEvent X T ↔ ω ∈ collisionEvent X s ∨
      (X s ω, glLogFuturePath hc s ω) ∈ collisionEvent glLogRestartedOnPair (T - s) := by
  have he (v : ℝ≥0) :
      glLogRestartedOnPair v (X s ω, glLogFuturePath hc s ω) = X (s + v) ω := by
    change X s ω + (X (s + v) ω - X s ω) = X (s + v) ω
    rw [add_comm, sub_add_cancel]
  constructor
  · rintro ⟨v, hv, hbad⟩
    by_cases hvs : v ≤ s
    · exact Or.inl ⟨v, hvs, hbad⟩
    · have hsv : s ≤ v := le_of_not_ge hvs
      refine Or.inr ⟨v - s, tsub_le_tsub_right hv s, ?_⟩
      rwa [he, add_tsub_cancel_of_le hsv]
  · rintro (⟨v, hv, hbad⟩ | ⟨u, hu, hbad⟩)
    · exact ⟨v, hv.trans hsT, hbad⟩
    · refine ⟨s + u, (add_le_add_right hu s).trans_eq (add_tsub_cancel_of_le hsT), ?_⟩
      rwa [he] at hbad

private theorem glLogDoobWeight_factor (θ : ℝ) {s T : ℝ≥0} (hsT : s ≤ T)
    (x z y : Fin n → ℝ) (hx : StrictMono x) (hz : StrictMono z) :
    glLogDoobWeight θ T x y =
      glLogDoobWeight θ s x z * glLogDoobWeight θ (T - s) z y := by
  have hxv : 0 < glLogVandermonde x := vandermonde_pos (Real.exp_strictMono.comp hx)
  have hzv : 0 < glLogVandermonde z := vandermonde_pos (Real.exp_strictMono.comp hz)
  have hleft : 0 ≤ Real.exp (-glVandermondeRate θ n * s) *
      glLogVandermonde z / glLogVandermonde x := by positivity
  unfold glLogDoobWeight
  rw [← ENNReal.ofReal_mul hleft, div_mul_div_comm, ← mul_assoc,
    mul_assoc (Real.exp _) (glLogVandermonde z) (Real.exp _), mul_comm (glLogVandermonde z) (Real.exp _),
    ← mul_assoc, ← Real.exp_add]
  have htime : (s : ℝ) + ((T - s : ℝ≥0) : ℝ) = T := by
    exact_mod_cast add_tsub_cancel_of_le hsT
  have he : -glVandermondeRate θ n * s + -glVandermondeRate θ n * (T - s : ℝ≥0) =
      -glVandermondeRate θ n * T := by rw [← mul_add, htime]
  rw [he]
  congr 1
  field_simp [hxv.ne', hzv.ne']

/-- The exact unnormalized restart expectation on every earlier event.
It applies to all measurable nonnegative terminal tests. -/
theorem glLogDoobPathMeasure_restart (θ : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (ha : StronglyAdapted F X) (hc : ∀ ω, Continuous (fun u => X u ω))
    (x : StrictY n) (hinit : ∀ᵐ ω ∂P, X 0 ω = x.val)
    {s T : ℝ≥0} (hsT : s ≤ T)
    (hind : Indep (MeasurableSpace.comap (glLogFuturePath hc s) inferInstance) (F s) P)
    {A : Set Ω} (hA : MeasurableSet[F s] A)
    {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in A, f (X T ω) ∂glLogDoobPathMeasure θ P X T x) =
      ∫⁻ ω in A, (∫⁻ p, glLogRestartPayoff θ (T - s) f (X s ω, p)
        ∂P.map (glLogFuturePath hc s)) ∂glLogDoobPathMeasure θ P X s x := by
  let W := glLogFuturePath hc s
  let C := A ∩ (collisionEvent X s)ᶜ
  have hX (u : ℝ≥0) : Measurable (X u) := ((ha u).mono (F.le u)).measurable
  have hW : Measurable W := measurable_glLogFuturePath hX hc s
  have hS : MeasurableSet[F s] (collisionEvent X s) :=
    measurableSet_collisionEvent F X ha hc s
  have hAm : MeasurableSet A := F.le s _ hA
  have hC : MeasurableSet[F s] C := hA.inter hS.compl
  have hCm : MeasurableSet C := F.le s _ hC
  have hCP := map_pair_restrict_of_indep (F.le s) (ha s).measurable hW hind hC
  let G : (Fin n → ℝ) × LogRowPath n → ℝ≥0∞ := fun q =>
    glLogDoobWeight θ s x.val q.1 * glLogRestartPayoff θ (T - s) f q
  have hG : Measurable G :=
    ((measurable_glLogDoobWeight θ s x.val).comp measurable_fst).mul
      (measurable_glLogRestartPayoff θ (T - s) hf)
  have hJ : Measurable (fun z => ∫⁻ p, glLogRestartPayoff θ (T - s) f (z, p) ∂P.map W) :=
    (measurable_glLogRestartPayoff θ (T - s) hf).lintegral_prod_right'
  have hweight (u : ℝ≥0) : Measurable (fun ω => glLogDoobWeight θ u x.val (X u ω)) :=
    (measurable_glLogDoobWeight θ u x.val).comp (hX u)
  have hpre (u : ℝ≥0) (D : Ω → ℝ≥0∞) (hD : Measurable D) :
      (∫⁻ ω in A, D ω ∂glLogDoobPathMeasure θ P X u x) =
        ∫⁻ ω in A ∩ (collisionEvent X u)ᶜ, glLogDoobWeight θ u x.val (X u ω) * D ω ∂P := by
    rw [glLogDoobPathMeasure, restrict_withDensity hAm,
      lintegral_withDensity_eq_lintegral_mul _ (hweight u) hD,
      Measure.restrict_restrict hAm]
    rfl
  rw [hpre T (fun ω => f (X T ω)) (hf.comp (hX T)),
    hpre s (fun ω => ∫⁻ p, glLogRestartPayoff θ (T - s) f (X s ω, p) ∂P.map W)
      (hJ.comp (hX s))]
  calc
    _ = ∫⁻ ω in C, G (X s ω, W ω) ∂P := by
      have hset : A ∩ (collisionEvent X T)ᶜ = C ∩
          (fun ω => (X s ω, W ω)) ⁻¹' (collisionEvent glLogRestartedOnPair (T - s))ᶜ := by
        ext ω
        have h := collisionEvent_decompose hc hsT ω
        simp only [C, W, mem_inter_iff, mem_compl_iff, mem_preimage, h, not_or]
        tauto
      have hmS : MeasurableSet
          ((fun ω => (X s ω, W ω)) ⁻¹' (collisionEvent glLogRestartedOnPair (T - s))ᶜ) :=
        (measurableSet_collisionEvent_restart (T - s)).compl.preimage ((hX s).prodMk hW)
      rw [hset, inter_comm C, ← Measure.restrict_restrict hmS, ← lintegral_indicator hmS]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hinit, ae_restrict_mem hCm] with ω hω0 hωC
      have hz : StrictMono (X s ω) := strictMono_of_no_collision
        (fun u => X u ω) (hc ω) (hω0.symm ▸ x.property) s (fun u hu => by
          by_contra hbad
          exact hωC.2 ⟨u, hu, hbad⟩)
      have he : glLogRestartedOnPair (T - s) (X s ω, W ω) = X T ω := by
        change X s ω + (X (s + (T - s)) ω - X s ω) = X T ω
        rw [add_tsub_cancel_of_le hsT, add_comm, sub_add_cancel]
      by_cases hsurv : (X s ω, W ω) ∈ (collisionEvent glLogRestartedOnPair (T - s))ᶜ
      · have hsurv' : ω ∈ (fun ω => (X s ω, W ω)) ⁻¹'
            (collisionEvent glLogRestartedOnPair (T - s))ᶜ := hsurv
        rw [indicator_of_mem hsurv']
        change glLogDoobWeight θ T x.val (X T ω) * f (X T ω) =
          glLogDoobWeight θ s x.val (X s ω) * glLogRestartPayoff θ (T - s) f (X s ω, W ω)
        unfold glLogRestartPayoff
        rw [indicator_of_mem hsurv, he, glLogDoobWeight_factor θ hsT _ _ _ x.property hz, mul_assoc]
      · have hsurv' : ω ∉ (fun ω => (X s ω, W ω)) ⁻¹'
            (collisionEvent glLogRestartedOnPair (T - s))ᶜ := hsurv
        rw [indicator_of_notMem hsurv']
        change 0 = glLogDoobWeight θ s x.val (X s ω) *
          glLogRestartPayoff θ (T - s) f (X s ω, W ω)
        unfold glLogRestartPayoff
        rw [indicator_of_notMem hsurv, mul_zero]
    _ = ∫⁻ q, G q ∂((P.restrict C).map (X s)).prod (P.map W) := by
      rw [← hCP, lintegral_map hG ((hX s).prodMk hW)]
    _ = _ := by
      rw [lintegral_prod _ hG.aemeasurable]
      calc
        _ = ∫⁻ z, glLogDoobWeight θ s x.val z *
            (∫⁻ p, glLogRestartPayoff θ (T - s) f (z, p) ∂P.map W)
            ∂(P.restrict C).map (X s) := by
          apply lintegral_congr
          intro z
          have hz : Measurable (fun p : LogRowPath n => glLogRestartPayoff θ (T - s) f (z, p)) :=
            (measurable_glLogRestartPayoff θ (T - s) hf).comp
              (measurable_const.prodMk measurable_id)
          exact lintegral_const_mul (glLogDoobWeight θ s x.val z) hz
        _ = _ := lintegral_map ((measurable_glLogDoobWeight θ s x.val).mul hJ) (hX s)

end GLNSpde
