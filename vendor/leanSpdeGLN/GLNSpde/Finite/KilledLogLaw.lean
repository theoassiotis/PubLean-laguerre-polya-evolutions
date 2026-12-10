module

public import GLNSpde.Finite.KilledLogMarkov
public import InterlacingDiffusions.Stochastic.FullMeasureTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector

/-! Actual independent logarithmic Brownian motion and its collision-killed
terminal law in Proposition 2.1. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

namespace GLNSpde

/-- The actual independent logarithmic coordinates before collision killing. -/
def independentLogBrownian {n : ℕ} {Ω : Type*} (θ : ℝ) (x : Fin n → ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  x i + glLogDrift θ n * t + B i t ω

section BrownianInputs

variable {n : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {B : Fin n → ℝ≥0 → Ω → ℝ}
  (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hPaths : iIndepFun (fun i ω t => B i t ω) P)
  (hVector : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)

include hBa in
theorem independentLogBrownian_adapted (θ : ℝ) (x : Fin n → ℝ) :
    StronglyAdapted ℱ (independentLogBrownian θ x B) := by
  intro t
  letI : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (hBa i t).measurable.const_add _).stronglyMeasurable

include hB in
theorem independentLogBrownian_hasLaw (θ : ℝ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ≥0) :
    HasLaw (fun ω => independentLogBrownian θ x B t ω i) (glLogGaussianLaw θ n t (x i)) P := by
  have h := gaussianReal_const_add ((hB i).toIsPreBrownianReal.hasLaw_eval t)
    (x i + glLogDrift θ n * t)
  simpa only [independentLogBrownian, glLogGaussianLaw, zero_add] using h

include hPaths in
theorem independentLogBrownian_independent (θ : ℝ) (x : Fin n → ℝ) (t : ℝ≥0) :
    iIndepFun (fun i ω => independentLogBrownian θ x B t ω i) P :=
  hPaths.comp (fun i w => x i + glLogDrift θ n * t + w t)
    (fun _ => measurable_const.add (measurable_pi_apply t))

include hB in
theorem independentLogBrownian_initial (θ : ℝ) (x : Fin n → ℝ) :
    ∀ᵐ ω ∂P, independentLogBrownian θ x B 0 ω = x := by
  filter_upwards [ae_all_iff.mpr (fun i => (hB i).toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω hω
  funext i
  simp [independentLogBrownian, hω i]

include hB hBa hPaths in
theorem logBrownianIncrement_map (θ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    P.map (fun ω i => glLogDrift θ n * ((t - s : ℝ≥0) : ℝ) + (B i t ω - B i s ω)) =
      Measure.pi (fun _ : Fin n => glLogGaussianLaw θ n (t - s) 0) := by
  have hind := hPaths.comp
    (fun _ (w : ℝ≥0 → ℝ) => glLogDrift θ n * ((t - s : ℝ≥0) : ℝ) + (w t - w s))
    (fun _ => measurable_const.add ((measurable_pi_apply t).sub (measurable_pi_apply s)))
  calc
    _ = Measure.pi (fun i => P.map (fun ω => glLogDrift θ n * ((t-s : ℝ≥0) : ℝ) + (B i t ω - B i s ω))) :=
      hind.map_fun_eq_pi_map (fun i => (measurable_const.add (((hBa i t).mono (ℱ.le t)).measurable.sub
        ((hBa i s).mono (ℱ.le s)).measurable)).aemeasurable)
    _ = _ := by
      congr 1
      funext i
      have hvar : nndist (t : ℝ) (s : ℝ) = t - s := by
        ext
        simp only [coe_nndist, Real.dist_eq, NNReal.coe_sub hst]
        exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst))
      have h := gaussianReal_const_add ((hB i).toIsPreBrownianReal.hasLaw_sub t s)
        (glLogDrift θ n * ((t - s : ℝ≥0) : ℝ))
      change HasLaw _ (gaussianReal _ (nndist (t : ℝ) (s : ℝ))) P at h
      rw [hvar] at h
      simpa [glLogGaussianLaw] using h.map_eq

private theorem gaussian_increment_translate_pi (θ : ℝ) (t : ℝ≥0) (z : Fin n → ℝ) :
    (Measure.pi (fun _ : Fin n => glLogGaussianLaw θ n t 0)).map (fun w => z + w) =
      Measure.pi (fun i => glLogGaussianLaw θ n t (z i)) := by
  have h (i : Fin n) : Measurable (fun w : ℝ => z i + w) := measurable_const.add measurable_id
  change (Measure.pi (fun _ : Fin n => glLogGaussianLaw θ n t 0)).map (fun w i => z i + w i) = _
  rw [Measure.pi_map_pi (fun i => (h i).aemeasurable)]
  congr 1
  funext i
  rw [glLogGaussianLaw, gaussianReal_map_const_add]
  congr 1
  simp only [zero_add]
  ring

include hB hBa hPaths hVector in
theorem independentLogBrownian_markov (θ : ℝ) (x : Fin n → ℝ) (T : ℝ≥0)
    (F : (Fin n → ℝ) → ℝ) (hF : Continuous F) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C)
    (s : ℝ≥0) (hs : s ≤ T) :
    P[fun ω => F (independentLogBrownian θ x B T ω) | ℱ s] =ᵐ[P]
      fun ω => independentTransitionAction (glLogGaussianLaw θ n) (T - s) F
        (independentLogBrownian θ x B s ω) := by
  let X := independentLogBrownian θ x B
  let W (ω : Ω) (i : Fin n) :=
    glLogDrift θ n * ((T - s : ℝ≥0) : ℝ) + (B i T ω - B i s ω)
  have hWm : Measurable W := Measurable.of_eval fun i =>
    (measurable_const.add (((hBa i T).mono (ℱ.le T)).measurable.sub
      ((hBa i s).mono (ℱ.le s)).measurable))
  have hWa : Indep (MeasurableSpace.comap W inferInstance) (ℱ s) P := by
    apply indep_of_indep_of_le_left (hVector s T hs)
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun w : Fin n → ℝ => fun i => glLogDrift θ n * ((T-s : ℝ≥0) : ℝ) + w i)
      (Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i)) rfl
  have h := condExp_add_of_indep (ℱ.le s)
    ((independentLogBrownian_adapted hBa θ x s).measurable) hWm hWa F hF C hC
  have he : (fun ω => F (X s ω + W ω)) = fun ω => F (X T ω) := by
    funext ω
    congr 1
    funext i
    dsimp [X, W, independentLogBrownian]
    rw [NNReal.coe_sub hs]
    ring
  have hq (z : Fin n → ℝ) :
      (∫ w, F (z + w) ∂P.map W) =
        independentTransitionAction (glLogGaussianLaw θ n) (T-s) F z := by
    rw [logBrownianIncrement_map hB hBa hPaths θ hs, independentTransitionAction,
      ← gaussian_increment_translate_pi θ (T-s) z]
    exact (integral_map (μ := Measure.pi (fun _ : Fin n => glLogGaussianLaw θ n (T-s) 0))
      (φ := fun w : Fin n → ℝ => z+w) (f := F) (measurable_const.add measurable_id).aemeasurable
      hF.measurable.aestronglyMeasurable).symm
  change P[fun ω => F (X s ω + W ω) | ℱ s] =ᵐ[P] _ at h
  rw [he] at h
  simpa only [hq] using h

include hB hBa hPaths hVector in
/-- The actual collision-killed chamber law equals the determinant of
the scalar lognormal-Jacobian Gaussian densities at every positive time. -/
theorem independentLogBrownian_killed_chamberLaw (θ : ℝ) (x : Fin n → ℝ) (hx : StrictMono x)
    (hcont : ∀ i ω, Continuous (fun t => B i t ω)) {T : ℝ≥0} (hT : T ≠ 0) :
    collisionKilledChamberLaw P (independentLogBrownian θ x B) T =
      (chamberReferenceMeasure (n := n) volume).withDensity
        (fun y => ENNReal.ofReal (determinantKernel (glLogGaussian θ n T) x y)) := by
  apply (killed_chamber_law_identification_of_markov P ℱ (independentLogBrownian θ x B)
    (independentLogBrownian_adapted hBa θ x) (fun ω => continuous_pi fun i =>
      (continuous_const.add (continuous_const.mul NNReal.continuous_coe)).add (hcont i ω))
    (glLogGaussianLaw θ n) T (glLogGaussianLaw_zero θ n) x hx
    (independentLogBrownian_initial hB θ x) (independentLogBrownian_independent hPaths θ x T)
    (fun i => (independentLogBrownian_hasLaw hB θ x i T).map_eq) volume
    (glLogGaussian θ n T) (fun _ => by unfold glLogGaussian; fun_prop)
    (fun _ _ => gaussianPDFReal_nonneg _ _ _) (fun i => glLogGaussianLaw_density θ n hT (x i))
    (continuous_alternatingAction_glLogGaussianLaw θ n) ?_).2
  intro f s hs
  have hc := continuous_chamberAlternatingExtension_of_support (chamberCompactExtension f)
    (continuous_chamberCompactExtension f) (support_chamberCompactExtension f)
  have hcs := hasCompactSupport_chamberAlternatingExtension_of_support (chamberCompactExtension f)
    (hasCompactSupport_chamberCompactExtension f) (support_chamberCompactExtension f)
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hc
  exact independentLogBrownian_markov hB hBa hPaths hVector θ x T _ hc C hC s hs

end BrownianInputs

end GLNSpde
