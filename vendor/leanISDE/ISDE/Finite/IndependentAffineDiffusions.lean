import ISDE.Finite.ScalarAffineFlow
import LaguerreEvolution.Internal.FiniteProductBrownianBasis
import Mathlib.MeasureTheory.Integral.Prod

/-! The independent scalar copies used in the killed determinant argument
of Proposition 3.7 of arXiv:2408.00717v2. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem measurable_affineDriver (D : SourceBrownianBasis 1 Ω P) (t : ℝ≥0) :
    Measurable (D.B 0 t) := ((D.adapted 0 t).mono (D.filtration.le t)).measurable

/-- Independent scalar affine diffusions on the literal product sample space. -/
noncomputable def independentAffineProcess (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {N : ℕ} (x : Fin N → ℝ) (t : ℝ≥0) (w : Fin N → Ω) (i : Fin N) : ℝ :=
  scalarAffineProcess b (x i) (D.B 0) t (w i)

/-- The joint natural filtration of all driving Brownian coordinates. -/
def independentAffineDriverFiltration (D : SourceBrownianBasis 1 Ω P) (N : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin N → Ω)) :=
  FiniteProductBrownianBasis.filtration N (D.B 0) (measurable_affineDriver D)

theorem independentAffineDriverFiltration_eq_comap (D : SourceBrownianBasis 1 Ω P) (N : ℕ) (s : ℝ≥0) :
    independentAffineDriverFiltration D N s = MeasurableSpace.comap
      (fun (w : Fin N → Ω) (r : Iic s) (i : Fin N) => D.B 0 r (w i)) inferInstance := by
  rw [independentAffineDriverFiltration, FiniteProductBrownianBasis.filtration,
    Filtration.natural_eq_comap]
  rfl

theorem measurable_independentAffineProcess_natural (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {N : ℕ} (x : Fin N → ℝ) (t : ℝ≥0) :
    Measurable[independentAffineDriverFiltration D N t] (independentAffineProcess D b x t) := by
  have hm (i : Fin N) : Measurable[independentAffineDriverFiltration D N t]
      (fun w => independentAffineProcess D b x t w i) :=
    (stronglyAdapted_scalarAffineProcess b (x i)
      (FiniteProductBrownianBasis.adapted N (measurable_affineDriver D) i) t).measurable
  let : MeasurableSpace (Fin N → Ω) := independentAffineDriverFiltration D N t
  exact Measurable.of_eval hm

theorem measurable_independentAffineProcess (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {N : ℕ} (x : Fin N → ℝ) (t : ℝ≥0) : Measurable (independentAffineProcess D b x t) :=
  (measurable_independentAffineProcess_natural D b x t).mono
    ((independentAffineDriverFiltration D N).le t) le_rfl

variable [IsProbabilityMeasure P]

theorem ae_continuous_affineDrivers (D : SourceBrownianBasis 1 Ω P) (N : ℕ) :
    ∀ᵐ w : Fin N → Ω ∂Measure.pi (fun _ => P), ∀ i : Fin N, Continuous (fun t => D.B 0 t (w i)) := by
  apply Filter.eventually_all.mpr
  intro i
  exact (measurePreserving_eval (fun _ : Fin N => P) i).quasiMeasurePreserving.ae (D.brownian 0).cont

/-- Every coordinate has a continuous trajectory on one common conull event. -/
theorem ae_continuous_independentAffineProcess (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {N : ℕ} (x : Fin N → ℝ) :
    ∀ᵐ w : Fin N → Ω ∂Measure.pi (fun _ => P), Continuous (fun t => independentAffineProcess D b x t w) := by
  filter_upwards [ae_continuous_affineDrivers D N] with w hw
  apply continuous_pi
  intro i
  have h (t : ℝ≥0) : independentAffineProcess D b x t w i =
      scalarAffineFlow b (fun r => D.B 0 r (w i)) (x i) t :=
    scalarAffineProcess_eq_flow b (x i) (D.B 0) t (w i) (hw i)
  simpa only [h] using continuous_scalarAffineFlow b (x i) (hw i)

/-- The one-time law is the product of the actual scalar transition kernels,
on the full real state space and from every real starting tuple. -/
theorem map_independentAffineProcess_eq_pi_transition (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {N : ℕ} (x : Fin N → ℝ) (t : ℝ≥0) :
    (Measure.pi (fun _ : Fin N => P)).map (independentAffineProcess D b x t) =
      Measure.pi (fun i => scalarAffineTransitionKernel D b t (x i)) := by
  let f (i : Fin N) := scalarAffineProcess b (x i) (D.B 0) t
  have hf (i : Fin N) : Measurable (f i) :=
    ((stronglyAdapted_scalarAffineProcess b (x i) (D.adapted 0) t).mono (D.filtration.le t)).measurable
  have (i : Fin N) : IsFiniteMeasure (P.map (f i)) := Measure.isFiniteMeasure_map P _
  change (Measure.pi (fun _ : Fin N => P)).map (fun w i => f i (w i)) = _
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  simp_rw [scalarAffineTransitionKernel_apply]
  rfl

omit [IsProbabilityMeasure P] in
theorem measurable_affineRawDriver (D : SourceBrownianBasis 1 Ω P) :
    Measurable (fun (ω : Ω) (r : ℝ≥0) => D.B 0 r ω) :=
  Measurable.of_eval (measurable_affineDriver D)

omit [IsProbabilityMeasure P] in
theorem measurable_affineFutureDriver (D : SourceBrownianBasis 1 Ω P) (s : ℝ≥0) :
    Measurable (fun (ω : Ω) (r : ℝ≥0) => D.B 0 (s + r) ω - D.B 0 s ω) :=
  Measurable.of_eval fun r => (measurable_affineDriver D (s + r)).sub (measurable_affineDriver D s)

/-- All the future increment paths are independent of the literal joint
driver history up to a deterministic time. -/
theorem indep_independentAffineFuture_history (D : SourceBrownianBasis 1 Ω P) (N : ℕ) (s : ℝ≥0) :
    Indep (MeasurableSpace.comap
      (fun (w : Fin N → Ω) (i : Fin N) (r : ℝ≥0) => D.B 0 (s + r) (w i) - D.B 0 s (w i)) inferInstance)
      (independentAffineDriverFiltration D N s) (Measure.pi fun _ : Fin N => P) := by
  have hPast : Measurable (fun (ω : Ω) (r : Iic s) => D.B 0 r ω) :=
    Measurable.of_eval fun r => measurable_affineDriver D r
  have h := FiniteProductBrownianBasis.indepFun_pi_vectors N (measurable_affineFutureDriver D s) hPast
    ((D.brownian 0).toIsPreBrownianReal.indepFun_shift s)
  rw [independentAffineDriverFiltration_eq_comap]
  exact h.comp (φ := id) (ψ := fun v : Fin N → Iic s → ℝ => fun r i => v i r)
    measurable_id (by fun_prop)

theorem map_independentAffineFuture_eq_raw (D : SourceBrownianBasis 1 Ω P) (N : ℕ) (s : ℝ≥0) :
    (Measure.pi (fun _ : Fin N => P)).map
      (fun w i r => D.B 0 (s + r) (w i) - D.B 0 s (w i)) =
    (Measure.pi (fun _ : Fin N => P)).map (fun w i r => D.B 0 r (w i)) := by
  let V (ω : Ω) (r : ℝ≥0) := D.B 0 (s + r) ω - D.B 0 s ω
  let R (ω : Ω) (r : ℝ≥0) := D.B 0 r ω
  have hV : Measurable V := measurable_affineFutureDriver D s
  have hR : Measurable R := measurable_affineRawDriver D
  have : IsFiniteMeasure (P.map V) := Measure.isFiniteMeasure_map P _
  have : IsFiniteMeasure (P.map R) := Measure.isFiniteMeasure_map P _
  have hShift : P.map V = P.map R := map_brownianRawPath_eq
    ((D.brownian 0).toIsPreBrownianReal.shift s) (D.brownian 0).toIsPreBrownianReal
    hV.aemeasurable hR.aemeasurable
  change (Measure.pi (fun _ : Fin N => P)).map (fun w i => V (w i)) =
    (Measure.pi (fun _ : Fin N => P)).map (fun w i => R (w i))
  rw [Measure.pi_map_pi (fun _ => hV.aemeasurable), Measure.pi_map_pi (fun _ => hR.aemeasurable), hShift]

noncomputable def independentAffinePathMap (b : ℝ) (t : ℝ≥0) {N : ℕ}
    (p : (Fin N → ℝ) × (Fin N → ℝ≥0 → ℝ)) (i : Fin N) : ℝ :=
  scalarAffinePathMap b t (p.1 i, p.2 i)

theorem measurable_independentAffinePathMap (b : ℝ) (t : ℝ≥0) (N : ℕ) :
    Measurable (independentAffinePathMap b t (N := N)) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_scalarAffinePathMap b t).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- The exact affine restart holds simultaneously at all future times, on a
single full-probability event. -/
theorem ae_independentAffineProcess_restart (D : SourceBrownianBasis 1 Ω P) (b : ℝ)
    {N : ℕ} (x : Fin N → ℝ) (s : ℝ≥0) :
    ∀ᵐ w ∂Measure.pi (fun _ : Fin N => P),
      (∀ t : ℝ≥0, independentAffineProcess D b x (s + t) w =
        independentAffinePathMap b t (independentAffineProcess D b x s w,
          fun i r => D.B 0 (s + r) (w i) - D.B 0 s (w i))) := by
  filter_upwards [ae_continuous_affineDrivers D N] with w hw
  intro t
  funext i
  let V (r : ℝ≥0) := D.B 0 (s + r) (w i) - D.B 0 s (w i)
  have hV : Continuous V := ((hw i).comp (continuous_const.add continuous_id)).sub continuous_const
  change scalarAffineProcess b (x i) (D.B 0) (s + t) (w i) =
    scalarAffinePathMap b t (scalarAffineProcess b (x i) (D.B 0) s (w i), V)
  rw [scalarAffineProcess_eq_flow _ _ _ _ _ (hw i), scalarAffinePathMap_eq_flow _ _ _ hV,
    scalarAffineProcess_eq_flow _ _ _ _ _ (hw i)]
  exact scalarAffineFlow_add b (x i) (hw i) s t

private theorem map_independentAffinePathMap_future_eq_pi_transition (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {N : ℕ} (y : Fin N → ℝ) (s t : ℝ≥0) :
    ((Measure.pi (fun _ : Fin N => P)).map
      (fun w i r => D.B 0 (s + r) (w i) - D.B 0 s (w i))).map
        (fun v => independentAffinePathMap b t (y, v)) =
      Measure.pi (fun i => scalarAffineTransitionKernel D b t (y i)) := by
  let R (w : Fin N → Ω) (i : Fin N) (r : ℝ≥0) := D.B 0 r (w i)
  have hR : Measurable R := Measurable.of_eval fun i =>
    (measurable_affineRawDriver D).comp (measurable_pi_apply i)
  have hW : Measurable (fun v => independentAffinePathMap b t (y, v)) :=
    (measurable_independentAffinePathMap b t N).comp (measurable_const.prodMk measurable_id)
  have hf : (fun w => independentAffinePathMap b t (y, R w)) =ᵐ[Measure.pi (fun _ : Fin N => P)]
      independentAffineProcess D b y t := by
    filter_upwards [ae_continuous_affineDrivers D N] with w hw
    funext i
    change scalarAffinePathMap b t (y i, fun r => D.B 0 r (w i)) =
      scalarAffineProcess b (y i) (D.B 0) t (w i)
    rw [scalarAffinePathMap_eq_flow _ _ _ (hw i), scalarAffineProcess_eq_flow _ _ _ _ _ (hw i)]
  rw [map_independentAffineFuture_eq_raw D N s]
  change ((Measure.pi (fun _ : Fin N => P)).map R).map
    (fun v => independentAffinePathMap b t (y, v)) = _
  rw [Measure.map_map hW hR]
  exact (Measure.map_congr hf).trans (map_independentAffineProcess_eq_pi_transition D b y t)

/-- The deterministic-time Markov identity on every event in the literal
joint driver history, for every bounded measurable real test. -/
theorem setIntegral_independentAffineProcess_markov (D : SourceBrownianBasis 1 Ω P) (b : ℝ)
    {N : ℕ} (x : Fin N → ℝ) (s t : ℝ≥0) {A : Set (Fin N → Ω)}
    (hA : MeasurableSet[independentAffineDriverFiltration D N s] A)
    {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) (hbounded : ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C) :
    (∫ w in A, f (independentAffineProcess D b x (s + t) w) ∂Measure.pi (fun _ : Fin N => P)) =
      ∫ w in A, (∫ y, f y ∂Measure.pi (fun i =>
        scalarAffineTransitionKernel D b t (independentAffineProcess D b x s w i)))
        ∂Measure.pi (fun _ : Fin N => P) := by
  classical
  obtain ⟨C, hC⟩ := hbounded
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  let μ := Measure.pi (fun _ : Fin N => P)
  let X := independentAffineProcess D b x s
  let Q := Fin N → ℝ≥0 → ℝ
  let V (w : Fin N → Ω) : Q := fun i r => D.B 0 (s + r) (w i) - D.B 0 s (w i)
  let U (w : Fin N → Ω) := (X w, A.indicator (fun _ => (1 : ℝ)) w)
  have hV : Measurable V := Measurable.of_eval fun i =>
    (measurable_affineFutureDriver D s).comp (measurable_pi_apply i)
  have hUpast : Measurable[independentAffineDriverFiltration D N s] U := by
    have hX := measurable_independentAffineProcess_natural D b x s
    let : MeasurableSpace (Fin N → Ω) := independentAffineDriverFiltration D N s
    exact hX.prodMk (measurable_const.indicator hA)
  have hU : Measurable U := hUpast.mono ((independentAffineDriverFiltration D N).le s) le_rfl
  have hA' : MeasurableSet A := (independentAffineDriverFiltration D N).le s A hA
  have hUV : IndepFun U V μ := indep_of_indep_of_le_left
    (indep_independentAffineFuture_history D N s).symm (measurable_iff_comap_le.mp hUpast)
  have hJoint := hUV.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable
  let G (p : ((Fin N → ℝ) × ℝ) × Q) :=
    if p.1.2 = 1 then f (independentAffinePathMap b t (p.1.1, p.2)) else 0
  have hmG : Measurable G :=
    Measurable.ite (measurableSet_eq_fun measurable_fst.snd measurable_const)
      (hf.comp ((measurable_independentAffinePathMap b t N).comp
        (measurable_fst.fst.prodMk measurable_snd))) measurable_const
  have : IsFiniteMeasure (μ.map U) := Measure.isFiniteMeasure_map μ _
  have : IsFiniteMeasure (μ.map V) := Measure.isFiniteMeasure_map μ _
  have hGi : Integrable G ((μ.map U).prod (μ.map V)) := by
    refine (integrable_const C).mono' hmG.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    by_cases h : p.1.2 = 1
    · simpa only [G, ite_eq_left h] using hC (independentAffinePathMap b t (p.1.1, p.2))
    · simpa only [G, ite_eq_right h, norm_zero] using hC0
  have hL : (∫ w in A, f (independentAffineProcess D b x (s + t) w) ∂μ) =
      ∫ w, G (U w, V w) ∂μ := by
    rw [← integral_indicator hA']
    apply integral_congr_ae
    filter_upwards [((ae_independentAffineProcess_restart D b x s).mono fun _ hw => hw t)] with w hw
    change independentAffineProcess D b x (s + t) w = independentAffinePathMap b t (X w, V w) at hw
    by_cases h : w ∈ A <;> simp [G, U, h, hw]
  have hInner (u : (Fin N → ℝ) × ℝ) : (∫ v, G (u, v) ∂μ.map V) =
      if u.2 = 1 then ∫ y, f y ∂Measure.pi (fun i => scalarAffineTransitionKernel D b t (u.1 i)) else 0 := by
    by_cases h : u.2 = 1
    · simp only [G, h, ite_true]
      have hW : Measurable (fun v : Q => independentAffinePathMap b t (u.1, v)) :=
        (measurable_independentAffinePathMap b t N).comp (measurable_const.prodMk measurable_id)
      rw [← integral_map hW.aemeasurable hf.aestronglyMeasurable]
      rw [show (μ.map V).map (fun v => independentAffinePathMap b t (u.1, v)) = _ from
        map_independentAffinePathMap_future_eq_pi_transition D b u.1 s t]
    · simp [G, h]
  calc
    (∫ w in A, f (independentAffineProcess D b x (s + t) w) ∂μ) = ∫ w, G (U w, V w) ∂μ := hL
    _ = ∫ p, G p ∂μ.map (fun w => (U w, V w)) :=
      (integral_map (hU.prodMk hV).aemeasurable hmG.aestronglyMeasurable).symm
    _ = ∫ u, (∫ v, G (u, v) ∂μ.map V) ∂μ.map U := by rw [hJoint, integral_prod G hGi]
    _ = ∫ w, (∫ v, G (U w, v) ∂μ.map V) ∂μ :=
      integral_map hU.aemeasurable hmG.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    _ = ∫ w in A, (∫ y, f y ∂Measure.pi (fun i => scalarAffineTransitionKernel D b t (X w i))) ∂μ := by
      rw [← integral_indicator hA']
      apply integral_congr_ae
      filter_upwards with w
      rw [hInner]
      by_cases h : w ∈ A <;> simp [U, h]

/-- On the common continuous-driver event, the independent diffusion paths
vary continuously in time and all spatial starting coordinates. -/
theorem ae_continuous_independentAffineProcess_time_start (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (N : ℕ) : ∀ᵐ w : Fin N → Ω ∂Measure.pi (fun _ => P),
      Continuous (fun p : ℝ≥0 × (Fin N → ℝ) => independentAffineProcess D b p.2 p.1 w) := by
  filter_upwards [ae_continuous_affineDrivers D N] with w hw
  apply continuous_pi
  intro i
  let B (r : ℝ≥0) := D.B 0 r (w i)
  have hsplit (p : ℝ≥0 × (Fin N → ℝ)) : independentAffineProcess D b p.2 p.1 w i =
      scalarAffineExp b B p.1 * p.2 i + scalarAffineFlow b B 0 p.1 := by
    change scalarAffineProcess b (p.2 i) (D.B 0) p.1 (w i) = _
    rw [scalarAffineProcess_eq_flow _ _ _ _ _ (hw i)]
    change scalarAffineFlow b B (p.2 i) p.1 = _
    simp only [scalarAffineFlow, zero_add, mul_add]
  simp_rw [hsplit]
  exact (((continuous_scalarAffineExp b (hw i)).comp continuous_fst).mul
    ((continuous_apply i).comp continuous_snd)).add
    ((continuous_scalarAffineFlow b 0 (hw i)).comp continuous_fst)

/-- Bounded continuous tests of the independent product flow have jointly
continuous expectations in time and start, including at time zero. -/
theorem continuous_independentAffine_expectation (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {N : ℕ} (f : (Fin N → ℝ) →ᵇ ℝ) :
    Continuous (fun p : ℝ≥0 × (Fin N → ℝ) =>
      ∫ w, f (independentAffineProcess D b p.2 p.1 w) ∂Measure.pi (fun _ : Fin N => P)) := by
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro p
    exact (f.continuous.measurable.comp (measurable_independentAffineProcess D b p.2 p.1)).aestronglyMeasurable
  · intro p
    exact ae_of_all _ fun w => f.norm_coe_le_norm (independentAffineProcess D b p.2 p.1 w)
  · exact integrable_const _
  · exact (ae_continuous_independentAffineProcess_time_start D b N).mono fun _ hw => f.continuous.comp hw

end ISDE.Finite
