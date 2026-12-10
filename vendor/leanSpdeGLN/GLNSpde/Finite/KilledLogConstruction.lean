module

public import GLNSpde.Finite.KilledLogLaw

/-! A concrete probability space carrying independent logarithmic Brownian
paths and the actual first-collision killed Gaussian determinant law. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology
namespace GLNSpde

/-- Independence of a finite family is preserved by a genuine
measure-preserving change of sample space. -/
theorem iIndepFun_pullback {Ω Ω' ι : Type*} [Fintype ι]
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {E : ι → Type*} {mE : ∀ i, MeasurableSpace (E i)}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω' → Ω) (hf : MeasurePreserving f Q P)
    (X : ∀ i, Ω → E i) (hX : ∀ i, Measurable (X i))
    (h : iIndepFun X P) : iIndepFun (fun i => X i ∘ f) Q := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S A hA
  have hm (i : ι) (hi : i ∈ S) : MeasurableSet (X i ⁻¹' A i) :=
    (hA i hi).preimage (hX i)
  have hInter : MeasurableSet (⋂ i ∈ S, X i ⁻¹' A i) :=
    .biInter S.countable_toSet hm
  have he : (⋂ i ∈ S, (X i ∘ f) ⁻¹' A i) = f ⁻¹' (⋂ i ∈ S, X i ⁻¹' A i) := by
    ext ω
    simp only [mem_iInter, mem_preimage, Function.comp_apply]
  rw [he, hf.measure_preimage hInter.nullMeasurableSet, h S hA]
  apply Finset.prod_congr rfl
  intro i hi
  exact (hf.measure_preimage (hm i hi).nullMeasurableSet).symm

theorem exists_logBrownianGoodSet (n : ℕ) :
    ∃ G : Set (ConstructedBrownianDriverSpace (Fin n)), MeasurableSet G ∧
      (∀ᵐ ω ∂constructedBrownianDriverMeasure (Fin n), ω ∈ G) ∧
      ∀ ω ∈ G, ∀ i, Continuous (fun t => constructedBrownianDriver (Fin n) i t ω) ∧
        constructedBrownianDriver (Fin n) i 0 ω = 0 := by
  letI := constructedBrownianDriverMeasure_probability (Fin n)
  apply exists_measurable_full_set
  apply ae_all_iff.mpr
  intro i
  exact ((constructedBrownianDrivers_contract (Fin n)).1 i).cont.and
    (((constructedBrownianDrivers_contract (Fin n)).1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero)

/-- A fixed measurable probability-one set carrying continuous paths starting
at zero, chosen from the checked constructed independent Brownian basis. -/
def logBrownianGoodSet (n : ℕ) : Set (ConstructedBrownianDriverSpace (Fin n)) :=
  Classical.choose (exists_logBrownianGoodSet n)

theorem logBrownianGoodSet_spec (n : ℕ) : MeasurableSet (logBrownianGoodSet n) ∧
    (∀ᵐ ω ∂constructedBrownianDriverMeasure (Fin n), ω ∈ logBrownianGoodSet n) ∧
    ∀ ω ∈ logBrownianGoodSet n, ∀ i,
      Continuous (fun t => constructedBrownianDriver (Fin n) i t ω) ∧
        constructedBrownianDriver (Fin n) i 0 ω = 0 :=
  Classical.choose_spec (exists_logBrownianGoodSet n)

abbrev ConstructedLogBrownianSpace (n : ℕ) := logBrownianGoodSet n

def constructedLogBrownianMeasure (n : ℕ) : Measure (ConstructedLogBrownianSpace n) :=
  (constructedBrownianDriverMeasure (Fin n)).comap Subtype.val

instance constructedLogBrownianMeasure_probability (n : ℕ) :
    IsProbabilityMeasure (constructedLogBrownianMeasure n) := by
  letI := constructedBrownianDriverMeasure_probability (Fin n)
  exact fullMeasureTrace_probability _ (logBrownianGoodSet_spec n).1 (logBrownianGoodSet_spec n).2.1

def constructedLogBrownianFiltration (n : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ConstructedLogBrownianSpace n)) :=
  traceFiltration (constructedBrownianDriverFiltration (Fin n)) (logBrownianGoodSet n)

def constructedLogBrownianDriver (n : ℕ) :
    Fin n → ℝ≥0 → ConstructedLogBrownianSpace n → ℝ :=
  fun i => traceProcess (logBrownianGoodSet n) (constructedBrownianDriver (Fin n) i)

theorem constructedLogBrownianMeasure_preserving (n : ℕ) :
    MeasurePreserving (Subtype.val : ConstructedLogBrownianSpace n → ConstructedBrownianDriverSpace (Fin n))
      (constructedLogBrownianMeasure n) (constructedBrownianDriverMeasure (Fin n)) :=
  fullMeasureTrace_inclusion _ _ (logBrownianGoodSet_spec n).1 (logBrownianGoodSet_spec n).2.1

theorem constructedLogBrownianDriver_continuous (n : ℕ) (i : Fin n)
    (ω : ConstructedLogBrownianSpace n) :
    Continuous (fun t => constructedLogBrownianDriver n i t ω) :=
  ((logBrownianGoodSet_spec n).2.2 ω ω.property i).1

@[simp] theorem constructedLogBrownianDriver_zero (n : ℕ) (i : Fin n)
    (ω : ConstructedLogBrownianSpace n) : constructedLogBrownianDriver n i 0 ω = 0 :=
  ((logBrownianGoodSet_spec n).2.2 ω ω.property i).2

theorem constructedLogBrownianDriver_brownian (n : ℕ) (i : Fin n) :
    IsBrownianReal (constructedLogBrownianDriver n i) (constructedLogBrownianMeasure n) :=
  ⟨traceProcess_isPreBrownian ((constructedBrownianDrivers_contract (Fin n)).1 i).toIsPreBrownianReal
      _ (logBrownianGoodSet_spec n).1 (logBrownianGoodSet_spec n).2.1,
    Filter.Eventually.of_forall (constructedLogBrownianDriver_continuous n i)⟩

theorem constructedLogBrownianDriver_adapted (n : ℕ) (i : Fin n) :
    StronglyAdapted (constructedLogBrownianFiltration n) (constructedLogBrownianDriver n i) :=
  traceProcess_stronglyAdapted _ ((constructedBrownianDrivers_contract (Fin n)).2.1 i) _

theorem constructedLogBrownianDriver_independent (n : ℕ) :
    iIndepFun (fun i (ω : ConstructedLogBrownianSpace n) t => constructedLogBrownianDriver n i t ω)
      (constructedLogBrownianMeasure n) := by
  letI := constructedBrownianDriverMeasure_probability (Fin n)
  exact iIndepFun_pullback _ (constructedLogBrownianMeasure_preserving n)
    _ (fun i => Measurable.of_eval fun t =>
      (((constructedBrownianDrivers_contract (Fin n)).2.1 i t).mono
        ((constructedBrownianDriverFiltration (Fin n)).le t)).measurable)
    (constructedBrownianDrivers_iIndepFun_paths (Fin n))

theorem constructedLogBrownianDriver_vector_increment_indep (n : ℕ)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω i =>
      constructedLogBrownianDriver n i t ω - constructedLogBrownianDriver n i s ω) inferInstance)
      (constructedLogBrownianFiltration n s) (constructedLogBrownianMeasure n) := by
  have hm (t : ℝ≥0) (i : Fin n) : Measurable (constructedBrownianDriver (Fin n) i t) :=
    (((constructedBrownianDrivers_contract (Fin n)).2.1 i t).mono
      ((constructedBrownianDriverFiltration (Fin n)).le t)).measurable
  have h := independence_pullback _ (constructedLogBrownianMeasure_preserving n) _ _
    (Measurable.of_eval fun i => (hm t i).sub (hm s i)).comap_le
    ((constructedBrownianDriverFiltration (Fin n)).le s)
    (constructedBrownianDrivers_vector_increment_indep (Fin n) s t hst)
  simpa only [constructedLogBrownianFiltration, traceFiltration_apply,
    MeasurableSpace.comap_comp, Function.comp_def, constructedLogBrownianDriver, traceProcess, Pi.sub_apply] using h

/-- Actual independently driven logarithmic coordinates, with everywhere
continuous paths, on the fixed trace probability space. -/
def constructedIndependentLogBrownian (θ : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    ℝ≥0 → ConstructedLogBrownianSpace n → Fin n → ℝ :=
  independentLogBrownian θ x (constructedLogBrownianDriver n)

theorem constructedIndependentLogBrownian_continuous (θ : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (ω : ConstructedLogBrownianSpace n) :
    Continuous (fun t => constructedIndependentLogBrownian θ x t ω) :=
  continuous_pi fun i =>
    (continuous_const.add (continuous_const.mul NNReal.continuous_coe)).add
      (constructedLogBrownianDriver_continuous n i ω)

@[simp] theorem constructedIndependentLogBrownian_zero (θ : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (ω : ConstructedLogBrownianSpace n) : constructedIndependentLogBrownian θ x 0 ω = x := by
  funext i
  simp [constructedIndependentLogBrownian, independentLogBrownian]

theorem constructedIndependentLogBrownian_adapted (θ : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    StronglyAdapted (constructedLogBrownianFiltration n) (constructedIndependentLogBrownian θ x) :=
  independentLogBrownian_adapted (constructedLogBrownianDriver_adapted n) θ x

/-- The finite coordinate vector has the product of the exact common-drift
Gaussian transition laws, including at time zero. -/
theorem constructedIndependentLogBrownian_map (θ : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (t : ℝ≥0) :
    (constructedLogBrownianMeasure n).map (constructedIndependentLogBrownian θ x t) =
      Measure.pi (fun i => glLogGaussianLaw θ n t (x i)) := by
  have h := independentLogBrownian_independent (constructedLogBrownianDriver_independent n) θ x t
  change (constructedLogBrownianMeasure n).map (fun ω i => independentLogBrownian θ x (constructedLogBrownianDriver n) t ω i) = _
  rw [h.map_fun_eq_pi_map (fun i =>
    (independentLogBrownian_hasLaw (constructedLogBrownianDriver_brownian n) θ x i t).aemeasurable)]
  exact congrArg Measure.pi (funext fun i =>
    (independentLogBrownian_hasLaw (constructedLogBrownianDriver_brownian n) θ x i t).map_eq)

/-- Actual finite increments have the exact product Gaussian law,
including coincident times. -/
theorem constructedIndependentLogBrownian_increment_map (θ : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (s t : ℝ≥0) (hst : s ≤ t) :
    (constructedLogBrownianMeasure n).map
      (fun ω => constructedIndependentLogBrownian θ x t ω - constructedIndependentLogBrownian θ x s ω) =
      Measure.pi (fun _ : Fin n => glLogGaussianLaw θ n (t-s) 0) := by
  have he : (fun ω => constructedIndependentLogBrownian θ x t ω - constructedIndependentLogBrownian θ x s ω) =
      (fun ω i => glLogDrift θ n * ((t-s : ℝ≥0) : ℝ) +
        (constructedLogBrownianDriver n i t ω - constructedLogBrownianDriver n i s ω)) := by
    funext ω i
    simp only [Pi.sub_apply, constructedIndependentLogBrownian, independentLogBrownian, NNReal.coe_sub hst]
    ring
  rw [he]
  exact logBrownianIncrement_map (constructedLogBrownianDriver_brownian n)
    (constructedLogBrownianDriver_adapted n) (constructedLogBrownianDriver_independent n) θ hst

/-- The actual continuous-path random variable; the measurable structure is
the Borel structure of uniform convergence on compact time sets. -/
def constructedIndependentLogBrownianPath (θ : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    ConstructedLogBrownianSpace n → C(ℝ≥0, Fin n → ℝ) :=
  fun ω => ⟨fun t => constructedIndependentLogBrownian θ x t ω,
    constructedIndependentLogBrownian_continuous θ x ω⟩

theorem constructedIndependentLogBrownianPath_measurable (θ : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    Measurable (constructedIndependentLogBrownianPath θ x) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((constructedIndependentLogBrownian_adapted θ x t).mono
    ((constructedLogBrownianFiltration n).le t)).measurable

/-- Proposition 2.1's actual first-collision killed terminal measure, before
its positive Doob transform: the pinned Gaussian determinant, with no
Brownian-existence, continuity, Markov, or killed-law premise. -/
theorem constructedIndependentLogBrownian_killed_chamberLaw (θ : ℝ) {n : ℕ}
    (x : Fin n → ℝ) (hx : StrictMono x) {T : ℝ≥0} (hT : T ≠ 0) :
    collisionKilledChamberLaw (constructedLogBrownianMeasure n)
      (constructedIndependentLogBrownian θ x) T =
      (chamberReferenceMeasure (n := n) volume).withDensity
        (fun y => ENNReal.ofReal (determinantKernel (glLogGaussian θ n T) x y)) :=
  independentLogBrownian_killed_chamberLaw (constructedLogBrownianDriver_brownian n)
    (constructedLogBrownianDriver_adapted n) (constructedLogBrownianDriver_independent n)
    (constructedLogBrownianDriver_vector_increment_indep n) θ x hx
    (constructedLogBrownianDriver_continuous n) hT

end GLNSpde
