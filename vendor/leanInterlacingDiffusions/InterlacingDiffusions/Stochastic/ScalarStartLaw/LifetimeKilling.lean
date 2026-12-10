module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ExhaustionKilling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactProducer
public import InterlacingDiffusions.Stochastic.ConstructedScalarDiffusion

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ExtendStartKernel

/-! Measurable kernels of the actual strict-survival scalar lifetime law. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ}

open Classical in
/-- An actual compact stage containing the given starting point. -/
def startingStage (E : ScalarInteriorExhaustion I c) (x : I) : ℕ :=
  (E.covers x.val x.property).choose

theorem mem_startingStage (E : ScalarInteriorExhaustion I c) (x : I) :
    x.val ∈ Ioo (E.lower (startingStage E x)) (E.upper (startingStage E x)) :=
  (E.covers x.val x.property).choose_spec

/-- Same-basis compact kernels and an actual interior path family at every
starting point. The latter may use a separate containing tail for each start. -/
structure LifetimeScalarKernelFamily (a b : ℝ → ℝ) (E : ScalarInteriorExhaustion I c)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) where
  stages : ∀ n, CompactScalarKernelFamily a b (E.lower n) (E.upper n)
    (scalarInteriorHorizon n) hB ℱ hBa hind
  interior : ∀ x : I, ScalarInteriorFamily P B hB ℱ hBa hind a b
    (exhaustionAtStart E (startingStage E x) (mem_startingStage E x))

namespace LifetimeScalarKernelFamily

variable {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I)

include R in
theorem measurable_law : Measurable (fun q : I × ℝ≥0 => (F.interior q.1).killedLaw q.2) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have he (q : I × ℝ≥0) : (F.interior q.1).killedLaw q.2 S =
      ⨆ n, stageLaw E F.stages n q S :=
    killedLaw_eq_iSup_stageLaw E F.stages R q.1 _ (mem_startingStage E q.1) (F.interior q.1) q.2 hS
  simp_rw [he]
  exact Measurable.iSup fun n => (Measure.measurable_coe hS).comp (stageLaw_measurable E F.stages n)

/-- The kernel on starting point and time of the actual strict-survival law. -/
def kernel : Kernel (I × ℝ≥0) ℝ :=
  ⟨_, F.measurable_law R⟩

theorem kernel_apply (x : I) (t : ℝ≥0) :
    F.kernel R (x,t) = (F.interior x).killedLaw t := rfl

theorem kernel_mass_le_one (q : I × ℝ≥0) : F.kernel R q univ ≤ 1 :=
  (F.interior q.1).killedLaw_mass_le_one q.2

theorem kernel_finite : IsFiniteKernel (F.kernel R) :=
  ⟨⟨1,ENNReal.one_lt_top,F.kernel_mass_le_one R⟩⟩

theorem kernel_zero (x : I) : F.kernel R (x,0) = Measure.dirac x.val :=
  (F.interior x).killedLaw_zero

/-- The actual lifetime kernel, extended by zero off its real interval. -/
def realStartKernel : Kernel (ℝ × ℝ≥0) ℝ :=
  extendStartKernel R.isOpen.measurableSet (F.kernel R)

theorem realStartKernel_mass_le_one (q : ℝ × ℝ≥0) : F.realStartKernel R q univ ≤ 1 :=
  extendStartKernel_mass_le_one R.isOpen.measurableSet _ (F.kernel_mass_le_one R) q

theorem realStartKernel_apply_of_mem (q : ℝ × ℝ≥0) (hq : q.1 ∈ I) :
    F.realStartKernel R q = (F.interior ⟨q.1, hq⟩).killedLaw q.2 :=
  extendStartKernel_apply_of_mem R.isOpen.measurableSet _ q hq

theorem realStartKernel_apply_of_notMem (q : ℝ × ℝ≥0) (hq : q.1 ∉ I) :
    F.realStartKernel R q = 0 :=
  extendStartKernel_apply_of_notMem R.isOpen.measurableSet _ q hq


/-- The same-basis kernel agrees with any actual interior family at that
start, independently of its chosen compact exhaustion. -/
theorem kernel_eq_of_same_basis (x : I) (t : ℝ≥0)
    {D : ScalarInteriorExhaustion I x.val}
    (G : ScalarInteriorFamily P B hB ℱ hBa hind a b D) :
    F.kernel R (x,t) = G.killedLaw t :=
  (F.interior x).killedLaw_eq_on_same_basis R G t

/-- One jointly Borel real density represents every positive-time slice
of the actual interior killed law. -/
theorem exists_positive_time_density :
    ∃ d : (I × {t : ℝ≥0 // 0 < t}) → ℝ → ℝ, Measurable (uncurry d) ∧
      (∀ q z, 0 ≤ d q z) ∧ ∀ q, Integrable (d q) volume ∧
        F.kernel R (q.1,q.2.val) = volume.withDensity (fun z => ENNReal.ofReal (d q z)) := by
  let G : Kernel (I × {t : ℝ≥0 // 0 < t}) ℝ :=
    ⟨fun q => F.kernel R (q.1,q.2.val),
      (F.kernel R).measurable.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))⟩
  let : IsFiniteKernel G := ⟨⟨1,ENNReal.one_lt_top,fun q => F.kernel_mass_le_one R (q.1,q.2.val)⟩⟩
  apply exists_joint_real_lebesgue_density G
  intro q
  exact DriftTilt.lifetimeKilledLaw_absolutelyContinuous_of_regular (F.interior q.1) R q.2.property

end LifetimeScalarKernelFamily

/-- Construct one family for all starts using a common deterministic spatial
exhaustion, on any Brownian basis supporting the actual scalar producer. -/
theorem exists_lifetimeScalarKernelFamily_of_regular
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (E : ScalarInteriorExhaustion I c) :
    Nonempty (LifetimeScalarKernelFamily a b E hB ℱ hBa hind) := by
  classical
  have hG (n : ℕ) : Nonempty (CompactScalarKernelFamily a b (E.lower n) (E.upper n)
      (scalarInteriorHorizon n) hB ℱ hBa hind) := by
    obtain ⟨A,C,hA,hC,hI⟩ := E.outer_margin R.isOpen R.ordConnected n
    exact exists_compactScalarKernelFamily_of_regular hB ℱ hBa hind hnull R
      A (E.lower n) (E.upper n) C c hc hA ((E.lower_initial n).trans (E.upper_initial n))
      hC hI (scalarInteriorHorizon n) (scalarInteriorHorizon_pos n)
  exact ⟨{ stages := fun n => (hG n).some
           interior := fun x => (ScalarWeakLaw.exists_regular_family_for_exhaustion
             hB ℱ hBa hind hnull R (exhaustionAtStart E _ (mem_startingStage E x))).some }⟩

attribute [local instance] constructedScalarMeasure_probability

/-- Actual lifetime kernel family on the checked constructed probability
basis. The only inputs are source regularity and a point in the open interval. -/
theorem exists_constructed_lifetimeScalarKernelFamily_of_regular
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) :
    ∃ E : ScalarInteriorExhaustion I c,
      Nonempty (LifetimeScalarKernelFamily a b E constructedScalarBrownian_isBrownianReal
        constructedScalarFiltration constructedScalarBrownian_adapted constructedScalarBrownian_indep_past) := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  exact ⟨E,exists_lifetimeScalarKernelFamily_of_regular constructedScalarBrownian_isBrownianReal
    constructedScalarFiltration constructedScalarBrownian_adapted constructedScalarBrownian_indep_past
    (fun N _ hN => constructedScalarFiltration_null_initial N hN) R hc E⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
