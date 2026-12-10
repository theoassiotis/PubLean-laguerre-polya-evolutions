module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PathLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.KernelDensity
public import InterlacingDiffusions.Stochastic.ScalarKilledTransitionDensity

/-! Compact killed kernels assembled from actual same-basis stopped paths. -/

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
    {a b : ℝ → ℝ} {l u : ℝ} {T : ℝ≥0}

/-- A selected family of actual compact stopped source solutions on a common
Brownian basis. Measurability pertains to the literal killed law. -/
structure CompactScalarKernelFamily (a b : ℝ → ℝ) (l u : ℝ) (T : ℝ≥0)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) where
  stopped : ∀ x : Ioo l u, ScalarStoppedPrefixSDE P B hB ℱ hBa hind
    (fun y => Real.sqrt (2*a y)) b l u x.val T
  cap : Ioo l u → ℝ≥0
  bounded : ∀ x, ∀ᵐ ω ∂P, ∀ t, ‖(stopped x).noise t ω‖ ≤ (cap x : ℝ)
  measurable_law : Measurable (fun q : Ioo l u × ℝ≥0 => (stopped q.1).killedLaw q.2)

namespace CompactScalarKernelFamily

/-- Coordinatewise stability of actual paths yields a jointly measurable
killed kernel using the actual compact exit functional. -/
def of_coordinate_stability
    (S : ∀ x : Ioo l u, ScalarStoppedPrefixSDE P B hB ℱ hBa hind
      (fun y => Real.sqrt (2*a y)) b l u x.val T)
    (cap : Ioo l u → ℝ≥0)
    (hcap : ∀ x, ∀ᵐ ω ∂P, ∀ t, ‖(S x).noise t ω‖ ≤ (cap x : ℝ))
    (hstable : ∀ (xs : ℕ → Ioo l u) x, Tendsto xs atTop (𝓝 x) → ∀ t,
      TendstoInMeasure P (fun n ω => (S (xs n)).path t ω) atTop ((S x).path t)) :
    CompactScalarKernelFamily a b l u T hB ℱ hBa hind where
  stopped := S
  cap := cap
  bounded := hcap
  measurable_law := by
    have hm (x : Ioo l u) (t : ℝ≥0) : Measurable ((S x).path t) :=
      (((S x).adapted t).mono (ℱ.le t)).measurable
    exact measurable_compact_killed_law_of_pathLaw (fun x => (S x).path) hm
      (fun x => Eventually.of_forall (S x).continuous_path)
      (measurable_path_law_of_coordinate_tendstoInMeasure
        (fun x ω t => (S x).path t ω) hm hstable) l u T

variable (F : CompactScalarKernelFamily a b l u T hB ℱ hBa hind)

/-- The actual compact law with strict survival, including the finite cap. -/
def kernel : Kernel (Ioo l u × ℝ≥0) ℝ :=
  ⟨_, F.measurable_law⟩

theorem kernel_apply (x : Ioo l u) (t : ℝ≥0) :
    F.kernel (x,t) = (F.stopped x).killedLaw t := rfl

theorem kernel_mass_le_one (q : Ioo l u × ℝ≥0) : F.kernel q univ ≤ 1 :=
  (F.stopped q.1).killedLaw_mass_le_one q.2

theorem kernel_finite : IsFiniteKernel F.kernel :=
  ⟨⟨1, ENNReal.one_lt_top, F.kernel_mass_le_one⟩⟩

/-- A joint real density of all actual compact killed laws at positive times. -/
theorem exists_positive_time_density {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I) (hT : 0 < T) :
    ∃ d : (Ioo l u × {t : ℝ≥0 // 0 < t}) → ℝ → ℝ, Measurable (uncurry d) ∧
      (∀ q z, 0 ≤ d q z) ∧ ∀ q, Integrable (d q) volume ∧
        F.kernel (q.1,q.2.val) = volume.withDensity (fun z => ENNReal.ofReal (d q z)) := by
  let G : Kernel (Ioo l u × {t : ℝ≥0 // 0 < t}) ℝ :=
    ⟨fun q => F.kernel (q.1,q.2.val),
      F.kernel.measurable.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))⟩
  let : IsFiniteKernel G := ⟨⟨1, ENNReal.one_lt_top, fun q => F.kernel_mass_le_one (q.1,q.2.val)⟩⟩
  apply exists_joint_real_lebesgue_density G
  intro q
  exact DriftTilt.compactKilledLaw_absolutelyContinuous_of_regular (F.stopped q.1) (F.cap q.1)
    (F.bounded q.1) hT q.1.property.1 q.1.property.2 R hI q.2.property

end CompactScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
