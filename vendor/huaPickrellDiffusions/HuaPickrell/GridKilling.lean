module

public import HuaPickrell.SDE
public import InterlacingDiffusions.Kernel.Doob
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic

/-! Transition kernels killed on a deterministic finite observation grid. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace HuaPickrell.GridKilling

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] {μ : Measure Ω}
variable {n : ℕ} [IsProbabilityMeasure μ]

/-- The process must be in the set after every listed time increment.
The empty list places no condition on the initial state. -/
def survives (X : Time → Ω → E) (U : Set E) (r : Time) : List Time → Set Ω
  | [] => univ
  | h :: l => (X (r + h) ⁻¹' U) ∩ survives X U (r + h) l

theorem measurableSet_survives {ℱ : Filtration Time ‹MeasurableSpace Ω›}
    {X : Time → Ω → E} (hX : ∀ t, Measurable[ℱ t] (X t)) {U : Set E}
    (hU : MeasurableSet U) (r : Time) (l : List Time) :
    MeasurableSet[ℱ (r + l.sum)] (survives X U r l) := by
  induction l generalizing r with
  | nil => exact MeasurableSet.univ
  | cons h l ih =>
    have he : r + (h :: l).sum = (r + h) + l.sum := by rw [List.sum_cons, add_assoc]
    rw [he]
    have hrt : r + h ≤ (r + h) + l.sum := le_add_right (by rfl)
    exact (ℱ.mono hrt _ (hX (r + h) hU)).inter (ih (r + h))

/-- Exact sub-Markov kernel for observing each step in the set. -/
noncomputable def kernel (K : Time → Kernel E E) {U : Set E}
    (hU : MeasurableSet U) : List Time → Kernel E E
  | [] => Kernel.id
  | h :: l => (kernel K hU l).comp ((K h).restrict hU)

instance kernel_isSFinite (K : Time → Kernel E E) [∀ h, IsSFiniteKernel (K h)]
    {U : Set E} (hU : MeasurableSet U) (l : List Time) : IsSFiniteKernel (kernel K hU l) := by
  induction l with
  | nil => exact inferInstanceAs (IsSFiniteKernel (Kernel.id : Kernel E E))
  | cons h l ih =>
    change IsSFiniteKernel ((kernel K hU l).comp ((K h).restrict hU))
    infer_instance

omit [IsProbabilityMeasure μ] in
/-- HasTransitionLaw tested against a general nonnegative measurable payoff. -/
theorem setLIntegral_transition (D : BrownianBasis n Ω μ) (P : MarkovSemigroup E)
    (X : Time → Ω → E) (hXm : ∀ t, Measurable[ D.filtration t] (X t))
    (hP : HasTransitionLaw D P X) (r h : Time) (A : Set Ω)
    (hA : MeasurableSet[D.filtration r] A) (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω in A, f (X (r + h) ω) ∂μ) =
      ∫⁻ ω in A, (∫⁻ y, f y ∂P.kernel h (X r ω)) ∂μ := by
  let ν := (μ.restrict A).map (X r)
  have hm (t : Time) : Measurable (X t) := (hXm t).mono (D.filtration.le t) le_rfl
  have hLaw : (μ.restrict A).map (X (r + h)) = (P.kernel h) ∘ₘ ν := by
    ext V hV
    rw [Measure.bind_apply hV (Kernel.aemeasurable _), lintegral_map ((P.kernel h).measurable_coe hV) (hm r)]
    exact hP r h A hA V hV
  have := P.isMarkov h
  rw [← lintegral_map hf (hm (r + h)), hLaw,
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    lintegral_map hf.lintegral_kernel (hm r)]

omit [IsProbabilityMeasure μ] in
/-- Grid restriction of the actual past-event transition law. The formula works for
every finite observation schedule and retains the original filtration. -/
theorem setLIntegral_grid (D : BrownianBasis n Ω μ) (P : MarkovSemigroup E)
    (X : Time → Ω → E) (hXm : ∀ t, Measurable[ D.filtration t] (X t))
    (hP : HasTransitionLaw D P X) {U : Set E} (hU : MeasurableSet U)
    (f : E → ℝ≥0∞) (hf : Measurable f) (l : List Time)
    (r : Time) (A : Set Ω) (hA : MeasurableSet[D.filtration r] A) :
    (∫⁻ ω in A ∩ survives X U r l, f (X (r + l.sum) ω) ∂μ) =
      ∫⁻ ω in A, (∫⁻ y, f y ∂kernel P.kernel hU l (X r ω)) ∂μ := by
  let : ∀ h, IsSFiniteKernel (P.kernel h) := fun h =>
    let : IsMarkovKernel (P.kernel h) := P.isMarkov h
    inferInstance
  induction l generalizing r A with
  | nil => simp [survives, kernel, Kernel.lintegral_id' hf]
  | cons h l ih =>
    let G := fun z => ∫⁻ y, f y ∂kernel P.kernel hU l z
    have hG : Measurable G := hf.lintegral_kernel
    let A' := A ∩ (X (r + h) ⁻¹' U)
    have hr : r ≤ r + h := le_add_right (by rfl)
    have hA' : MeasurableSet[D.filtration (r + h)] A' :=
      (D.filtration.mono hr A hA).inter (hXm (r + h) hU)
    have hAm : MeasurableSet A := D.filtration.le r A hA
    have hM : Measurable (X (r + h)) := (hXm _).mono (D.filtration.le _) le_rfl
    change (∫⁻ ω in A ∩ (_ ∩ _), f (X (r + (h + l.sum)) ω) ∂μ) = _
    rw [← Set.inter_assoc, ← add_assoc, ih _ _ hA']
    change (∫⁻ ω in A', G (X (r + h) ω) ∂μ) = _
    have hInter : (∫⁻ ω in A', G (X (r + h) ω) ∂μ) =
        ∫⁻ ω in A, U.indicator G (X (r + h) ω) ∂μ := by
      unfold A'
      rw [Set.inter_comm, ← Measure.restrict_restrict (hM hU), ← lintegral_indicator (hM hU)]
      apply lintegral_congr
      intro ω
      by_cases hw : X (r + h) ω ∈ U <;> simp [hw]
    rw [hInter, setLIntegral_transition D P X hXm hP r h A hA _ (hG.indicator hU)]
    apply lintegral_congr
    intro ω
    rw [kernel, Kernel.lintegral_comp _ _ _ hf, Kernel.restrict_apply, ← lintegral_indicator hU]

omit [IsProbabilityMeasure μ] in
/-- The actual killed-grid terminal marginal from a deterministic start. -/
theorem setLIntegral_grid_initial (D : BrownianBasis n Ω μ) (P : MarkovSemigroup E)
    (X : Time → Ω → E) (hXm : ∀ t, Measurable[ D.filtration t] (X t))
    (hP : HasTransitionLaw D P X) (x : E) (hx : X 0 =ᵐ[μ] fun _ => x)
    {U : Set E} (hU : MeasurableSet U) (f : E → ℝ≥0∞) (hf : Measurable f) (l : List Time) :
    (∫⁻ ω in survives X U 0 l, f (X l.sum ω) ∂μ) =
      (μ univ) * ∫⁻ y, f y ∂kernel P.kernel hU l x := by
  simpa only [Set.univ_inter, zero_add, Measure.restrict_univ] using
    (setLIntegral_grid D P X hXm hP hU f hf l 0 univ MeasurableSet.univ).trans (by
      rw [Measure.restrict_univ]
      calc
        _ = ∫⁻ _ : Ω, (∫⁻ y, f y ∂kernel P.kernel hU l x) ∂μ :=
          lintegral_congr_ae (hx.mono fun _ h => by rw [h])
        _ = _ := by rw [lintegral_const, mul_comm])

end HuaPickrell.GridKilling
