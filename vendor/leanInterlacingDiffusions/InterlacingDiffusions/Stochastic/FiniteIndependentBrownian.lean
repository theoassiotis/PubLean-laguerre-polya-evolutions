module

public import InterlacingDiffusions.Stochastic.CompletionBrownian
public import Mathlib.Probability.Independence.Integration

/-! Construct finite independent Brownian copies on the actual finite product
probability space from one supplied scalar Brownian motion. Whole vector-past
independence is proved by regrouping actual product laws, rather than assumed
from pairwise independence. Scalar Brownian existence is a separate input. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

/-- Independent pairs on separate actual product factors regroup into
independence of the entire first vector from the entire second vector. -/
theorem indepFun_pi_blocks {ι Ω A C : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : ι → Ω → A) (G : ι → Ω → C)
    (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i))
    (hind : ∀ i, IndepFun (F i) (G i) P) :
    IndepFun (fun ω : ι → Ω => fun i => F i (ω i))
      (fun ω : ι → Ω => fun i => G i (ω i)) (Measure.pi (fun _ : ι => P)) := by
  let V : (ι → Ω) → ι → A := fun ω i => F i (ω i)
  let W : (ι → Ω) → ι → C := fun ω i => G i (ω i)
  have hVm : Measurable V := Measurable.of_eval (fun i => (hF i).comp (measurable_pi_apply i))
  have hWm : Measurable W := Measurable.of_eval (fun i => (hG i).comp (measurable_pi_apply i))
  apply (indepFun_iff_map_prod_eq_prod_map_map hVm.aemeasurable hWm.aemeasurable).mpr
  calc
    _ = ((Measure.pi (fun _ : ι => P)).map
        (fun ω i => (F i (ω i), G i (ω i)))).map
          (MeasurableEquiv.arrowProdEquivProdArrow A C ι) := by
      exact (Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow A C ι).measurable
        (Measurable.of_eval (fun i => ((hF i).prodMk (hG i)).comp (measurable_pi_apply i)))).symm
    _ = (Measure.pi (fun i : ι => P.map (fun ω => (F i ω, G i ω)))).map
        (MeasurableEquiv.arrowProdEquivProdArrow A C ι) := by
      rw [Measure.pi_map_pi (fun i => ((hF i).prodMk (hG i)).aemeasurable)]
    _ = (Measure.pi (fun i : ι => (P.map (F i)).prod (P.map (G i)))).map
        (MeasurableEquiv.arrowProdEquivProdArrow A C ι) := by
      congr 2
      funext i
      exact (hind i).map_prod_eq_prod_map_map (hF i).aemeasurable (hG i).aemeasurable
    _ = (Measure.pi (fun i : ι => P.map (F i))).prod
        (Measure.pi (fun i : ι => P.map (G i))) :=
      (measurePreserving_arrowProdEquivProdArrow A C ι
        (fun i => P.map (F i)) (fun i => P.map (G i))).map_eq
    _ = _ := by
      dsimp only [V, W]
      rw [Measure.pi_map_pi (fun i => (hF i).aemeasurable),
        Measure.pi_map_pi (fun i => (hG i).aemeasurable)]

/-- Actual copies of one scalar process on separate sample coordinates. -/
def finiteBrownianCopy {ι Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (i : ι) (t : ℝ≥0) (ω : ι → Ω) : ℝ := B t (ω i)

/-- The vector process whose coordinates are the actual independent copies. -/
def finiteBrownianVector {ι Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : ι → Ω) (i : ι) : ℝ := B t (ω i)

/-- The original scalar law and sample-path continuity transfer to each actual
product coordinate. No independent-Brownian family is assumed as input. -/
theorem finiteBrownianCopy_isBrownianReal {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (i : ι) :
    IsBrownianReal (finiteBrownianCopy B i) (Measure.pi (fun _ : ι => P)) := by
  have he := measurePreserving_eval (fun _ : ι => P) i
  refine ⟨⟨fun I => ?_⟩, he.quasiMeasurePreserving.ae hB.cont⟩
  exact (hB.hasLaw I).comp he.hasLaw

/-- Whole coordinate paths of the copied scalar process are independent. -/
theorem finiteBrownianCopy_iIndepFun_paths {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hBm : ∀ t, Measurable (B t)) :
    iIndepFun (fun i (ω : ι → Ω) t => finiteBrownianCopy B i t ω)
      (Measure.pi (fun _ : ι => P)) :=
  iIndepFun_pi (fun _ => (Measurable.of_eval hBm).aemeasurable)

/-- Actual vector evaluations are strongly measurable, hence define their
common vector natural filtration. -/
theorem finiteBrownianVector_stronglyMeasurable {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (hBm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    StronglyMeasurable (finiteBrownianVector (ι := ι) B t) :=
  (Measurable.of_eval (fun i => (hBm t).comp (measurable_pi_apply i))).stronglyMeasurable

/-- The actual common natural filtration of all copied Brownian coordinates. -/
def finiteBrownianFiltration {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hBm : ∀ t, Measurable (B t)) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → Ω)) :=
  Filtration.natural (finiteBrownianVector B) (finiteBrownianVector_stronglyMeasurable B hBm)

theorem finiteBrownianCopy_stronglyAdapted {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (hBm : ∀ t, Measurable (B t)) (i : ι) :
    StronglyAdapted (finiteBrownianFiltration (ι := ι) B hBm) (finiteBrownianCopy B i) := by
  have h := Filtration.stronglyAdapted_natural (finiteBrownianVector_stronglyMeasurable (ι := ι) B hBm)
  exact fun t => (continuous_apply i).comp_stronglyMeasurable (h t)

/-- The entire vector of current increments is independent of the entire
common vector natural past. Independence is obtained from the scalar
increment/past laws by actual finite-product regrouping. -/
theorem finiteBrownianVector_increment_indep_past {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω : ι → Ω => fun i => finiteBrownianCopy B i t ω - finiteBrownianCopy B i s ω)
      inferInstance) (finiteBrownianFiltration (ι := ι) B hBm s)
      (Measure.pi (fun _ : ι => P)) := by
  have hscalar : IndepFun (fun ω => B t ω - B s ω)
      (fun ω => fun u : Iic s => B u ω) P := by
    have h := (hB.toIsPreBrownianReal.indepFun_shift s).comp
      (measurable_pi_apply (t - s)) measurable_id
    simpa only [Function.comp_def, id_eq, add_tsub_cancel_of_le hst] using h
  have hblocks := indepFun_pi_blocks (ι := ι) P
    (fun _ ω => B t ω - B s ω) (fun _ ω => fun u : Iic s => B u ω)
    (fun _ => (hBm t).sub (hBm s))
    (fun _ => Measurable.of_eval (fun u => hBm u)) (fun _ => hscalar)
  have htranspose : Measurable (fun g : ι → Iic s → ℝ => fun u : Iic s => fun i => g i u) :=
    Measurable.of_eval (fun u => Measurable.of_eval
      (fun i => (measurable_pi_apply u).comp (measurable_pi_apply i)))
  have h := hblocks.comp measurable_id htranspose
  rw [finiteBrownianFiltration, Filtration.natural_eq_comap]
  exact h

/-- Individual copied increments are independent of the entire common natural
past, not merely of their own coordinate past. -/
theorem finiteBrownianCopy_increment_indep {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (i : ι) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω : ι → Ω => finiteBrownianCopy B i t ω - finiteBrownianCopy B i s ω) inferInstance)
      (finiteBrownianFiltration (ι := ι) B hBm s) (Measure.pi (fun _ : ι => P)) := by
  apply indep_of_indep_of_le_left (finiteBrownianVector_increment_indep_past P B hB hBm s t hst)
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun z : ι → ℝ => z i) (measurable_pi_apply i) rfl

/-- Distinct scalar copied increments have an actual independent joint law. -/
theorem finiteBrownianCopy_cross_increment_indep {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hBm : ∀ t, Measurable (B t))
    (i j : ι) (hij : i ≠ j) (s t : ℝ≥0) :
    IndepFun (fun ω : ι → Ω => finiteBrownianCopy B i t ω - finiteBrownianCopy B i s ω)
      (fun ω : ι → Ω => finiteBrownianCopy B j t ω - finiteBrownianCopy B j s ω)
      (Measure.pi (fun _ : ι => P)) :=
  (iIndepFun_pi (X := fun _ ω => B t ω - B s ω)
    (fun _ => ((hBm t).sub (hBm s)).aemeasurable)).indepFun hij

/-- Pairs of copied increments are jointly independent of the entire common
natural past. This is the exact joint input used by vector canonical Itô. -/
theorem finiteBrownianCopy_joint_increment_indep {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (i j : ι) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω : ι → Ω => (finiteBrownianCopy B i t ω - finiteBrownianCopy B i s ω,
        finiteBrownianCopy B j t ω - finiteBrownianCopy B j s ω)) inferInstance)
      (finiteBrownianFiltration (ι := ι) B hBm s) (Measure.pi (fun _ : ι => P)) := by
  apply indep_of_indep_of_le_left (finiteBrownianVector_increment_indep_past P B hB hBm s t hst)
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun z : ι → ℝ => (z i, z j))
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) rfl

/-- Brownian paths lift to the scalar completed ambient basis without an
extra original measurability premise: AE measurability gives exactly completed
measurability. This does not construct the original scalar Brownian motion. -/
theorem scalarBrownian_completion_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (t : ℝ≥0) :
    Measurable (fun ω : NullMeasurableSpace Ω P => B t ω) :=
  (hB.aemeasurable t).nullMeasurable

/-- An actual supplied scalar Brownian motion remains Brownian on measure
completion even if the original evaluations were only AE measurable. -/
theorem scalarBrownian_isBrownianReal_completion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    IsBrownianReal (fun t (ω : NullMeasurableSpace Ω P) => B t ω) P.completion := by
  refine ⟨⟨fun I => ?_⟩, hB.cont⟩
  have hm : Measurable (fun ω : NullMeasurableSpace Ω P => I.restrict (B · ω)) :=
    Measurable.of_eval (fun i => scalarBrownian_completion_measurable P B hB i)
  refine ⟨hm.aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS, ← (hB.hasLaw I).map_eq,
    Measure.map_apply_of_aemeasurable (hB.hasLaw I).aemeasurable hS]
  rfl

end InterlacingDiffusions.Stochastic
