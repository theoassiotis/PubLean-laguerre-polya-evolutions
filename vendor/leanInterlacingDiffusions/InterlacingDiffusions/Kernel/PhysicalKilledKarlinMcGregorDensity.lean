module

public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorMarkovLaw
public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorCemetery
import Mathlib.Tactic

/-! Interior product densities of actual full scalar laws, retaining every
endpoint atom outside the scalar interior. These are conditional measure
adapters; no scalar density or endpoint classification is constructed here. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology CompactlySupported
namespace InterlacingDiffusions

/-- All terminal coordinates lie in the scalar interior. -/
def scalarInteriorProduct (I : Set ℝ) (n : ℕ) : Set (Fin n → ℝ) := {y | ∀ i, y i ∈ I}

lemma scalarInteriorProduct_eq_pi (I : Set ℝ) (n : ℕ) :
    scalarInteriorProduct I n = Set.univ.pi (fun _ : Fin n => I) := by
  ext y
  simp only [scalarInteriorProduct,mem_ofPred_eq,mem_univ_pi]

lemma isOpen_scalarInteriorProduct {I : Set ℝ} (hI : IsOpen I) (n : ℕ) :
    IsOpen (scalarInteriorProduct I n) := by
  simp only [scalarInteriorProduct,ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact hI.preimage (continuous_apply i)

lemma measurableSet_scalarInteriorProduct {I : Set ℝ} (hI : MeasurableSet I) (n : ℕ) :
    MeasurableSet (scalarInteriorProduct I n) := by
  rw [scalarInteriorProduct_eq_pi]
  exact MeasurableSet.univ_pi fun _ => hI

/-- The strict interior terminal chamber, with every physical endpoint removed. -/
def interiorStrictChamber (I : Set ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  strictChamber n ∩ scalarInteriorProduct I n

lemma isOpen_interiorStrictChamber {I : Set ℝ} (hI : IsOpen I) (n : ℕ) :
    IsOpen (interiorStrictChamber I n) :=
  (isOpen_strictChamber n).inter (isOpen_scalarInteriorProduct hI n)

/-- Actual full product law restricted to the interior product has exactly the
product of its scalar restrictions. Atoms outside I are retained in the full
law and removed only by this explicitly displayed restriction. -/
theorem independent_terminal_restrict_eq_interiorProductDensity {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → Fin n → ℝ) (q : Fin n → Measure ℝ) [∀ i, SigmaFinite (q i)]
    (μ : Measure ℝ) [SigmaFinite μ] (I : Set ℝ)
    (p : Fin n → ℝ → ℝ) (hp : ∀ i, Measurable (p i))
    (hY : ∀ i, AEMeasurable (fun ω => Y ω i) P)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => Y ω i) P)
    (hmarg : ∀ i, P.map (fun ω => Y ω i) = q i)
    (hdensity : ∀ i, (q i).restrict I = (μ.restrict I).withDensity (fun a => ENNReal.ofReal (p i a))) :
    (P.map Y).restrict (scalarInteriorProduct I n) =
      (Measure.pi (fun _ : Fin n => μ.restrict I)).withDensity
        (fun y => ∏ i, ENNReal.ofReal (p i (y i))) := by
  have hprob (i : Fin n) : IsProbabilityMeasure (q i) := by
    rw [← hmarg i]
    exact Measure.isProbabilityMeasure_map_iff (hY i) |>.mpr inferInstance
  have hfinite (i : Fin n) : IsFiniteMeasure ((μ.restrict I).withDensity (fun a => ENNReal.ofReal (p i a))) := by
    rw [← hdensity i]
    infer_instance
  let := hfinite
  rw [independent_terminal_map_eq_product P Y q hY hind hmarg,scalarInteriorProduct_eq_pi,
    Measure.restrict_pi_pi]
  simp_rw [hdensity]
  exact pi_withDensity_scalar (μ.restrict I) _ (fun i => (hp i).ennreal_ofReal)

/-- Interior density of a finite full law is integrable over the actual
restricted scalar reference measure, without any interior mass-one premise. -/
theorem integrable_interior_scalarDensity (q μ : Measure ℝ) [IsFiniteMeasure q]
    (I : Set ℝ) (hI : MeasurableSet I) (p : ℝ → ℝ) (hp : Measurable p)
    (hpos : ∀ a ∈ I, 0 ≤ p a)
    (hdensity : q.restrict I = (μ.restrict I).withDensity (fun a => ENNReal.ofReal (p a))) :
    Integrable p (μ.restrict I) := by
  have : IsFiniteMeasure ((μ.restrict I).withDensity (fun a => ENNReal.ofReal (p a))) := by
    rw [← hdensity]
    infer_instance
  have hh := (integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp
      (integrable_const (μ := (μ.restrict I).withDensity (fun a => ENNReal.ofReal (p a))) (1 : ℝ))
  apply hh.congr
  filter_upwards [ae_restrict_mem hI] with a ha
  simp only [ENNReal.toReal_ofReal (hpos a ha),smul_eq_mul,mul_one]

/-- Actual independent full-law integration against a test supported in I^n.
The right side uses only the interior scalar densities; endpoint atoms vanish
because the test itself is zero there. -/
theorem independent_terminal_integral_interiorProductDensity {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → Fin n → ℝ) (q : Fin n → Measure ℝ) [∀ i, SigmaFinite (q i)]
    (μ : Measure ℝ) [SigmaFinite μ] (I : Set ℝ) (hI : MeasurableSet I)
    (p : Fin n → ℝ → ℝ) (hp : ∀ i, Measurable (p i)) (hpos : ∀ i a, a ∈ I → 0 ≤ p i a)
    (hY : ∀ i, AEMeasurable (fun ω => Y ω i) P)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => Y ω i) P)
    (hmarg : ∀ i, P.map (fun ω => Y ω i) = q i)
    (hdensity : ∀ i, (q i).restrict I = (μ.restrict I).withDensity (fun a => ENNReal.ofReal (p i a)))
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F)
    (hsupport : Function.support F ⊆ scalarInteriorProduct I n) :
    (∫ ω, F (Y ω) ∂P) =
      ∫ y, (∏ i, p i (y i)) * F y ∂Measure.pi (fun _ : Fin n => μ.restrict I) := by
  rw [← integral_map (AEMeasurable.of_eval hY) hF.aestronglyMeasurable]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := scalarInteriorProduct I n)
    (fun y hy => Function.notMem_support.mp (fun h => hy (hsupport h)))]
  rw [independent_terminal_restrict_eq_interiorProductDensity P Y q μ I p hp hY hind hmarg hdensity]
  have hd : Measurable (fun y : Fin n → ℝ => ∏ i, ENNReal.ofReal (p i (y i))) :=
    Finset.measurable_prod _ (fun i _ => (hp i).ennreal_ofReal.comp (measurable_pi_apply i))
  have hfin : ∀ᵐ y : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => μ.restrict I),
      (∏ i, ENNReal.ofReal (p i (y i))) < ∞ :=
    Eventually.of_forall fun y => ENNReal.prod_lt_top (fun i _ => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul hd hfin]
  have hcoord (i : Fin n) : ∀ᵐ y : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => μ.restrict I), y i ∈ I := by
    apply ae_iff.mpr
    change (Measure.pi (fun _ : Fin n => μ.restrict I)) (Function.eval i ⁻¹' Iᶜ) = 0
    apply Measure.pi_eval_preimage_null
    simp only [Measure.restrict_apply hI.compl,compl_inter_self,measure_empty]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hcoord] with y hy
  simp only [ENNReal.toReal_prod,ENNReal.toReal_ofReal (hpos _ _ (hy _)),smul_eq_mul]

end InterlacingDiffusions
