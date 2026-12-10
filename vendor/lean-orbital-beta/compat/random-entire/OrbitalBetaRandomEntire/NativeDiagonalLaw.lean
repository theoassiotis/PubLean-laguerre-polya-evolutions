module

public import OV.PureBoundaryContract
public import OrbitalBetaRandomEntire.StateAdapter
public import OrbitalBeta.Foundations.NaturalSeries

/-! Equality of the literal native theta-one scalar series law and the core
natural-order Gaussian/Gamma series law. No matrix-law theorem is used. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace OrbitalBetaRandomEntire
open OrbitalBeta.Draft OrbitalBeta.Foundations

theorem naturalSum_eq_conditional_tsum (f : ℕ → ℝ) :
    naturalSum f = ∑'[SummationFilter.conditional ℕ] k, f k := by
  have hsum (s : ℝ) : HasSum f s (SummationFilter.conditional ℕ) ↔
      Tendsto (fun n => ∑ k ∈ Finset.range n, f k) atTop (𝓝 s) := by
    simp only [HasSum, SummationFilter.conditional_filter_eq_map_range,
      tendsto_map'_iff, Function.comp_def]
  by_cases h : NaturalConverges f
  · exact ((hsum _).2 (tendsto_naturalSum h)).tsum_eq.symm
  · rw [naturalSum_eq_zero_of_not_converges h]
    exact (tsum_eq_zero_of_not_summable (fun hs =>
      h (by obtain ⟨s, hs⟩ := hs; exact ⟨s, (hsum s).1 hs⟩))).symm

private theorem indep_groups {ι α β : Type*} {μ : Measure (ι → ℝ)}
    (hi : iIndepFun (fun i (u : ι → ℝ) => u i) μ)
    (a : α → ι) (b : β → ι) (hab : Disjoint (Set.range a) (Set.range b)) :
    IndepFun (fun u k => u (a k)) (fun u k => u (b k)) μ := by
  have h := hi.indepFun_set (Set.range a) (Set.range b) hab (fun _ => by fun_prop)
  exact h.comp (φ := fun u k => u ⟨a k, Set.mem_range_self k⟩)
    (ψ := fun u k => u ⟨b k, Set.mem_range_self k⟩) (by fun_prop) (by fun_prop)

private def inputGroup (u : Option (Bool × ℕ) → ℝ) :
    ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) :=
  (u none, (fun k => u (some (true, k)), fun k => u (some (false, k))))

private theorem measurable_inputGroup : Measurable inputGroup := by
  unfold inputGroup
  fun_prop

private theorem map_inputGroup (ω : Omega) :
    (seriesInputLaw ⟨1, zero_lt_one⟩ ω).map inputGroup =
      (coordinateLaw ⟨1, zero_lt_one⟩ ω none).prod
        (OV.MatrixModel.gammaSequenceLaw.prod OV.MatrixModel.gammaSequenceLaw) := by
  let μ := seriesInputLaw ⟨1, zero_lt_one⟩ ω
  have hi := seriesInputLaw_iIndepFun ⟨1, zero_lt_one⟩ ω
  have hpm : IndepFun (fun u k => u (some (true, k)))
      (fun u k => u (some (false, k))) μ := by
    apply indep_groups hi
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    simp at h
  have hseq (sign : Bool) : μ.map (fun u k => u (some (sign, k))) =
      OV.MatrixModel.gammaSequenceLaw := by
    change (Measure.infinitePi (coordinateLaw ⟨1, zero_lt_one⟩ ω)).map _ = _
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun k => some (sign, k))
      (by intro i j h; simpa using h)]
    rfl
  have hpair : μ.map (fun u => ((fun k => u (some (true, k))),
      (fun k => u (some (false, k))))) =
      OV.MatrixModel.gammaSequenceLaw.prod OV.MatrixModel.gammaSequenceLaw := by
    rw [hpm.map_prod_eq_prod_map_map
      (Measurable.aemeasurable (Measurable.of_eval (fun _ => measurable_pi_apply _)))
      (Measurable.aemeasurable (Measurable.of_eval (fun _ => measurable_pi_apply _))), hseq, hseq]
  have hg : IndepFun (fun u => u none)
      (fun u => ((fun k => u (some (true, k))), (fun k => u (some (false, k))))) μ := by
    have h := indep_groups hi (fun _ : Unit => none) (fun k : Bool × ℕ => some k)
      (by rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, h⟩; simp at h)
    exact h.comp (_mγ := inferInstance) (_mγ' := inferInstance)
      (φ := fun u : Unit → ℝ => u ())
      (ψ := fun u => ((fun k => u (true, k)), (fun k => u (false, k))))
      (measurable_pi_apply ()) (by fun_prop)
  unfold inputGroup
  change μ.map _ = _
  rw [hg.map_prod_eq_prod_map_map
    ((measurable_pi_apply none).aemeasurable)
    ((Measurable.of_eval (fun k => measurable_pi_apply (some (true, k)))).prodMk
      (Measurable.of_eval (fun k => measurable_pi_apply (some (false, k))))).aemeasurable, hpair]
  rw [seriesInputLaw_map_eval]

private def affineInput (ω : OV.Parameters)
    (s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ))) :=
  (ω.gamma1 + Real.sqrt ω.gamma2 * s.1, s.2)

private theorem measurable_affineInput (ω : OV.Parameters) : Measurable (affineInput ω) := by
  unfold affineInput
  fun_prop

private theorem map_affineInput (ω : OV.Parameters) :
    OV.MatrixModel.diagonalInputLaw.map (affineInput ω) =
      (coordinateLaw ⟨1, zero_lt_one⟩ (ofParameters ω) none).prod
        (OV.MatrixModel.gammaSequenceLaw.prod OV.MatrixModel.gammaSequenceLaw) := by
  have hg : (gaussianReal 0 1).map (fun x => ω.gamma1 + Real.sqrt ω.gamma2 * x) =
      coordinateLaw ⟨1, zero_lt_one⟩ (ofParameters ω) none := by
    rw [show (fun x => ω.gamma1 + Real.sqrt ω.gamma2 * x) =
      (fun x => ω.gamma1 + x) ∘ (fun x => Real.sqrt ω.gamma2 * x) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one, gaussianReal_map_const_add, zero_add]
    congr 1
    apply Subtype.ext
    change (Real.sqrt ω.gamma2) ^ 2 = ω.gamma2 / 1
    simpa only [div_one] using Real.sq_sqrt ω.gamma2_nonneg
  rw [OV.MatrixModel.diagonalInputLaw]
  change Measure.map (Prod.map (fun x : ℝ => ω.gamma1 + Real.sqrt ω.gamma2 * x)
    (id : ((ℕ → ℝ) × (ℕ → ℝ)) → _)) _ = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id, hg]

private def reducedSeries (ω : OV.Parameters)
    (s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ))) : ℝ :=
  s.1 + OV.MatrixModel.centeredGammaSeries ω.pos s.2.1 -
    OV.MatrixModel.centeredGammaSeries ω.neg s.2.2

private theorem measurable_reducedSeries (ω : OV.Parameters) : Measurable (reducedSeries ω) := by
  exact ((measurable_fst.add
    ((OV.MatrixModel.measurable_centeredGammaSeries ω.pos).comp (by fun_prop))).sub
    ((OV.MatrixModel.measurable_centeredGammaSeries ω.neg).comp (by fun_prop)))

/-- The native literal Gaussian/conditional-Gamma series has exactly the core
finite diagonal law at theta one, with variance gamma2 and no reordering. -/
theorem native_diagonalSeries_law (ω : OV.Parameters) :
    OV.MatrixModel.diagonalInputLaw.map (OV.MatrixModel.diagonalSeries ω) =
      finiteDiagonalLaw ⟨1, zero_lt_one⟩ (ofParameters ω) := by
  have hcore : seriesValue (ofParameters ω) = reducedSeries ω ∘ inputGroup := by
    funext u
    simp only [seriesValue, reducedSeries, inputGroup, Function.comp_apply,
      centeredTerm, ofParameters, ↓reduceIte, Bool.false_eq_true,
      OV.MatrixModel.centeredGammaSeries, naturalSum_eq_conditional_tsum]
  change _ = (seriesInputLaw ⟨1, zero_lt_one⟩ (ofParameters ω)).map _
  rw [hcore, ← Measure.map_map (measurable_reducedSeries ω) measurable_inputGroup,
    map_inputGroup, ← map_affineInput,
    Measure.map_map (measurable_reducedSeries ω) (measurable_affineInput ω)]
  rfl

end OrbitalBetaRandomEntire
