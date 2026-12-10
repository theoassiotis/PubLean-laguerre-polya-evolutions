module

public import OrbitalBetaRandomEntire.CoherenceAdapter

/-! Native coherent row families have actual coherent interlacing-array
extensions, constructed using the checked orbital-beta extension. No newer
Mathlib Kolmogorov extension or native infinite-law input is imported. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace OrbitalBetaRandomEntire
open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

/-- Reverse only the nesting of finite row products, preserving each row's
decreasing coordinate convention and deleting no nonempty row. -/
def nativeRowsToPrefix : (N : ℕ) → OV.Orbital.Rows N → OrbitalPrefix N
  | 0, _ => ()
  | N+1, r => (nativeRowsToPrefix N r.2, ofTuple r.1)

def prefixToNativeRows : (N : ℕ) → OrbitalPrefix N → OV.Orbital.Rows N
  | 0, _ => zeroNativeArray.row 0
  | N+1, p => (toTuple p.2, prefixToNativeRows N p.1)

theorem prefixToNativeRows_nativeRowsToPrefix : ∀ N (r : OV.Orbital.Rows N),
    prefixToNativeRows N (nativeRowsToPrefix N r) = r := by
  intro N
  induction N with
  | zero => intro r; exact Subsingleton.elim _ _
  | succ N ih =>
      intro r
      simp only [prefixToNativeRows, nativeRowsToPrefix, toTuple_ofTuple, ih]

theorem nativeRowsToPrefix_prefixToNativeRows : ∀ N (p : OrbitalPrefix N),
    nativeRowsToPrefix N (prefixToNativeRows N p) = p := by
  intro N
  induction N with
  | zero => intro p; exact Unit.ext _ _
  | succ N ih =>
      intro p
      simp only [nativeRowsToPrefix, prefixToNativeRows, ofTuple_toTuple, ih]

theorem measurable_nativeRowsToPrefix : ∀ N, Measurable (nativeRowsToPrefix N)
  | 0 => measurable_const
  | N+1 => ((measurable_nativeRowsToPrefix N).comp measurable_snd).prodMk
      ((measurable_ofTuple (N+1)).comp measurable_fst)

theorem measurable_prefixToNativeRows : ∀ N, Measurable (prefixToNativeRows N)
  | 0 => measurable_const
  | N+1 => ((measurable_toTuple (N+1)).comp measurable_snd).prodMk
      ((measurable_prefixToNativeRows N).comp measurable_fst)

def nativeRowsPrefixEquiv (N : ℕ) : OV.Orbital.Rows N ≃ᵐ OrbitalPrefix N where
  toFun := nativeRowsToPrefix N
  invFun := prefixToNativeRows N
  left_inv := prefixToNativeRows_nativeRowsToPrefix N
  right_inv := nativeRowsToPrefix_prefixToNativeRows N
  measurable_toFun := measurable_nativeRowsToPrefix N
  measurable_invFun := measurable_prefixToNativeRows N

theorem nativeRowsToPrefix_ofArray : ∀ N (a : OV.InterlacingArray),
    nativeRowsToPrefix N (OV.Orbital.Rows.ofArray N a) = arrayRowsPrefix N (forgetArray a) := by
  intro N
  induction N with
  | zero => intro a; rfl
  | succ N ih =>
      intro a
      simp only [nativeRowsToPrefix, OV.Orbital.Rows.ofArray, arrayRowsPrefix, ih]
      rfl

/-- Actual finite orbital kernels agree under the finite-row equivalence.
The native empty row is handled by its probability normalization. -/
theorem native_orbitalKernel_map_prefix (t : PositiveTheta) : ∀ n (b : OV.Tuple (n+1)),
    (OV.Orbital.orbitalKernel t.val t.property (n+1) b).map (nativeRowsToPrefix (n+1)) =
      finiteOrbital (dixonAnderson (.finite t)) n (ofTuple b) := by
  intro n
  induction n with
  | zero =>
      intro b
      have := OV.Orbital.orbitalKernel_isMarkovKernel t.val t.property 0
      have := OV.Orbital.dixonAndersonKernel_isMarkovKernel 0 t.val t.property
      have : IsMarkovKernel (OV.Orbital.orbitalKernel t.val t.property 0 ∘ₖ
          OV.Orbital.dixonAndersonKernel 0 t.val t.property) := by infer_instance
      rw [OV.Orbital.orbitalKernel_succ_apply, Measure.map_map
        (measurable_nativeRowsToPrefix 1) measurable_prodMk_left, finiteOrbital_zero]
      change Measure.map (fun _ : OV.Orbital.Rows 0 => ((), ofTuple b)) _ = _
      simp only [Measure.map_const, measure_univ, one_smul]
  | succ n ih =>
      intro b
      have hm :
          (((OV.Orbital.orbitalKernel t.val t.property (n+1)) ∘ₖ
              OV.Orbital.dixonAndersonKernel (n+1) t.val t.property) b).map
                (nativeRowsToPrefix (n+1)) =
          (finiteOrbital (dixonAnderson (.finite t)) n ∘ₖ
            dixonAnderson (.finite t) n) (ofTuple b) := by
        rw [Kernel.comp_apply, Measure.map_bind (Kernel.aemeasurable _)
          (measurable_nativeRowsToPrefix (n+1)).aemeasurable]
        simp_rw [ih]
        rw [Kernel.comp_apply, ← native_dixonAnderson_map_ofTuple t n b,
          Measure.bind_map (measurable_ofTuple (n+1)).aemeasurable (Kernel.aemeasurable _)]
      rw [OV.Orbital.orbitalKernel_succ_apply, Measure.map_map
        (measurable_nativeRowsToPrefix (n+2)) measurable_prodMk_left,
        finiteOrbital_succ_apply]
      change Measure.map (fun r => (nativeRowsToPrefix (n+1) r, ofTuple b)) _ = _
      rw [show (fun r => (nativeRowsToPrefix (n+1) r, ofTuple b)) =
        (fun p => (p, ofTuple b)) ∘ nativeRowsToPrefix (n+1) from rfl,
        ← Measure.map_map measurable_prodMk_right (measurable_nativeRowsToPrefix (n+1)), hm]

theorem native_finiteLaw_map_prefix (t : PositiveTheta) (n : ℕ)
    (ν : ProbabilityMeasure (OV.Tuple (n+1))) :
    (OV.Orbital.finiteLaw t.val t.property (n+1) ν).map (nativeRowsToPrefix (n+1)) =
      finiteOrbital (dixonAnderson (.finite t)) n ∘ₘ
        (ν : Measure (OV.Tuple (n+1))).map ofTuple := by
  rw [OV.Orbital.finiteLaw, Measure.map_bind (Kernel.aemeasurable _)
    (measurable_nativeRowsToPrefix (n+1)).aemeasurable]
  rw [Measure.bind_map (measurable_ofTuple (n+1)).aemeasurable (Kernel.aemeasurable _)]
  apply Measure.bind_congr_right
  exact ae_of_all _ (native_orbitalKernel_map_prefix t n)

theorem native_rowsLaw_map_prefix (M : ProbabilityMeasure OV.InterlacingArray) (n : ℕ) :
    ((M : Measure OV.InterlacingArray).map (OV.Orbital.Rows.ofArray (n+1))).map
        (nativeRowsToPrefix (n+1)) =
      (forgetLaw M : Measure Array).map (arrayPrefix n) := by
  rw [Measure.map_map (measurable_nativeRowsToPrefix (n+1))
    (OV.Orbital.Rows.measurable_ofArray (n+1)), forgetLaw_coe,
    Measure.map_map (measurable_arrayPrefix n) measurable_forgetArray]
  congr 1
  funext a
  exact (nativeRowsToPrefix_ofArray (n+1) a).trans (arrayRowsPrefix_succ_eq n _)

 
def nativeRowMarginals (ν : ∀ N, ProbabilityMeasure (OV.Tuple N)) : RowMarginals :=
  fun n => (ν (n+1)).map ofTuple

theorem nativeRowMarginals_backward (t : PositiveTheta)
    (ν : ∀ N, ProbabilityMeasure (OV.Tuple N))
    (hν : OV.Orbital.CoherentRows t.val t.property ν) :
    BackwardMarginals (dixonAnderson (.finite t)) (nativeRowMarginals ν) := by
  intro n
  have h := congrArg (fun μ : Measure (OV.Tuple (n+1)) => μ.map (ofTuple : OV.Tuple (n+1) → Row (n+1)))
    (hν (n+1))
  rw [Measure.map_bind (Kernel.aemeasurable _)
    (measurable_ofTuple (n+1)).aemeasurable] at h
  simp_rw [native_dixonAnderson_map_ofTuple] at h
  change (ν (n+1) : Measure (OV.Tuple (n+1))).map ofTuple =
    dixonAnderson (.finite t) n ∘ₘ (ν (n+2) : Measure (OV.Tuple (n+2))).map ofTuple
  rw [Measure.bind_map (measurable_ofTuple (n+2)).aemeasurable (Kernel.aemeasurable _)]
  exact h.symm




def nativeRowExtension (t : PositiveTheta) (ν : ∀ N, ProbabilityMeasure (OV.Tuple N))
    (_hν : OV.Orbital.CoherentRows t.val t.property ν) : ProbabilityMeasure OV.InterlacingArray :=
  (orbitalBetaExtension (.finite t) (nativeRowMarginals ν)).map packArray

theorem forgetLaw_nativeRowExtension (t : PositiveTheta)
    (ν : ∀ N, ProbabilityMeasure (OV.Tuple N))
    (hν : OV.Orbital.CoherentRows t.val t.property ν) :
    forgetLaw (nativeRowExtension t ν hν) = orbitalBetaExtension (.finite t) (nativeRowMarginals ν) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map forgetArray
    ((orbitalBetaExtension (.finite t) (nativeRowMarginals ν) : Measure Array).map packArray) = _
  rw [Measure.map_map measurable_forgetArray measurable_packArray]
  calc
    _ = (orbitalBetaExtension (.finite t) (nativeRowMarginals ν) : Measure Array).map id := by
      apply Measure.map_congr
      filter_upwards [orbitalBetaExtension_ae_interlaces (.finite t) (nativeRowMarginals ν)
        (nativeRowMarginals_backward t ν hν)] with a ha
      exact forgetArray_packArray a ha
    _ = _ := Measure.map_id

/-- Every raw native row, including the empty row, has exactly the prescribed law. -/
theorem nativeRowExtension_rowLaw (t : PositiveTheta)
    (ν : ∀ N, ProbabilityMeasure (OV.Tuple N))
    (hν : OV.Orbital.CoherentRows t.val t.property ν) (N : ℕ) :
    OV.Orbital.rowLaw (nativeRowExtension t ν hν) N = ν N := by
  apply ProbabilityMeasure.toMeasure_injective
  cases N with
  | zero => exact OV.Orbital.tupleZero_probability_unique _ _
  | succ n =>
      change (((orbitalBetaExtension (.finite t) (nativeRowMarginals ν) : Measure Array).map packArray).map
        (fun a : OV.InterlacingArray => a.row (n+1))) = _
      rw [Measure.map_map (OV.InterlacingArray.measurable_row (n+1)) measurable_packArray]
      have heq : (fun a : Array => (packArray a).row (n+1)) =ᵐ[
          (orbitalBetaExtension (.finite t) (nativeRowMarginals ν) : Measure Array)]
          (fun a => toTuple (a n)) := by
        filter_upwards [orbitalBetaExtension_ae_interlaces (.finite t) (nativeRowMarginals ν)
          (nativeRowMarginals_backward t ν hν)] with a ha
        rw [packArray_eq a ha]
        rfl
      change Measure.map (fun a : Array => (packArray a).row (n+1)) _ = _
      rw [Measure.map_congr heq]
      change Measure.map (toTuple ∘ (fun a : Array => a n)) _ = _
      rw [← Measure.map_map (g := (toTuple : Row (n+1) → OV.Tuple (n+1)))
        (f := fun a : Array => a n) (measurable_toTuple (n+1)) (measurable_pi_apply n),
        orbitalBetaExtension_row (.finite t) (nativeRowMarginals ν) (nativeRowMarginals_backward t ν hν)]
      change Measure.map toTuple (Measure.map ofTuple (ν (n+1) : Measure (OV.Tuple (n+1)))) = _
      rw [Measure.map_map (measurable_toTuple (n+1)) (measurable_ofTuple (n+1))]
      simpa only [Function.comp_def, toTuple_ofTuple] using
        (Measure.map_id' (μ := (ν (n+1) : Measure (OV.Tuple (n+1)))))

/-- The actual packed extension satisfies the ORIGINAL native finite-orbital
factorization at every rank. No native coherence premise is assumed. -/
theorem nativeRowExtension_coherent (t : PositiveTheta)
    (ν : ∀ N, ProbabilityMeasure (OV.Tuple N))
    (hν : OV.Orbital.CoherentRows t.val t.property ν) :
    OV.Orbital.CoherentArrayLaw t.val t.property (nativeRowExtension t ν hν) := by
  apply (OV.Orbital.coherentArrayLaw_iff_positive t.val t.property _).mpr
  intro N hN
  cases N with
  | zero => omega
  | succ n =>
      rw [nativeRowExtension_rowLaw]
      apply (nativeRowsPrefixEquiv (n+1)).measurableEmbedding.map_injective
      change (((nativeRowExtension t ν hν : Measure OV.InterlacingArray).map
          (OV.Orbital.Rows.ofArray (n+1))).map (nativeRowsToPrefix (n+1))) =
        (OV.Orbital.finiteLaw t.val t.property (n+1) (ν (n+1))).map (nativeRowsToPrefix (n+1))
      rw [native_rowsLaw_map_prefix, forgetLaw_nativeRowExtension,
        orbitalBetaExtension_prefix (.finite t) (nativeRowMarginals ν) (nativeRowMarginals_backward t ν hν),
        native_finiteLaw_map_prefix]
      rfl

theorem packArray_forgetArray (a : OV.InterlacingArray) : packArray (forgetArray a) = a := by
  rw [packArray_eq (forgetArray a) (forgetArray_interlaces a), toInterlacingArray_forgetArray]

theorem forgetLaw_injective : Function.Injective forgetLaw := by
  intro M P h
  apply ProbabilityMeasure.toMeasure_injective
  have he := congrArg (fun μ : Draft.Law => (μ : Measure Array).map packArray) h
  simp only [forgetLaw_coe] at he
  rw [Measure.map_map measurable_packArray measurable_forgetArray,
    Measure.map_map measurable_packArray measurable_forgetArray] at he
  have hfun : packArray ∘ forgetArray = id := funext packArray_forgetArray
  simpa only [hfun, Measure.map_id] using he

/-- Uniqueness uses actual coherence, not merely agreement of row marginals. -/
theorem nativeRowExtension_unique (t : PositiveTheta)
    (ν : ∀ N, ProbabilityMeasure (OV.Tuple N))
    (hν : OV.Orbital.CoherentRows t.val t.property ν)
    (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw t.val t.property M)
    (hrows : ∀ N, OV.Orbital.rowLaw M N = ν N) :
    M = nativeRowExtension t ν hν := by
  apply forgetLaw_injective
  rw [forgetLaw_nativeRowExtension]
  apply coherent_law_ext (.finite t) _ _ (coherent_forgetLaw t M hM)
    (orbitalBetaExtension_coherent (.finite t) (nativeRowMarginals ν) (nativeRowMarginals_backward t ν hν))
  intro n
  rw [orbitalBetaExtension_row (.finite t) (nativeRowMarginals ν) (nativeRowMarginals_backward t ν hν)]
  have he := congrArg (fun μ : ProbabilityMeasure (OV.Tuple (n+1)) =>
    (μ : Measure (OV.Tuple (n+1))).map (ofTuple : OV.Tuple (n+1) → Row (n+1))) (hrows (n+1))
  change Measure.map (fun a : Array => a n)
      (Measure.map forgetArray (M : Measure OV.InterlacingArray)) =
    (ν (n+1) : Measure (OV.Tuple (n+1))).map ofTuple
  rw [Measure.map_map (measurable_pi_apply n) measurable_forgetArray]
  change Measure.map ofTuple (Measure.map (fun a : OV.InterlacingArray => a.row (n+1))
    (M : Measure OV.InterlacingArray)) = _ at he
  rw [Measure.map_map (measurable_ofTuple (n+1)) (OV.InterlacingArray.measurable_row (n+1))] at he
  exact he

/-- A native coherent row family has one and only one actual native
coherent-array probability-law realization, with all raw ranks supplied. -/
theorem existsUnique_native_coherent_rowLaw (t : PositiveTheta)
    (ν : ∀ N, ProbabilityMeasure (OV.Tuple N))
    (hν : OV.Orbital.CoherentRows t.val t.property ν) :
    ∃! M : ProbabilityMeasure OV.InterlacingArray,
      OV.Orbital.CoherentArrayLaw t.val t.property M ∧ ∀ N, OV.Orbital.rowLaw M N = ν N := by
  refine ⟨nativeRowExtension t ν hν,
    ⟨nativeRowExtension_coherent t ν hν, nativeRowExtension_rowLaw t ν hν⟩, ?_⟩
  intro M hM
  exact nativeRowExtension_unique t ν hν M hM.1 hM.2

end OrbitalBetaRandomEntire
