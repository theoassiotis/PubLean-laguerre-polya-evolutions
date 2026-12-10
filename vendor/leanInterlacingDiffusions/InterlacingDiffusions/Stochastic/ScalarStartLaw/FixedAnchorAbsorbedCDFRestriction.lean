module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCDFRestriction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedPhysicalLaw
public import Mathlib.Order.CompleteLatticeIntervals

/-! The actual physical compact absorbing system supplies the CDF at every
ordered restriction of one finite common sample. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- Every coalesced value at a fixed time is one of the free values. -/
theorem coalescingPaths_mem_of_free_mem {Ω : Type*} {n : ℕ}
    (X : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) {S : Set ℝ}
    (hS : ∀ i, X i t ω ∈ S) (i : Fin n) :
    coalescingPaths X t ω i ∈ S := by
  have hM (k : ℕ) (hk : k < n) :
      priorityCoalescingPath (finiteFreePathExtension X) t k t ω ∈ S := by
    induction k with
    | zero => simpa only [priorityCoalescingPath,finiteFreePathExtension,dite_eq_left hk] using hS ⟨0,hk⟩
    | succ k ih =>
      classical
      simp only [priorityCoalescingPath,mergeSecondPath]
      split
      · exact ih (Nat.lt_of_succ_lt hk)
      · simpa only [finiteFreePathExtension,dite_eq_left hk] using hS ⟨k+1,hk⟩
  exact hM i.val i.isLt

namespace Stochastic.ScalarStartLaw.RegularCompactAbsorbedFamily

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {l u : ℝ}
    (G : RegularCompactAbsorbedFamily P B hB ℱ hBa hind a b l u)

theorem fullScalarCDF_eq_one_at_upper (j : ι) (t : ℝ≥0)
    {x : ℝ} (hx : x ∈ Icc l u) : fullScalarCDF G.fullLaw t x u = 1 := by
  have hM : Measurable (G.path j x t) := ((G.adapted j x t).mono (ℱ.le t)).measurable
  rw [fullScalarCDF,G.fullLaw_eq j,Measure.real,Measure.map_apply hM measurableSet_Iic]
  have hs : G.path j x t ⁻¹' Iic u = univ :=
    Set.eq_univ_of_forall fun ω => (G.support j x hx t ω).2
  simp only [hs,measure_univ,ENNReal.toReal_one]

/-- Every ordered restriction has the original coalescing CDF, with the
actual compact upper endpoint providing a full-mass terminal constraint. -/
theorem restricted_coalescingCDF
    {m N : ℕ} (j : Fin N ↪ ι) (x : Fin N → ℝ) (hx : Monotone x)
    (hlu : l ≤ u) (hxm : ∀ i, x i ∈ Icc l u) (t : ℝ≥0)
    (e : Fin m ↪o Fin N) (v : Fin m → ℝ) (hvm : ∀ i, v i ∈ Icc l u)
    (hv : Monotone v) :
    coalescingCDFDet (fullScalarCDF G.fullLaw t) (x ∘ e) v =
      P.real {ω | ∀ i, coalescingPaths (fun k => G.path (j k) (x k)) t ω (e i) ≤ v i} := by
  let : Fact (l ≤ u) := ⟨hlu⟩
  let X := fun k => G.path (j k) (x k)
  let Y (k : Fin N) (ω : Ω) : Icc l u := ⟨coalescingPaths X t ω k,
    coalescingPaths_mem_of_free_mem X t ω (fun i => G.support (j i) (x i) (hxm i) t ω) k⟩
  let f (k : Fin N) (w : Icc l u) := fullScalarCDF G.fullLaw t (x k) w.val
  let w (i : Fin m) : Icc l u := ⟨v i,hvm i⟩
  have hTop (i : Fin N) : f i ⊤ = 1 := G.fullScalarCDF_eq_one_at_upper (j i) t (hxm i)
  have hM : ∀ᵐ ω ∂P, Monotone (fun i => Y i ω) := Eventually.of_forall fun ω =>
    coalescingPaths_monotone X (fun k => G.continuous_path (j k) (x k)) ω
      (fun i k hik => by simpa only [X,G.initial] using hx hik) t
  have hLaw (s : Fin N → Icc l u) (hs : Monotone s) :
      rankCDFDet f s = P.real {ω | ∀ i, Y i ω ≤ s i} :=
    G.coalescingCDF N j x (fun i => (s i).val) t hx (fun _ _ hij => hs hij)
  have hw : Monotone w := fun _ _ hij => hv hij
  exact rankCDFDet_restrict_ordered_sample f hTop Y hM hLaw e w hw

end Stochastic.ScalarStartLaw.RegularCompactAbsorbedFamily
end InterlacingDiffusions
