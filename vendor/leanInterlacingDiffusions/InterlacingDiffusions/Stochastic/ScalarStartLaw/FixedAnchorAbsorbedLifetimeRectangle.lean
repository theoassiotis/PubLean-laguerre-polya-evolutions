module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedCDFRectangle
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeCDF
public import Mathlib.Order.Filter.Finite

/-! The actual absorbed lifetime CDF has nonnegative mixed rectangle
determinants on every ordered finite arrangement of interior thresholds. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)

open Classical in
/-- The inclusive full CDF evaluated at real thresholds, with the actual
closed lower half-line taken in EReal. -/
def absorbedRealCDF (t : ℝ≥0) (x y : ℝ) : ℝ :=
  if hx : x ∈ I then ((F.interior ⟨x,hx⟩).absorbedLaw t).real (Iic (y : EReal)) else 0

theorem absorbedRealCDF_apply {x : ℝ} (hx : x ∈ I) (t : ℝ≥0) (y : ℝ) :
    F.absorbedRealCDF t x y = ((F.interior ⟨x,hx⟩).absorbedLaw t).real (Iic (y : EReal)) := by
  simp only [absorbedRealCDF,dite_eq_left hx]

/-- The exact source grouped rectangle determinant for the actual absorbed
lifetime. Both finite compact endpoint atoms and the lifetime endpoint
trace enter the CDF. The corner rank hypotheses encode preservation
of the same interlacing order throughout the chosen rectangle. -/
theorem absorbedRealCDFRectangle_det_mem_Icc
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {m N : ℕ}
    (z : Fin N → I) (hz : Monotone (fun k => (z k).val)) (t : ℝ≥0)
    (r : Fin m ≃ α ⊕ β) (x : α → Fin N) (lY uY : β → Fin N)
    (lX uX : α → ℝ) (yp : β → ℝ)
    (hX : ∀ i, lX i ≤ uX i) (hY : ∀ i, lY i ≤ uY i)
    (hRank : ∀ s, StrictMono (flowCDFCornerIndices r x lY uY s))
    (hTarget : ∀ s, Monotone (flowCDFCornerThresholds r lX uX yp s))
    (hL : ∀ i, lX i ∈ I) (hU : ∀ i, uX i ∈ I) (hP : ∀ i, yp i ∈ I) :
    (flowCDFRectangleMatrix (flowRankShift (fun k => (r.symm k).val))
      (F.absorbedRealCDF t) (fun i => (z (x i)).val) lX uX
      (fun i => (z (lY i)).val) (fun i => (z (uY i)).val) yp).det ∈ Icc (0 : ℝ) 1 := by
  classical
  let f (k : ℕ) (v y : ℝ) : ℝ :=
    if hv : v ∈ I then (F.compactAbsorbedObservationLaw ⟨v,hv⟩ k t).real (Iic (y : EReal)) else 0
  let shift := flowRankShift (fun k => (r.symm k).val)
  let Z := fun i => (z i).val
  let M (q : ℝ → ℝ → ℝ) := flowCDFRectangleMatrix shift q (Z ∘ x) lX uX (Z ∘ lY) (Z ∘ uY) yp
  have hLim {v y : ℝ} (hv : v ∈ I) (hy : y ∈ I) :
      Tendsto (fun k => f k v y) atTop (𝓝 (F.absorbedRealCDF t v y)) := by
    simpa only [f,dite_eq_left hv,F.absorbedRealCDF_apply hv,compactAbsorbedObservationLaw] using
      (F.interior ⟨v,hv⟩).compactAbsorbedObservation_cdf_tendsto R hnull t
        (ne_of_gt (scalarAbsorbingLower_lt_coe R.isOpen hy))
  have hDet : Continuous (fun A : Matrix (α ⊕ β) (α ⊕ β) ℝ => A.det) := by fun_prop
  have hM : Tendsto (fun k => M (f k)) atTop (𝓝 (M (F.absorbedRealCDF t))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    rcases i with i | i <;> rcases j with j | j
    · exact (hLim (z (x i)).property (hU j)).sub (hLim (z (x i)).property (hL j))
    · exact (hLim (z (x i)).property (hP j)).sub tendsto_const_nhds
    · exact ((hLim (z (lY i)).property (hU j)).sub (hLim (z (lY i)).property (hL j))).sub
        ((hLim (z (uY i)).property (hU j)).sub (hLim (z (uY i)).property (hL j)))
    · exact ((hLim (z (lY i)).property (hP j)).sub tendsto_const_nhds).sub
        ((hLim (z (uY i)).property (hP j)).sub tendsto_const_nhds)
  apply isClosed_Icc.mem_of_tendsto ((hDet.tendsto (M (F.absorbedRealCDF t))).comp hM)
  have hStarts : ∀ᶠ k in atTop, ∀ i, startingStage E (z i) ≤ k :=
    eventually_all.mpr fun i => eventually_ge_atTop (startingStage E (z i))
  obtain ⟨k₀,hk₀⟩ := scalarInteriorHorizon_covers t
  have hTime : ∀ᶠ k in atTop, t ≤ scalarInteriorHorizon k :=
    (eventually_ge_atTop k₀).mono fun _ hk => hk₀.le.trans (scalarInteriorHorizon_monotone hk)
  have hContaining {v : ℝ} (hv : v ∈ I) : ∀ᶠ k in atTop, v ∈ Icc (E.lower k) (E.upper k) := by
    obtain ⟨n,hn⟩ := E.covers v hv
    exact (eventually_ge_atTop n).mono fun _ hk =>
      let h := stage_inside hk hn
      ⟨h.1.le,h.2.le⟩
  have hTargets : ∀ᶠ k in atTop, (∀ i, lX i ∈ Icc (E.lower k) (E.upper k)) ∧
      (∀ i, uX i ∈ Icc (E.lower k) (E.upper k)) ∧ (∀ i, yp i ∈ Icc (E.lower k) (E.upper k)) :=
    (eventually_all.mpr fun i => hContaining (hL i)).and
      ((eventually_all.mpr fun i => hContaining (hU i)).and (eventually_all.mpr fun i => hContaining (hP i)))
  filter_upwards [hStarts,hTime,hTargets] with k hk ht hInt
  let ι := Fin (N+1)
  let Q := constructedBrownianDriverMeasure ι
  let : IsProbabilityMeasure Q := constructedBrownianDriverMeasure_probability ι
  let h := constructedBrownianDrivers_contract ι
  let inc : Fin N ↪ ι := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  obtain ⟨A,C,hA,hC,hAC⟩ := E.outer_margin R.isOpen R.ordConnected k
  have hlu := (E.lower_initial k).trans (E.upper_initial k)
  obtain ⟨G⟩ := exists_constructed_regularCompactAbsorbedFamily ι 0 R
    A (E.lower k) (E.upper k) C c hA hlu hC hc hAC
  have hInside (i : Fin N) : Z i ∈ Icc (E.lower k) (E.upper k) :=
    let h := stage_inside (hk i) (mem_startingStage E (z i))
    ⟨h.1.le,h.2.le⟩
  have hMem (s : Finset (α ⊕ β)) (i : Fin m) :
      flowCDFCornerThresholds r lX uX yp s i ∈ Icc (E.lower k) (E.upper k) := by
    unfold flowCDFCornerThresholds
    cases hri : r i with
    | inl j =>
      by_cases hj : j ∈ s.toLeft
      · simpa only [Function.comp_apply,hri,Sum.elim_inl,Finset.piecewise,ite_eq_left hj] using hInt.1 j
      · simpa only [Function.comp_apply,hri,Sum.elim_inl,Finset.piecewise,ite_eq_right hj] using hInt.2.1 j
    | inr j => simpa only [Function.comp_apply,hri,Sum.elim_inr] using hInt.2.2 j
  have hCDF (i : Fin N) (y : ℝ) : f k (Z i) y = fullScalarCDF G.fullLaw t (Z i) y := by
    change (if hv : (z i).val ∈ I then (F.compactAbsorbedObservationLaw ⟨(z i).val,hv⟩ k t).real
      (Iic (y : EReal)) else 0) = _
    rw [dite_eq_left (z i).property,Subtype.eta]
    rw [F.compactAbsorbedObservationLaw_eq G R hnull (fun N _ hN => h.2.2.2.2.2 N hN)
      (inc i) (z i) (hk i) t ht]
    have he : Real.toEReal ⁻¹' Iic (y : EReal) = Iic y := by
      ext v
      exact EReal.coe_le_coe_iff
    rw [fullScalarCDF,Measure.real,Measure.real,
      Measure.map_apply continuous_coe_real_ereal.measurable measurableSet_Iic,he]
  have hMat : M (f k) = M (fullScalarCDF G.fullLaw t) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [M,flowCDFRectangleMatrix,flowCDFColumnDifferences,Sum.elim_inl,Sum.elim_inr,
        Function.comp_apply,hCDF]
  change (M (f k)).det ∈ Icc (0 : ℝ) 1
  rw [hMat]
  rw [show (M (fullScalarCDF G.fullLaw t)).det = _ from
    G.coalescingCDFRectangle_eq_probability inc Z hz hlu.le hInside t r x lY uY lX uX yp
      hX hY hRank hTarget hMem]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
