module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedPhysicalLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling

/-! The compact conservative determinant bound transfers to the actual
capped observations in a common exhaustion of the physical interval. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The same coalescing determinant for closed lower half-lines on EReal. -/
def absorbedCDFDetOfLaws {n : ℕ} (μ : Fin n → Measure EReal) (v : Fin n → EReal) : ℝ :=
  Matrix.det (fun i j => (μ i).real (Iic (v j)) - if i < j then 1 else 0 :
    Matrix (Fin n) (Fin n) ℝ)

private def clampAbsorbedThreshold (l u : ℝ) (v : EReal) : ℝ :=
  (max ((l - 1 : ℝ) : EReal) (min ((u + 1 : ℝ) : EReal) v)).toReal

private theorem coe_clampAbsorbedThreshold {l u : ℝ} (hlu : l ≤ u) (v : EReal) :
    (clampAbsorbedThreshold l u v : EReal) =
      max ((l - 1 : ℝ) : EReal) (min ((u + 1 : ℝ) : EReal) v) := by
  apply EReal.coe_toReal
  · have hle : max ((l - 1 : ℝ) : EReal) (min ((u + 1 : ℝ) : EReal) v) ≤
        ((u + 1 : ℝ) : EReal) :=
      max_le (EReal.coe_le_coe (by linarith)) (min_le_left _ _)
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  · exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_max_left _ _)

private theorem clampAbsorbedThreshold_monotone {l u : ℝ} (hlu : l ≤ u) :
    Monotone (clampAbsorbedThreshold l u) := by
  intro v w hvw
  apply EReal.coe_le_coe_iff.mp
  rw [coe_clampAbsorbedThreshold hlu,coe_clampAbsorbedThreshold hlu]
  exact max_le_max_left _ (min_le_min_left _ hvw)

private theorem le_clampAbsorbedThreshold_iff {l u z : ℝ} (hlu : l ≤ u) (hz : z ∈ Icc l u)
    (v : EReal) : z ≤ clampAbsorbedThreshold l u v ↔ (z : EReal) ≤ v := by
  rw [← EReal.coe_le_coe_iff,coe_clampAbsorbedThreshold hlu,le_max_iff,le_min_iff]
  have hl : ¬ (z : EReal) ≤ ((l - 1 : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    linarith [hz.1]
  have hu : (z : EReal) ≤ ((u + 1 : ℝ) : EReal) := EReal.coe_le_coe (by linarith [hz.2])
  simp only [hl,false_or,hu,true_and]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

namespace LifetimeScalarKernelFamily

variable (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)

/-- Full EReal law of the actual stopped observation from the start-specific
prefix. For late stages its spatial domain is the common compact stage. -/
def compactAbsorbedObservationLaw (x : I) (k : ℕ) (t : ℝ≥0) : Measure EReal :=
  Measure.map (fun ω => ((F.interior x).compactAbsorbedObservation k t ω : EReal)) P

/-- A cofinal compact observation has the same full law on any physical
compact absorbing basis, retaining its actual exit value. -/
theorem compactAbsorbedObservationLaw_eq
    {ι Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {D : ι → ℝ≥0 → Ω' → ℝ} {hD : ∀ i, IsBrownianReal (D i) Q}
    {𝒢 : Filtration ℝ≥0 mΩ'} {hDa : ∀ i, StronglyAdapted 𝒢 (D i)}
    {hindD : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => D i t ω - D i s ω) inferInstance) (𝒢 s) Q}
    {k : ℕ} (G : RegularCompactAbsorbedFamily Q D hD 𝒢 hDa hindD a b (E.lower k) (E.upper k))
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hnullQ : ∀ N : Set Ω', MeasurableSet N → Q N = 0 → MeasurableSet[𝒢 0] N)
    (i : ι) (x : I) (hk : startingStage E x ≤ k)
    (t : ℝ≥0) (ht : t ≤ scalarInteriorHorizon k) :
    F.compactAbsorbedObservationLaw x k t = Measure.map Real.toEReal (G.fullLaw t x.val) := by
  let K := F.interior x
  let T := scalarInteriorHorizon k
  have hT := scalarInteriorHorizon_pos k
  obtain ⟨A,C,hA,hC,hI⟩ := E.outer_margin R.isOpen R.ordConnected k
  have hx := stage_inside hk (mem_startingStage E x)
  obtain ⟨S,hS,DS,hDS⟩ := G.genuine_prefix i x.val hx.1 hx.2 T hT
  let U := K.prefix_data k
  have hLow : (exhaustionAtStart E (startingStage E x) (mem_startingStage E x)).lower k =
      E.lower k := congrArg E.lower (max_eq_left hk)
  have hHigh : (exhaustionAtStart E (startingStage E x) (mem_startingStage E x)).upper k =
      E.upper k := congrArg E.upper (max_eq_left hk)
  have hStat : ∃ U' : ScalarStoppedPrefixSDE P B hB ℱ hBa hind
       (fun y => Real.sqrt (2 * a y)) b (E.lower k) (E.upper k) x.val T,
       U'.path = U.path ∧ U'.noise = U.noise := by
    generalize hd : E.lower k = ell at hLow
    generalize hu : E.upper k = up at hHigh
    rw [← hLow,← hHigh]
    exact ⟨U,rfl,rfl⟩
  obtain ⟨U',hU',hNoise⟩ := hStat
  have hDU' : ∀ᵐ ω ∂P, ∀ t, ‖U'.noise t ω‖ ≤ (K.noise_cap k : ℝ) := by
    rw [hNoise]
    exact K.noise_bound k
  have hLaw := regular_bounded_stopped_joint_identDistrib hB (hD i) ℱ 𝒢 hBa (hDa i) hind
    (hindD i) hnull hnullQ R A (E.lower k) x.val (E.upper k) C hA hx.1 hx.2 hC hI T hT
    U' S (K.noise_cap k) DS hDU' hDS
  have hEval : Measurable (fun w : ℝ≥0 × RealPath => ((w.2 t : ℝ) : EReal)) :=
    continuous_coe_real_ereal.measurable.comp ((measurable_pi_apply t).comp measurable_snd)
  have hObserved := identDistrib_congr (hLaw.comp hEval) ((Eventually.of_forall fun ω => by
      change (U'.path (min t (scalarInteriorExit U'.path (E.lower k) (E.upper k) T ω)) ω :
        EReal) = (K.compactAbsorbedObservation k t ω : EReal)
      rw [hU',← hLow,← hHigh,min_comm]
      rfl) : _)
    (Eventually.of_forall fun ω => by
      change (S.path (min t (scalarInteriorExit S.path (E.lower k) (E.upper k) T ω)) ω :
        EReal) = (G.path i x.val t ω : EReal)
      rw [hS ω t ht,min_comm])
  rw [G.fullLaw_eq i,Measure.map_map continuous_coe_real_ereal.measurable
    (((G.adapted i x.val t).mono (𝒢.le t)).measurable)]
  exact hObserved.map_eq

/-- Every ordered common compact stage has a determinant in [0,1] for
its literal capped observations. The thresholds may be infinite. -/
theorem compactAbsorbedObservationDet_mem_Icc
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {n k : ℕ} (x : Fin n → I) (v : Fin n → EReal)
    (hx : Monotone (fun i => (x i).val)) (hv : Monotone v)
    (hk : ∀ i, startingStage E (x i) ≤ k)
    (t : ℝ≥0) (ht : t ≤ scalarInteriorHorizon k) :
    absorbedCDFDetOfLaws (fun i => F.compactAbsorbedObservationLaw (x i) k t) v ∈
      Icc (0 : ℝ) 1 := by
  let ι := Fin (n + 1)
  let Q := constructedBrownianDriverMeasure ι
  let : IsProbabilityMeasure Q := constructedBrownianDriverMeasure_probability ι
  let h := constructedBrownianDrivers_contract ι
  obtain ⟨A,C,hA,hC,hI⟩ := E.outer_margin R.isOpen R.ordConnected k
  have hlu := (E.lower_initial k).trans (E.upper_initial k)
  obtain ⟨G⟩ := exists_constructed_regularCompactAbsorbedFamily ι 0 R
    A (E.lower k) (E.upper k) C c hA hlu hC hc hI
  let inc : Fin n ↪ ι := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  let w := clampAbsorbedThreshold (E.lower k) (E.upper k) ∘ v
  have hCDF (i j : Fin n) :
      (F.compactAbsorbedObservationLaw (x i) k t).real (Iic (v j)) =
        fullScalarCDF G.fullLaw t (x i).val (w j) := by
    rw [F.compactAbsorbedObservationLaw_eq G R hnull (fun N _ hN => h.2.2.2.2.2 N hN)
      (inc i) (x i) (hk i) t ht]
    have hmeas := ((G.adapted (inc i) (x i).val t).mono
      ((constructedBrownianDriverFiltration ι).le t)).measurable
    rw [fullScalarCDF,Measure.real,Measure.real,Measure.map_apply continuous_coe_real_ereal.measurable
      measurableSet_Iic,G.fullLaw_eq (inc i),Measure.map_apply hmeas
      (continuous_coe_real_ereal.measurable measurableSet_Iic),Measure.map_apply hmeas measurableSet_Iic]
    apply congrArg ENNReal.toReal
    apply congrArg Q
    ext ω
    have hxi := stage_inside (hk i) (mem_startingStage E (x i))
    have hs := G.support (inc i) (x i).val ⟨hxi.1.le,hxi.2.le⟩ t ω
    exact (le_clampAbsorbedThreshold_iff hlu.le hs (v j)).symm
  have he : absorbedCDFDetOfLaws (fun i => F.compactAbsorbedObservationLaw (x i) k t) v =
      coalescingCDFDet (fullScalarCDF G.fullLaw t) (fun i => (x i).val) w := by
    apply congrArg Matrix.det
    ext i j
    simp only [coalescingCDFMatrix,hCDF]
  rw [he,G.coalescingCDF n inc _ w t hx ((clampAbsorbedThreshold_monotone hlu.le).comp hv)]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
