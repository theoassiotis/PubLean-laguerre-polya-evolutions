import ISDE.Finite.StrictDoobDensityMartingale
import MatrixBougerol.BrownianCharacterizationAssembly
import Mathlib.Probability.Independence.Integration

/-! Brownian drivers on the original joint filtration for a finite-horizon
Doob path law. Beyond the horizon their increments are the original Brownian
increments. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.BrownianCharacterizationAssembly

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {N : ℕ}

private def rawBrownianVector (D : SourceBrownianBasis 1 Ω P) (N : ℕ) :
    ℝ≥0 → (Fin N → Ω) → Fin N → ℝ :=
  FiniteProductBrownianBasis.process N (D.B 0)

omit [IsProbabilityMeasure P] in
private theorem rawBrownianVector_adapted (D : SourceBrownianBasis 1 Ω P) (N : ℕ) :
    StronglyAdapted (independentAffineDriverFiltration D N) (rawBrownianVector D N) :=
  Filtration.stronglyAdapted_natural fun t =>
    (FiniteProductBrownianBasis.measurable_process N
      (fun u => ((D.adapted 0 u).mono (D.filtration.le u)).measurable) t).stronglyMeasurable

private theorem rawBrownianVector_increment_law (D : SourceBrownianBasis 1 Ω P)
    (N : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun w => rawBrownianVector D N t w - rawBrownianVector D N s w)
      (Measure.pi (fun _ : Fin N => gaussianReal 0 (t - s))) (Measure.pi fun _ : Fin N => P) := by
  have hdist : nndist (t : ℝ) (s : ℝ) = t - s := by
    apply NNReal.eq
    rw [← dist_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from hst)),
      NNReal.coe_sub hst]
  let F (ω : Ω) := D.B 0 t ω - D.B 0 s ω
  have hF : Measurable F :=
    (((D.adapted 0 t).mono (D.filtration.le t)).sub
      ((D.adapted 0 s).mono (D.filtration.le s))).measurable
  have h := (D.brownian 0).toIsPreBrownianReal.hasLaw_sub t s
  change HasLaw F (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P at h
  rw [hdist] at h
  refine ⟨(measurable_pi_iff.mpr fun i => (hF.comp (measurable_pi_apply i))).aemeasurable, ?_⟩
  change (Measure.pi fun _ : Fin N => P).map (fun w i => F (w i)) = _
  rw [Measure.pi_map_pi (fun _ => hF.aemeasurable), h.map_eq]

private theorem rawBrownianVector_increment_indep (D : SourceBrownianBasis 1 Ω P)
    (N : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun w => rawBrownianVector D N t w - rawBrownianVector D N s w)
      inferInstance) (independentAffineDriverFiltration D N s) (Measure.pi fun _ : Fin N => P) :=
  FiniteProductBrownianBasis.increments_independent N (D.brownian 0)
    (fun u => ((D.adapted 0 u).mono (D.filtration.le u)).measurable) s t hst

/-- A probability density measurable at an earlier time does not change the
law or past independence of any subsequent Brownian vector increment. -/
theorem strictDoob_rawIncrement_law_indep (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (hT : 0 < T)
    {s t : ℝ≥0} (hTs : T ≤ s) (hst : s ≤ t) :
    let Q := strictDoobHorizonLaw D η x T
    let F (w : Fin N → Ω) (i : Fin N) := D.B 0 t (w i) - D.B 0 s (w i)
    HasLaw F (Measure.pi (fun _ : Fin N => gaussianReal 0 (t - s))) Q ∧
      Indep (MeasurableSpace.comap F inferInstance) (independentAffineDriverFiltration D N s) Q := by
  let μ := Measure.pi fun _ : Fin N => P
  let Q := strictDoobHorizonLaw D η x T
  let : IsProbabilityMeasure Q := isProbabilityMeasure_strictDoobHorizonLaw D η x T hT
  let ℱ := independentAffineDriverFiltration D N
  let f (w : Fin N → Ω) := rawBrownianVector D N t w - rawBrownianVector D N s w
  let z := strictDoobDensityProcess D η x T
  let G := Measure.pi (fun _ : Fin N => gaussianReal 0 (t - s))
  have hQ : Q = μ.withDensity z := strictDoobHorizonLaw_eq_withDensity D η x T
  have hfbase : HasLaw f G μ := rawBrownianVector_increment_law D N hst
  have hf : Measurable f :=
    (((rawBrownianVector_adapted D N t).mono (ℱ.le t)).sub
      ((rawBrownianVector_adapted D N s).mono (ℱ.le s))).measurable
  have hi : Indep (MeasurableSpace.comap f inferInstance) (ℱ s) μ :=
    rawBrownianVector_increment_indep D N hst
  have hz : Measurable[ℱ s] z := (measurable_strictDoobDensityProcess D η x T).mono (ℱ.mono hTs) le_rfl
  have hrec (A : Set (Fin N → Ω)) (hA : MeasurableSet[ℱ s] A)
      (C : Set (Fin N → ℝ)) (hC : MeasurableSet C) :
      Q (A ∩ f ⁻¹' C) = Q A * G C := by
    have hA' : MeasurableSet A := ℱ.le s A hA
    have hC' : MeasurableSet (f ⁻¹' C) := hf hC
    have hfm : Measurable[MeasurableSpace.comap f inferInstance] f :=
      measurable_iff_comap_le.mpr le_rfl
    let g : (Fin N → Ω) → ℝ≥0∞ := (f ⁻¹' C).indicator fun _ => 1
    have hg : Measurable[MeasurableSpace.comap f inferInstance] g :=
      measurable_const.indicator (hfm hC)
    have h := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (ℱ.le s) hf.comap_le hi.symm (hz.indicator hA) hg
    have hgInt : (∫⁻ w, g w ∂μ) = G C := by
      change (∫⁻ w, (f ⁻¹' C).indicator (1 : (Fin N → Ω) → ℝ≥0∞) w ∂μ) = _
      rw [lintegral_indicator_one hC', ← Measure.map_apply hf hC, hfbase.map_eq]
    have hprod : (fun w => A.indicator z w * g w) = (A ∩ f ⁻¹' C).indicator z := by
      funext w
      by_cases hwA : w ∈ A <;> by_cases hwC : w ∈ f ⁻¹' C <;>
        simp [g, hwA, hwC, Set.mem_inter_iff]
    change (∫⁻ w, A.indicator z w * g w ∂μ) = _ at h
    rw [hprod, lintegral_indicator (hA'.inter hC'), lintegral_indicator hA', hgInt] at h
    simpa [hQ, withDensity_apply _ hA', withDensity_apply _ (hA'.inter hC')] using h
  have hl : Q.map f = G := by
    ext C hC
    simpa only [univ_inter, measure_univ, one_mul, Measure.map_apply hf hC] using
      hrec univ MeasurableSet.univ C hC
  have hind : Indep (MeasurableSpace.comap f inferInstance) (ℱ s) Q := by
    apply indep_of_map_restrict_eq_smul_map (ℱ s) (ℱ.le s) f hf
    intro A hA
    ext C hC
    rw [Measure.map_apply hf hC, Measure.restrict_apply (hf hC), Measure.smul_apply, hl,
      smul_eq_mul, inter_comm]
    exact hrec A hA C hC
  exact ⟨⟨hf.aemeasurable, hl⟩, hind⟩

private theorem restrict_map_eq_smul_map_of_indep
    {Ξ E : Type*} {m mΞ : MeasurableSpace Ξ} [MeasurableSpace E] {Q : @Measure Ξ mΞ}
    {U : Ξ → E} (hU : Measurable U)
    (hI : Indep (MeasurableSpace.comap U inferInstance) m Q)
    {A : Set Ξ} (hA : MeasurableSet[m] A) :
    (Q.restrict A).map U = (Q A) • Q.map U := by
  ext S hS
  rw [Measure.map_apply hU hS, Measure.restrict_apply (hU hS), Measure.smul_apply,
    Measure.map_apply hU hS, smul_eq_mul, mul_comm]
  exact (hI.indepSet_of_measurableSet ((measurable_iff_comap_le.mpr le_rfl : Measurable[
    MeasurableSpace.comap U inferInstance] U) hS) hA).measure_inter_eq_mul

/-- Restricting to a past event preserves the product formula with a
future variable independent of the past, with the past marginal restricted
to that event. -/
private theorem map_pair_restrict_of_indep_past
    {Ξ E F : Type*} {m mΞ : MeasurableSpace Ξ} [MeasurableSpace E] [MeasurableSpace F]
    {Q : @Measure Ξ mΞ} [IsFiniteMeasure Q] (hm : m ≤ mΞ)
    {U : Ξ → E} {V : Ξ → F} (hU : Measurable[m] U) (hV : Measurable V)
    (hI : Indep (MeasurableSpace.comap V inferInstance) m Q)
    {A : Set Ξ} (hA : MeasurableSet[m] A) :
    (Q.restrict A).map (fun w => (U w, V w)) =
      ((Q.restrict A).map U).prod (Q.map V) := by
  have hU' : Measurable U := hU.mono hm le_rfl
  apply Eq.symm
  apply Measure.prod_eq
  intro S R hS hR
  rw [Measure.map_apply (hU'.prodMk hV) (hS.prod hR), Measure.map_apply hU' hS, Measure.map_apply hV hR,
    Measure.restrict_apply (hU' hS), Measure.restrict_apply ((hU'.prodMk hV) (hS.prod hR))]
  change Q ((U ⁻¹' S ∩ V ⁻¹' R) ∩ A) = Q (U ⁻¹' S ∩ A) * Q (V ⁻¹' R)
  rw [show (U ⁻¹' S ∩ V ⁻¹' R) ∩ A = (U ⁻¹' S ∩ A) ∩ V ⁻¹' R by
    ext z
    simp only [Set.mem_inter_iff]
    tauto]
  have hVR : MeasurableSet[MeasurableSpace.comap V inferInstance] (V ⁻¹' R) :=
    (measurable_iff_comap_le.mpr le_rfl : Measurable[MeasurableSpace.comap V inferInstance] V) hR
  exact (hI.symm.indepSet_of_measurableSet ((hU hS).inter hA) hVR).measure_inter_eq_mul

private theorem map_add_prod_pi_gaussianReal (N : ℕ) (a b : ℝ≥0) :
    ((Measure.pi fun _ : Fin N => gaussianReal 0 a).prod (Measure.pi fun _ : Fin N => gaussianReal 0 b)).map
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.1 + p.2) =
        Measure.pi (fun _ : Fin N => gaussianReal 0 (a + b)) := by
  let E := Fin N → ℝ
  let μ := Measure.pi fun _ : Fin N => gaussianReal 0 a
  let ν := Measure.pi fun _ : Fin N => gaussianReal 0 b
  let F (p : E × E) := p.1 + p.2
  have hF : Measurable F := measurable_fst.add measurable_snd
  apply map_eq_pi_gaussianReal_of_linearProjections _ hF.aemeasurable
  intro θ
  let L := linearProjection θ
  let c := (∑ i, θ i ^ 2).toNNReal
  have ha : HasLaw L (gaussianReal 0 (a * c)) μ :=
    ⟨L.measurable.aemeasurable, map_linearProjection_pi_gaussianReal θ a⟩
  have hb : HasLaw L (gaussianReal 0 (b * c)) ν :=
    ⟨L.measurable.aemeasurable, map_linearProjection_pi_gaussianReal θ b⟩
  have h₁ : HasLaw (fun p : E × E => L p.1) (gaussianReal 0 (a * c)) (μ.prod ν) :=
    ha.comp measurePreserving_fst.hasLaw
  have h₂ : HasLaw (fun p : E × E => L p.2) (gaussianReal 0 (b * c)) (μ.prod ν) :=
    hb.comp measurePreserving_snd.hasLaw
  have hind : IndepFun (fun p : E × E => L p.1) (fun p : E × E => L p.2) (μ.prod ν) :=
    indepFun_prod L.measurable L.measurable
  have hS := gaussianReal_add_gaussianReal_of_indepFun hind h₁ h₂
  rw [zero_add, ← add_mul] at hS
  have hProjection : (fun p : E × E => ∑ i, θ i * F p i) =
      (fun p : E × E => L p.1) + (fun p : E × E => L p.2) := by
    funext p
    rw [← linearProjection_apply, Pi.add_apply]
    exact map_add L p.1 p.2
  rw [hProjection]
  exact ⟨(h₁.aemeasurable.add h₂.aemeasurable), hS⟩

private def appendBrownianVector (D : SourceBrownianBasis 1 Ω P) (N : ℕ) (T : ℝ≥0)
    (Y : ℝ≥0 → (Fin N → Ω) → Fin N → ℝ) : ℝ≥0 → (Fin N → Ω) → Fin N → ℝ :=
  fun t w => Y (min t T) w + (rawBrownianVector D N t w - rawBrownianVector D N (min t T) w)

omit [IsProbabilityMeasure P] in
private theorem appendBrownianVector_eq_of_le (D : SourceBrownianBasis 1 Ω P) (N : ℕ)
    (T : ℝ≥0) (Y : ℝ≥0 → (Fin N → Ω) → Fin N → ℝ) {t : ℝ≥0} (ht : t ≤ T)
    (w : Fin N → Ω) :
    appendBrownianVector D N T Y t w = Y t w := by
  simp [appendBrownianVector, min_eq_left ht]

omit [IsProbabilityMeasure P] in
private theorem appendBrownianVector_eq_of_ge (D : SourceBrownianBasis 1 Ω P) (N : ℕ)
    (T : ℝ≥0) (Y : ℝ≥0 → (Fin N → Ω) → Fin N → ℝ) {t : ℝ≥0} (ht : T ≤ t)
    (w : Fin N → Ω) :
    appendBrownianVector D N T Y t w = Y T w + (rawBrownianVector D N t w - rawBrownianVector D N T w) := by
  simp [appendBrownianVector, min_eq_right ht]

/-- Extend an already characterized Brownian prefix under the strict Doob
law by the original Brownian future on the same probability space. The
result has the original filtration and mutually independent coordinate
paths, and agrees with the input throughout the specified horizon. -/
theorem exists_strictDoobBrownian_extension (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (hT : 0 < T)
    (Y : ℝ≥0 → (Fin N → Ω) → Fin N → ℝ)
    (hYa : StronglyAdapted (independentAffineDriverFiltration D N) Y)
    (hYc : ∀ᵐ w ∂strictDoobHorizonLaw D η x T, Continuous (fun t => Y t w))
    (hY0 : Y 0 =ᵐ[strictDoobHorizonLaw D η x T] 0)
    (hInc : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      HasLaw (fun w => Y t w - Y s w) (Measure.pi (fun _ : Fin N => gaussianReal 0 (t - s)))
        (strictDoobHorizonLaw D η x T) ∧
      Indep (MeasurableSpace.comap (fun w => Y t w - Y s w) inferInstance)
        (independentAffineDriverFiltration D N s) (strictDoobHorizonLaw D η x T)) :
    let Q := strictDoobHorizonLaw D η x T
    letI : IsProbabilityMeasure Q := isProbabilityMeasure_strictDoobHorizonLaw D η x T hT
    ∃ B : SourceBrownianBasis N (Fin N → Ω) Q,
      B.filtration = independentAffineDriverFiltration D N ∧
      iIndepFun (fun i w t => B.B i t w) Q ∧
      ∀ t ≤ T, ∀ w i, B.B i t w = Y t w i := by
  let Q := strictDoobHorizonLaw D η x T
  let : IsProbabilityMeasure Q := isProbabilityMeasure_strictDoobHorizonLaw D η x T hT
  let ℱ := independentAffineDriverFiltration D N
  let W := rawBrownianVector D N
  let Z := appendBrownianVector D N T Y
  have hWa := rawBrownianVector_adapted D N
  have hZa : StronglyAdapted ℱ Z := fun t =>
    ((hYa (min t T)).mono (ℱ.mono (min_le_left _ _))).add
      ((hWa t).sub ((hWa (min t T)).mono (ℱ.mono (min_le_left _ _))))
  have hWc : ∀ᵐ w ∂Q, Continuous (fun t => W t w) := by
    rw [show Q = (Measure.pi fun _ : Fin N => P).withDensity (strictDoobDensityProcess D η x T)
      from strictDoobHorizonLaw_eq_withDensity D η x T]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_continuous_affineDrivers D N).mono fun _ hw => continuous_pi hw)
  have hZc : ∀ᵐ w ∂Q, Continuous (fun t => Z t w) := by
    filter_upwards [hYc, hWc] with w hY hW
    have hm : Continuous (fun t : ℝ≥0 => min t T) := continuous_id.min continuous_const
    exact (hY.comp hm).add (hW.sub (hW.comp hm))
  have hZ0 : Z 0 =ᵐ[Q] 0 := hY0.mono fun w hw => by
    change appendBrownianVector D N T Y 0 w = (0 : Fin N → ℝ)
    exact (appendBrownianVector_eq_of_le D N T Y zero_le w).trans hw
  have hAll (s t : ℝ≥0) (hst : s ≤ t) :
      HasLaw (fun w => Z t w - Z s w) (Measure.pi (fun _ : Fin N => gaussianReal 0 (t - s))) Q ∧
      Indep (MeasurableSpace.comap (fun w => Z t w - Z s w) inferInstance) (ℱ s) Q := by
    by_cases ht : t ≤ T
    · have hs := hst.trans ht
      simpa only [Z, appendBrownianVector_eq_of_le D N T Y ht,
        appendBrownianVector_eq_of_le D N T Y hs] using hInc s t hst ht
    by_cases hs : T ≤ s
    · have hTt := hs.trans hst
      have he : (fun w => Z t w - Z s w) = fun w => W t w - W s w := by
        funext w
        dsimp only [Z, W]
        rw [appendBrownianVector_eq_of_ge D N T Y hTt, appendBrownianVector_eq_of_ge D N T Y hs]
        abel
      rw [he]
      exact strictDoob_rawIncrement_law_indep D η x T hT hs hst
    have hsT := le_of_lt (lt_of_not_ge hs)
    have hTt := le_of_lt (lt_of_not_ge ht)
    let U (w : Fin N → Ω) := Y T w - Y s w
    let V (w : Fin N → Ω) := W t w - W T w
    let G (a : ℝ≥0) := Measure.pi (fun _ : Fin N => gaussianReal 0 a)
    have hUpast : Measurable[ℱ T] U := ((hYa T).sub ((hYa s).mono (ℱ.mono hsT))).measurable
    have hU : Measurable U := hUpast.mono (ℱ.le T) le_rfl
    have hV : Measurable V := ((hWa t).sub ((hWa T).mono (ℱ.mono hTt))).measurable.mono (ℱ.le t) le_rfl
    have ⟨hUlaw, hUind⟩ := hInc s T hsT le_rfl
    have ⟨hVlaw, hVind⟩ := strictDoob_rawIncrement_law_indep D η x T hT le_rfl hTt
    change HasLaw U (G (T - s)) Q at hUlaw
    change HasLaw V (G (t - T)) Q at hVlaw
    have hZeq : (fun w => Z t w - Z s w) = fun w => U w + V w := by
      funext w
      dsimp only [Z, U, V, W]
      rw [appendBrownianVector_eq_of_ge D N T Y hTt, appendBrownianVector_eq_of_le D N T Y hsT]
      abel
    have htime : (T - s) + (t - T) = t - s := by
      apply NNReal.eq
      simp only [NNReal.coe_sub hsT, NNReal.coe_sub hTt, NNReal.coe_sub hst, NNReal.coe_add]
      ring
    rw [hZeq]
    have hR (A : Set (Fin N → Ω)) (hA : MeasurableSet[ℱ s] A) :
        (Q.restrict A).map (fun w => U w + V w) = (Q A) • G (t - s) := by
      have hPast := map_pair_restrict_of_indep_past (ℱ.le T) hUpast hV hVind (ℱ.mono hsT A hA)
      have hRU := restrict_map_eq_smul_map_of_indep hU hUind hA
      have hsum : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.1 + p.2) :=
        measurable_fst.add measurable_snd
      rw [show (fun w => U w + V w) = (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.1 + p.2) ∘
        (fun w => (U w, V w)) by rfl, ← Measure.map_map hsum (hU.prodMk hV),
        hPast, hRU, hUlaw.map_eq, hVlaw.map_eq, Measure.prod_smul_left,
        Measure.map_smul _ hsum.aemeasurable, map_add_prod_pi_gaussianReal, htime]
    have hLaw : Q.map (fun w => U w + V w) = G (t-s) := by
      simpa only [Measure.restrict_univ, measure_univ, one_smul] using hR univ MeasurableSet.univ
    exact ⟨⟨(hU.add hV).aemeasurable, hLaw⟩,
      indep_of_map_restrict_eq_smul_map (ℱ s) (ℱ.le s) _ (hU.add hV)
        (fun A hA => (hR A hA).trans (congrArg ((Q A) • ·) hLaw.symm))⟩
  obtain ⟨_, hB, hPath⟩ := brownian_family_of_gaussian_increments ℱ Z hZa hZc hZ0
    (fun s t hst => (hAll s t hst).1) (fun s t hst => (hAll s t hst).2)
  let B : SourceBrownianBasis N (Fin N → Ω) Q :=
    { B := fun i t w => Z t w i
      brownian := hB
      filtration := ℱ
      adapted := fun i t => (continuous_apply i).comp_stronglyMeasurable (hZa t)
      independent := fun i s t hst => by
        let f := fun w => Z t w - Z s w
        have hf : Measurable[MeasurableSpace.comap f inferInstance] f := measurable_iff_comap_le.mpr le_rfl
        exact indep_of_indep_of_le_left (hAll s t hst).2 ((measurable_pi_apply i).comp hf).comap_le
      cross := fun i j hij s t _ =>
        (hPath.comp (fun _ (p : ℝ≥0 → ℝ) => p t - p s)
          (fun _ => (measurable_pi_apply t).sub (measurable_pi_apply s))).indepFun hij
      joint := fun i j _ s t hst => by
        let f := fun w => Z t w - Z s w
        have hf : Measurable[MeasurableSpace.comap f inferInstance] f := measurable_iff_comap_le.mpr le_rfl
        exact indep_of_indep_of_le_left (hAll s t hst).2
          (((measurable_pi_apply i).prodMk (measurable_pi_apply j)).comp hf).comap_le }
  exact ⟨B, rfl, hPath, fun _ ht w i => congrFun (appendBrownianVector_eq_of_le D N T Y ht w) i⟩

end ISDE.Finite
