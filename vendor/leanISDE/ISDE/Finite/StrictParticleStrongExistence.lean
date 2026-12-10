import ISDE.Finite.FiniteParticleLawUniqueness
import Mathlib.MeasureTheory.Integral.Indicator

/-! Strong construction of the finite particle equation at deterministic
strict positive starts. Compactly localized Lipschitz solutions inherit
nonexplosion by law transport from the checked strict matrix realization. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousLocalItoLocality (continuousLocalIto_prefix_locality)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private def compactPrefixTest (K : Set (Fin N → ℝ)) (T : ℝ≥0) :
    Set (ℝ≥0 → Fin N → ℝ) :=
  {z | ∀ q : ℚ, z (min (q : ℝ).toNNReal T) ∈ K}

private theorem measurableSet_compactPrefixTest {K : Set (Fin N → ℝ)}
    (hK : IsClosed K) (T : ℝ≥0) : MeasurableSet (compactPrefixTest K T) := by
  unfold compactPrefixTest
  rw [show {z : ℝ≥0 → Fin N → ℝ | ∀ q : ℚ, z (min (q : ℝ).toNNReal T) ∈ K} =
      ⋂ q : ℚ, (fun z : ℝ≥0 → Fin N → ℝ => z (min (q : ℝ).toNNReal T)) ⁻¹' K by
    ext z
    simp]
  exact MeasurableSet.iInter fun q => measurable_pi_apply _ hK.measurableSet

private theorem mem_compactPrefixTest_iff {K : Set (Fin N → ℝ)}
    (hK : IsClosed K) {T : ℝ≥0} {z : ℝ≥0 → Fin N → ℝ} (hZ : Continuous z) :
    z ∈ compactPrefixTest K T ↔ ∀ t ≤ T, z t ∈ K := by
  constructor
  · intro h t ht
    let a (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal
    have hd : DenseRange a :=
      (show DenseRange Real.toNNReal from
        (show Function.Surjective Real.toNNReal from fun r => ⟨(r : ℝ), Real.toNNReal_coe⟩).denseRange).comp
        Rat.denseRange_cast continuous_real_toNNReal
    have he : z (min t T) ∈ K := hd.induction_on t
      (hK.preimage (hZ.comp (continuous_id.min continuous_const))) h
    rwa [min_eq_left ht] at he
  · intro h q
    exact h _ (min_le_right _ _)

private theorem cutoffParticleSolution_path_measurable (D : SourceBrownianBasis N Ω P)
    {b : (Fin N → ℝ) → Fin N → ℝ} {x : Fin N → ℝ} (S : CutoffParticleSolution D b x) :
    Measurable (fun w t => S.X t w) :=
  measurable_pi_iff.mpr fun t => ((S.adapted t).mono (D.filtration.le t)).measurable

/-- On each deterministic horizon some cutoff is confined to a smaller
compact with probability one. Its law is compared with the corresponding
cutoff of the strict matrix realization. -/
private theorem cutoffParticleFamily_ae_exists_compactPrefix
    (D : SourceBrownianBasis N Ω P)
    (hD : iIndepFun (fun i w t => D.B i t w) P)
    (η : ℝ) (x : strictPositiveFiniteChamber N)
    (b : ℕ → (Fin N → ℝ) → Fin N → ℝ) (L : ℕ → ℝ≥0)
    (hLip : ∀ n, LipschitzWith (L n) (b n))
    (hb : ∀ n, EqOn (unscaledInteractingDrift η) (b n) (strictCompact N n))
    (X : ∀ n, CutoffParticleSolution D (b n) x.val)
    (T : ℝ≥0) :
    ∀ᵐ w ∂P, ∃ n : ℕ, ∀ t ≤ T, (X (n+1)).X t w ∈ strictCompact N n := by
  let Q := faithfulBrownianMeasure (Fintype.card (MatrixDriver N))
  obtain ⟨E, hE, Y, _⟩ := exists_strictParticleSolution_realizing_finiteMatrixEigenvalueSemigroup η x
  let Yn (n : ℕ) := Classical.choice (exists_cutoffParticleSolution E (b n) (hLip n) x.val)
  let S (n : ℕ) := compactPrefixTest (strictCompact N n) T
  have hS (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_compactPrefixTest (isCompact_strictCompact N n).isClosed T
  let A (n : ℕ) := (fun w t => (X (n+1)).X t w) ⁻¹' S n
  let B (n : ℕ) := (fun w t => (Yn (n+1)).X t w) ⁻¹' S n
  have hA (n : ℕ) : MeasurableSet (A n) :=
    cutoffParticleSolution_path_measurable D (X (n+1)) (hS n)
  have hB (n : ℕ) : MeasurableSet (B n) :=
    cutoffParticleSolution_path_measurable E (Yn (n+1)) (hS n)
  have hLaw (n : ℕ) : P (A n) = Q (B n) := by
    have hEach := (cutoffParticleSolution_joint_identDistrib hD hE (hLip (n+1))
      (X (n+1)) (Yn (n+1))).comp measurable_fst
    have he := congrArg (fun μ : Measure (ℝ≥0 → Fin N → ℝ) => μ (S n)) hEach.map_eq
    simpa only [Function.comp_def, A, B,
      Measure.map_apply (cutoffParticleSolution_path_measurable D (X (n+1))) (hS n),
      Measure.map_apply (cutoffParticleSolution_path_measurable E (Yn (n+1))) (hS n)] using he
  have hYeq : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, ∀ t ≤ T, Y.X t w = (Yn n).X t w :=
    eventually_eq_cutoffParticleSolution T Y.X Y.adapted Y.continuous Y.initial
      (Y.strict.mono fun _ h t _ => h t) (Y.equation.mono fun _ h t _ => h t) b hb Yn
  have hΒ : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, w ∈ B n := by
    filter_upwards [Y.continuous, Y.strict, hYeq] with w hc hs he
    let K := (fun t => Y.X t w) '' Icc (0 : ℝ≥0) T
    have hK : IsCompact K := isCompact_Icc.image hc
    have hKU : K ⊆ strictPositiveFiniteChamber N := by
      rintro _ ⟨t, _, rfl⟩
      exact hs t
    have hSucc : ∀ᶠ n : ℕ in atTop, ∀ t ≤ T, Y.X t w = (Yn (n+1)).X t w :=
      (tendsto_add_atTop_nat 1).eventually he
    filter_upwards [eventually_subset_strictInterior hK hKU, hSucc]
      with n hn hne
    change (fun t => (Yn (n+1)).X t w) ∈ S n
    intro q
    let r := min (q : ℝ).toNNReal T
    have hr : r ≤ T := min_le_right _ _
    change (Yn (n+1)).X r w ∈ strictCompact N n
    rw [← hne r hr]
    exact strictInterior_subset N n (hn (mem_image_of_mem _ ⟨bot_le, hr⟩))
  have hTendsto : Tendsto (fun n => P (A n)) atTop (𝓝 1) := by
    simp_rw [hLaw]
    simpa only [measure_univ] using
      (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := Q) atTop MeasurableSet.univ hB
        (hΒ.mono fun _ hw => hw.mono fun _ hn => iff_of_true hn (mem_univ _)))
  have hCover : ∀ᵐ w ∂P, w ∈ ⋃ n, A n := by
    apply (ae_mem_iff_measure_eq (MeasurableSet.iUnion hA).nullMeasurableSet).mpr
    rw [measure_univ]
    exact le_antisymm prob_le_one
      (le_of_tendsto' hTendsto fun n => measure_mono (subset_iUnion A n))
  filter_upwards [hCover, ae_all_iff.mpr (fun n => (X n).continuous)] with w hw hc
  obtain ⟨n, hn⟩ := mem_iUnion.mp hw
  exact ⟨n, (mem_compactPrefixTest_iff (isCompact_strictCompact N n).isClosed (hc (n+1))).mp hn⟩

private theorem cutoffParticleSolution_equation_on_compact
    (D : SourceBrownianBasis N Ω P)
    (η : ℝ) {x : Fin N → ℝ} {b : (Fin N → ℝ) → Fin N → ℝ} {K : Set (Fin N → ℝ)}
    (hb : EqOn (unscaledInteractingDrift η) b K) (Y : CutoffParticleSolution D b x) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0, (∀ s ≤ T, Y.X s w ∈ K) → ∀ i,
      Y.X T w i - Y.X 0 w i -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), unscaledInteractingDrift η (Y.X r.toNNReal w) i) =
          unscaledParticleLocalIto D Y.X Y.adapted Y.continuous i T w := by
  filter_upwards [Y.diagonal_equation] with w he T hT i
  have hInt : (∫ r in Ioc (0 : ℝ) (T : ℝ), unscaledInteractingDrift η (Y.X r.toNNReal w) i) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y.X r.toNNReal w) i := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact congrFun (hb (hT _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))) i
  rw [hInt]
  exact he T i

private theorem cutoffParticleSolution_coincide_on_smaller_prefix
    (D : SourceBrownianBasis N Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N)
    (b : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (hb : ∀ n, EqOn (unscaledInteractingDrift η) (b n) (strictCompact N n))
    (X : ∀ n, CutoffParticleSolution D (b n) x.val)
    (n m : ℕ) (hnm : n ≤ m) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0, (∀ t ≤ T, (X (n+1)).X t w ∈ strictCompact N n) →
      ∀ t ≤ T, (X (n+1)).X t w = (X (m+1)).X t w := by
  let K := strictCompact N (n+1)
  let A := X (n+1)
  let B := X (m+1)
  have hAB : A.X 0 =ᵐ[P] B.X 0 := A.initial.trans B.initial.symm
  have hUnique := unscaledParticle_pathwise_unique_on_compact_prefix D η
    (isCompact_strictCompact N (n+1)) (strictCompact_subset N (n+1))
    A.X B.X A.adapted B.adapted A.continuous B.continuous hAB
    (cutoffParticleSolution_equation_on_compact D η (hb (n+1)) A)
    (cutoffParticleSolution_equation_on_compact D η
      ((hb (m+1)).mono (strictCompact_mono N (Nat.succ_le_succ hnm))) B)
  filter_upwards [hAB, B.continuous, hUnique] with w h0 hc hu T hPrefix
  exact compare_on_prefix
    (isOpen_strictInterior N (n+1)) (isCompact_strictCompact N (n+1)).isClosed
    (strictInterior_subset N (n+1)) (fun t => A.X t w) (fun t => B.X t w)
    hc h0 T (fun t _ => hu t)
    (fun t ht => strictCompact_subset_strictInterior_of_lt N (Nat.lt_succ_self n) (hPrefix t ht))

/-- From a deterministic strictly positive simple row, the unscaled particle
equation has a global solution on the supplied independent Brownian basis. -/
theorem exists_strictParticleSolution_onBasis (D : SourceBrownianBasis N Ω P)
    (hD : iIndepFun (fun i w t => D.B i t w) P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) :
    Nonempty (StrictParticleSolution D η x) := by
  have hB (n : ℕ) := exists_unscaledInteractingDrift_cutoff η
    (isCompact_strictCompact N n) (strictCompact_subset N n)
  choose b L hLip hEq using hB
  let X (n : ℕ) := Classical.choice (exists_cutoffParticleSolution D (b n) (hLip n) x.val)
  let Z (t : ℝ≥0) (w : Ω) := limUnder atTop (fun n : ℕ => (X (n+1)).X t w)
  have hZa : StronglyAdapted D.filtration Z := by
    intro t
    have hXa (n : ℕ) : StronglyMeasurable[D.filtration t] ((X (n+1)).X t) :=
      (X (n+1)).adapted t
    let : MeasurableSpace Ω := D.filtration t
    exact StronglyMeasurable.limUnder hXa
  have hFull (k : ℕ) := cutoffParticleFamily_ae_exists_compactPrefix D hD η x b L hLip hEq X (k : ℝ≥0)
  have hCompare (n m : ℕ) : ∀ᵐ w ∂P, n ≤ m → ∀ T : ℝ≥0,
      (∀ t ≤ T, (X (n+1)).X t w ∈ strictCompact N n) →
        ∀ t ≤ T, (X (n+1)).X t w = (X (m+1)).X t w := by
    by_cases h : n ≤ m
    · exact (cutoffParticleSolution_coincide_on_smaller_prefix D η x b hEq X n m h).mono
        (fun _ hw _ => hw)
    · exact ae_of_all _ fun _ hw => (h hw).elim
  have hPatch : ∀ᵐ w ∂P, ∀ k : ℕ, ∃ n : ℕ, ∀ t ≤ (k : ℝ≥0),
      Z t w = (X (n+1)).X t w ∧ Z t w ∈ strictCompact N n := by
    filter_upwards [ae_all_iff.mpr hFull, ae_all_iff.mpr (fun n => ae_all_iff.mpr (hCompare n))]
      with w hw hc k
    obtain ⟨n, hn⟩ := hw k
    refine ⟨n, fun t ht => ?_⟩
    have he : (fun _ : ℕ => (X (n+1)).X t w) =ᶠ[atTop] fun m => (X (m+1)).X t w :=
      eventually_atTop.mpr ⟨n, fun m hm => hc n m hm (k : ℝ≥0) hn t ht⟩
    have hz : Z t w = (X (n+1)).X t w :=
      (tendsto_const_nhds.congr' he).limUnder_eq
    exact ⟨hz, hz ▸ hn t ht⟩
  have hZc : ∀ᵐ w ∂P, Continuous (fun t => Z t w) := by
    filter_upwards [hPatch, ae_all_iff.mpr (fun n => (X n).continuous)] with w hp hc
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨k, hk⟩ := exists_nat_gt t
    obtain ⟨n, hn⟩ := hp k
    apply (hc (n+1)).continuousAt.congr
    filter_upwards [Iio_mem_nhds hk] with u hu
    exact (hn u hu.le).1.symm
  have hZs : ∀ᵐ w ∂P, ∀ t, Z t w ∈ strictPositiveFiniteChamber N := by
    filter_upwards [hPatch] with w hp t
    obtain ⟨k, hk⟩ := exists_nat_gt t
    obtain ⟨n, hn⟩ := hp k
    exact strictCompact_subset N n (hn t hk.le).2
  have hZ0 : Z 0 =ᵐ[P] fun _ => x.val := by
    filter_upwards [hPatch, ae_all_iff.mpr (fun n => (X n).initial)] with w hp hi
    obtain ⟨n, hn⟩ := hp 1
    exact (hn 0 bot_le).1.trans (hi (n+1))
  have hIto (n : ℕ) (i : Fin N) := continuousLocalIto_prefix_locality (D.brownian i)
    D.filtration (D.adapted i) (D.independent i)
    (fun t w => Z t w i) (fun t w => (X n).X t w i)
    (fun t => (continuous_apply i).comp_stronglyMeasurable (hZa t))
    (fun t => (continuous_apply i).comp_stronglyMeasurable ((X n).adapted t))
    (hZc.mono fun _ hw => (continuous_apply i).comp hw)
    ((X n).continuous.mono fun _ hw => (continuous_apply i).comp hw)
  have hZeq : ∀ᵐ w ∂P, ∀ (t : ℝ≥0) (i : Fin N), Z t w i = x.val i +
      (∫ r in Ioc (0:ℝ) (t:ℝ), unscaledInteractingDrift η (Z r.toNNReal w) i) +
        unscaledParticleLocalIto D Z hZa hZc i t w := by
    filter_upwards [hPatch, ae_all_iff.mpr (fun n => (X n).initial),
      ae_all_iff.mpr (fun n => (X n).diagonal_equation),
      ae_all_iff.mpr (fun n => ae_all_iff.mpr (hIto n))] with w hp hi hEqn hItow t i
    obtain ⟨k, hk⟩ := exists_nat_gt t
    obtain ⟨n, hn⟩ := hp k
    have hloc : unscaledParticleLocalIto D Z hZa hZc i t w =
        unscaledParticleLocalIto D (X (n+1)).X (X (n+1)).adapted (X (n+1)).continuous i t w :=
      hItow (n+1) i t (fun u hu => congrFun (hn u (hu.trans hk.le)).1 i) t le_rfl
    have hInt : (∫ r in Ioc (0:ℝ) (t:ℝ), unscaledInteractingDrift η (Z r.toNNReal w) i) =
        ∫ r in Ioc (0:ℝ) (t:ℝ), b (n+1) ((X (n+1)).X r.toNNReal w) i := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hr' := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hk.le
      change unscaledInteractingDrift η (Z r.toNNReal w) i = b (n+1) ((X (n+1)).X r.toNNReal w) i
      rw [← (hn _ hr').1]
      exact congrFun (hEq (n+1) (strictCompact_mono N (Nat.le_succ n) (hn _ hr').2)) i
    rw [(hn t hk.le).1, hInt, hloc]
    have he := hEqn (n+1) t i
    rw [hi (n+1)] at he
    linarith only [he]
  exact ⟨⟨Z,hZa,hZc,hZs,hZ0,hZeq⟩⟩

/-- The strict solution can be chosen adapted to the natural filtration of
the supplied Brownian family, and satisfies the equation in the supplied
filtration with the same canonical integrals. -/
theorem exists_strictParticleSolution_naturallyAdapted (D : SourceBrownianBasis N Ω P)
    (hD : iIndepFun (fun i w t => D.B i t w) P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) :
    let mB := fun i t => ((D.adapted i t).mono (D.filtration.le t)).measurable
    ∃ S : StrictParticleSolution D η x,
      StronglyAdapted (MatrixBougerol.FiniteBrownianFiltration.naturalFiltration mB) S.X := by
  let mB := fun i t => ((D.adapted i t).mono (D.filtration.le t)).measurable
  let E := naturalFiniteSourceBrownianBasis D.B D.brownian mB hD
  obtain ⟨S⟩ := exists_strictParticleSolution_onBasis E hD η x
  have hSa : StronglyAdapted D.filtration S.X :=
    MatrixBougerol.NaturalFiltrationItoTransfer.stronglyAdapted_transfer mB D.filtration
      D.adapted S.X S.adapted
  have hIto (i : Fin N) : ∀ᵐ w ∂P, ∀ t,
      unscaledParticleLocalIto E S.X S.adapted S.continuous i t w =
        unscaledParticleLocalIto D S.X hSa S.continuous i t w :=
    MatrixBougerol.ItoFiltrationIndependence.continuousLocalIto_filtration_independent
      (D.brownian i) E.filtration D.filtration
      (E.adapted i) (D.adapted i) (E.independent i) (D.independent i) (fun t w => S.X t w i)
      (fun t => (continuous_apply i).comp_stronglyMeasurable (S.adapted t))
      (fun t => (continuous_apply i).comp_stronglyMeasurable (hSa t))
      (S.continuous.mono fun _ h => (continuous_apply i).comp h)
  have hEq : ∀ᵐ w ∂P, ∀ (t : ℝ≥0) (i : Fin N), S.X t w i = x.val i +
      (∫ r in Ioc (0:ℝ) (t:ℝ), unscaledInteractingDrift η (S.X r.toNNReal w) i) +
        unscaledParticleLocalIto D S.X hSa S.continuous i t w := by
    filter_upwards [S.equation, ae_all_iff.mpr hIto] with w he hi t i
    rw [← hi i t]
    exact he t i
  exact ⟨⟨S.X, hSa, S.continuous, S.strict, S.initial, hEq⟩, S.adapted⟩

end ISDE.Finite
