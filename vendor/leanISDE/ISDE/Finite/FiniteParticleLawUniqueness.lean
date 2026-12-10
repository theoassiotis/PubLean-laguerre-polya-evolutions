import ISDE.Finite.FiniteParticleFromMatrix
import MatrixBougerol.GeneralSDELawTransport
import MatrixBougerol.JointInMeasureConvergence

/-! Law uniqueness beyond the choice of Brownian space for the finite SDE
on the strict positive chamber. Global Lipschitz cutoffs agree with each
strict solution throughout every fixed compact time prefix eventually. -/

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal ISDE.Approximation CauchyMoments
open MatrixBougerol.DeterministicExponentialIto (continuousLocalIto_of_zero)

private noncomputable def strictExhaustion (N : ℕ) :
    CompactExhaustion (strictPositiveFiniteChamber N) := by
  letI := (isOpen_strictPositiveFiniteChamber N).locallyCompactSpace
  exact CompactExhaustion.choice _

noncomputable def strictCompact (N n : ℕ) : Set (Fin N → ℝ) :=
  Subtype.val '' strictExhaustion N n

noncomputable def strictInterior (N n : ℕ) : Set (Fin N → ℝ) :=
  Subtype.val '' interior (strictExhaustion N n)

theorem isCompact_strictCompact (N n : ℕ) : IsCompact (strictCompact N n) :=
  ((strictExhaustion N).isCompact n).image continuous_subtype_val

theorem strictCompact_subset (N n : ℕ) : strictCompact N n ⊆ strictPositiveFiniteChamber N :=
  fun _ ⟨x, _, he⟩ => he ▸ x.property

theorem isOpen_strictInterior (N n : ℕ) : IsOpen (strictInterior N n) :=
  (isOpen_strictPositiveFiniteChamber N).isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior

theorem strictInterior_subset (N n : ℕ) : strictInterior N n ⊆ strictCompact N n :=
  image_mono interior_subset

theorem strictCompact_mono (N : ℕ) {n m : ℕ} (h : n ≤ m) :
    strictCompact N n ⊆ strictCompact N m :=
  image_mono ((strictExhaustion N).subset h)

theorem strictCompact_subset_strictInterior_of_lt (N : ℕ) {n m : ℕ} (h : n < m) :
    strictCompact N n ⊆ strictInterior N m :=
  image_mono ((strictExhaustion N).subset_interior h)

theorem eventually_subset_strictInterior {N : ℕ} {A : Set (Fin N → ℝ)}
    (hA : IsCompact A) (hAU : A ⊆ strictPositiveFiniteChamber N) :
    ∀ᶠ n : ℕ in atTop, A ⊆ strictInterior N n := by
  let S := (Subtype.val : strictPositiveFiniteChamber N → Fin N → ℝ) ⁻¹' A
  have hS : IsCompact S := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    change IsCompact ((Subtype.val : strictPositiveFiniteChamber N → Fin N → ℝ) ''
      ((Subtype.val : strictPositiveFiniteChamber N → Fin N → ℝ) ⁻¹' A))
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hAU]
    exact hA
  obtain ⟨n, hn⟩ := (strictExhaustion N).exists_superset_of_isCompact hS
  refine eventually_atTop.mpr ⟨n + 1, fun m hm x hx => ?_⟩
  exact ⟨⟨x, hAU hx⟩, (strictExhaustion N).subset_interior (by omega : n < m) (hn hx), rfl⟩

theorem compare_on_prefix {N : ℕ} {U K : Set (Fin N → ℝ)}
    (hU : IsOpen U) (hK : IsClosed K) (hUK : U ⊆ K)
    (V W : ℝ≥0 → Fin N → ℝ) (hWc : Continuous W) (h0 : V 0 = W 0)
    (T : ℝ≥0) (hc : ∀ t ≤ T, (∀ s ≤ t, V s ∈ K ∧ W s ∈ K) → ∀ s ≤ t, V s = W s)
    (hV : ∀ s ≤ T, V s ∈ U) :
    ∀ s ≤ T, V s = W s := by
  have hWU : ∀ t ≤ T, W t ∈ U := by
    by_contra! h
    obtain ⟨t, ht, hWt⟩ := h
    let C : Set ℝ≥0 := Icc 0 T ∩ W ⁻¹' Uᶜ
    have hC : IsCompact C := isCompact_Icc.inter_right (hU.isClosed_compl.preimage hWc)
    obtain ⟨r, hr, hrmin⟩ := hC.exists_isLeast ⟨t, ⟨bot_le, ht⟩, hWt⟩
    have hrT : r ≤ T := hr.1.2
    have hrPos : 0 < r := by
      by_contra! hn
      have he : r = 0 := le_antisymm hn bot_le
      exact hr.2 (he ▸ (h0 ▸ hV 0 bot_le))
    have hpre : MapsTo W (Ico 0 r) K := by
      intro s hs
      apply hUK
      by_contra hs'
      exact hs.2.not_ge (hrmin ⟨⟨bot_le, hs.2.le.trans hrT⟩, hs'⟩)
    have hclosed := hpre.closure_left hWc hK
    rw [closure_Ico (ne_of_lt hrPos)] at hclosed
    have heq := hc r hrT (fun s hs => ⟨hUK (hV s (hs.trans hrT)), hclosed ⟨bot_le, hs⟩⟩) r le_rfl
    exact hr.2 (heq ▸ hV r hrT)
  exact hc T le_rfl (fun s hs => ⟨hUK (hV s hs), hUK (hWU s hs)⟩)

private noncomputable def particleDiagonalCoeff {N : ℕ} (z : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if j = i then z i else 0

private theorem particleDiagonal_lipschitz {N : ℕ} (i j : Fin N) :
    LipschitzWith 1 (fun z => particleDiagonalCoeff z i j) := by
  by_cases h : j = i
  · simpa only [particleDiagonalCoeff, ite_eq_left h] using
      (LipschitzWith.eval (α := fun _ : Fin N => ℝ) i)
  · simpa only [particleDiagonalCoeff, ite_eq_right h] using
      ((LipschitzWith.const (α := Fin N → ℝ) (0 : ℝ)).weaken (by positivity : (0 : ℝ≥0) ≤ 1))

private theorem particleDiagonal_linearGrowth {N : ℕ} (z : Fin N → ℝ) (i j : Fin N) :
    ‖particleDiagonalCoeff z i j‖ ≤ 1 * (1 + ‖z‖) := by
  by_cases h : j = i
  · rw [particleDiagonalCoeff, ite_eq_left h, one_mul]
    exact (norm_le_pi_norm z i).trans (le_add_of_nonneg_left zero_le_one)
  · rw [particleDiagonalCoeff, ite_eq_right h, norm_zero]
    positivity

private theorem cutoffDrift_coordinate_lipschitz {N : ℕ} {b : (Fin N → ℝ) → Fin N → ℝ}
    {L : ℝ≥0} (hb : LipschitzWith L b) (i : Fin N) : LipschitzWith L (fun z => b z i) :=
  LipschitzWith.of_dist_le_mul fun z y => (dist_le_pi_dist _ _ i).trans (hb.dist_le_mul z y)

private theorem cutoffDrift_linearGrowth {N : ℕ} {b : (Fin N → ℝ) → Fin N → ℝ} {L : ℝ≥0}
    (hb : LipschitzWith L b) (z : Fin N → ℝ) (i : Fin N) :
    ‖b z i‖ ≤ ((L + ‖b 0‖₊ : ℝ≥0) : ℝ) * (1 + ‖z‖) := by
  have hd := hb.dist_le_mul z 0
  rw [dist_zero_right, dist_eq_norm] at hd
  calc
    _ ≤ ‖b z‖ := norm_le_pi_norm _ _
    _ ≤ ‖b z - b 0‖ + ‖b 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (b z - b 0) (b 0)
    _ ≤ (L : ℝ) * ‖z‖ + ‖b 0‖ := add_le_add_left hd _
    _ ≤ _ := by
      simp only [NNReal.coe_add, coe_nnnorm]
      nlinarith only [L.coe_nonneg, mul_nonneg (norm_nonneg (b 0)) (norm_nonneg z)]

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem particleDiagonalIto_sum (D : SourceBrownianBasis N Ω P)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hXa : StronglyAdapted D.filtration X)
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w)) (i : Fin N) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0, (∑ j, continuousLocalIto (D.brownian j) D.filtration
      (D.adapted j) (D.independent j) (fun t w => particleDiagonalCoeff (X t w) i j)
      (fun t => (particleDiagonal_lipschitz i j).continuous.comp_stronglyMeasurable (hXa t))
      (hXc.mono fun _ hc => (particleDiagonal_lipschitz i j).continuous.comp hc) T w) =
        unscaledParticleLocalIto D X hXa hXc i T w := by
  let J (j : Fin N) := continuousLocalIto (D.brownian j) D.filtration
    (D.adapted j) (D.independent j) (fun t w => particleDiagonalCoeff (X t w) i j)
    (fun t => (particleDiagonal_lipschitz i j).continuous.comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ hc => (particleDiagonal_lipschitz i j).continuous.comp hc)
  have hz (j : Fin N) : ∀ᵐ w ∂P, j ≠ i → ∀ T, J j T w = 0 := by
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    · exact (continuousLocalIto_of_zero (D.brownian j) D.filtration (D.adapted j) (D.independent j)
        (fun t w => particleDiagonalCoeff (X t w) i j)
        (fun t => (particleDiagonal_lipschitz i j).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (particleDiagonal_lipschitz i j).continuous.comp hc)
        (fun _ _ => ite_eq_right hj)).mono fun _ hw _ => hw
  have hi : J i = unscaledParticleLocalIto D X hXa hXc i := by
    unfold J unscaledParticleLocalIto
    apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
    funext t w
    simp [particleDiagonalCoeff]
  filter_upwards [ae_all_iff.mpr hz] with w hw T
  change (∑ j, J j T w) = _
  rw [Finset.sum_eq_single i, hi]
  · exact fun j _ hj => hw j hj T
  · simp

structure CutoffParticleSolution (D : SourceBrownianBasis N Ω P)
    (b : (Fin N → ℝ) → Fin N → ℝ) (x : Fin N → ℝ) where
  X : ℝ≥0 → Ω → Fin N → ℝ
  adapted : StronglyAdapted D.filtration X
  continuous : ∀ᵐ w ∂P, Continuous (fun t => X t w)
  initial : X 0 =ᵐ[P] fun _ => x
  equation : ∀ᵐ w ∂P, ∀ (T : ℝ≥0) (i : Fin N),
    X T w i - X 0 w i - (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal w) i) =
      ∑ j, continuousLocalIto (D.brownian j) D.filtration (D.adapted j) (D.independent j)
        (fun t w => particleDiagonalCoeff (X t w) i j)
        (fun t => (particleDiagonal_lipschitz i j).continuous.comp_stronglyMeasurable (adapted t))
        (continuous.mono fun _ hc => (particleDiagonal_lipschitz i j).continuous.comp hc) T w

theorem exists_cutoffParticleSolution (D : SourceBrownianBasis N Ω P)
    (b : (Fin N → ℝ) → Fin N → ℝ) {L : ℝ≥0} (hb : LipschitzWith L b) (x : Fin N → ℝ) :
    Nonempty (CutoffParticleSolution D b x) := by
  obtain ⟨Y, hYa, hYc, _, _, hY0, _, _, hYeq⟩ :=
    MatrixBougerol.GeneralL2PicardSDE.exists_general_sde N N D.B D.brownian D.filtration D.adapted D.independent
      b particleDiagonalCoeff L 1 (L + ‖b 0‖₊) 1 (cutoffDrift_coordinate_lipschitz hb)
      particleDiagonal_lipschitz (cutoffDrift_linearGrowth hb) particleDiagonal_linearGrowth
      (fun _ => x) stronglyMeasurable_const (memLp_const _)
  exact ⟨⟨Y, hYa, hYc, hY0, hYeq⟩⟩

theorem CutoffParticleSolution.diagonal_equation {D : SourceBrownianBasis N Ω P}
    {b : (Fin N → ℝ) → Fin N → ℝ} {x : Fin N → ℝ} (Y : CutoffParticleSolution D b x) :
    ∀ᵐ w ∂P, ∀ (T : ℝ≥0) (i : Fin N),
      Y.X T w i - Y.X 0 w i - (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y.X r.toNNReal w) i) =
        unscaledParticleLocalIto D Y.X Y.adapted Y.continuous i T w := by
  filter_upwards [Y.equation, ae_all_iff.mpr (particleDiagonalIto_sum D Y.X Y.adapted Y.continuous)] with w he hi
  exact fun t i => (he t i).trans (hi i t)

private theorem CutoffParticleSolution.equation_from_start {D : SourceBrownianBasis N Ω P}
    {b : (Fin N → ℝ) → Fin N → ℝ} {x : Fin N → ℝ} (Y : CutoffParticleSolution D b x)
    (i : Fin N) (T : ℝ≥0) :
    (fun w => Y.X T w i) =ᵐ[P] fun w => x i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y.X r.toNNReal w) i) +
      ∑ j, continuousLocalIto (D.brownian j) D.filtration (D.adapted j) (D.independent j)
        (fun t w => particleDiagonalCoeff (Y.X t w) i j)
        (fun t => (particleDiagonal_lipschitz i j).continuous.comp_stronglyMeasurable (Y.adapted t))
        (Y.continuous.mono fun _ hc => (particleDiagonal_lipschitz i j).continuous.comp hc) T w := by
  filter_upwards [Y.initial,Y.equation] with w h0 hw
  have he := hw T i
  change Y.X 0 w = x at h0
  rw [h0] at he
  linarith only [he]

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]

theorem cutoffParticleSolution_joint_identDistrib
    {D : SourceBrownianBasis N Ω P} {E : SourceBrownianBasis N Ω' Q}
    (hD : iIndepFun (fun i w t => D.B i t w) P)
    (hE : iIndepFun (fun i w t => E.B i t w) Q)
    {b : (Fin N → ℝ) → Fin N → ℝ} {L : ℝ≥0} (hb : LipschitzWith L b) {x : Fin N → ℝ}
    (X : CutoffParticleSolution D b x) (Y : CutoffParticleSolution E b x) :
    IdentDistrib (fun w => ((fun t => X.X t w), (fun p : Fin N × ℝ≥0 => D.B p.1 p.2 w)))
      (fun w => ((fun t => Y.X t w), (fun p : Fin N × ℝ≥0 => E.B p.1 p.2 w))) P Q :=
  MatrixBougerol.GeneralSDELawTransport.globally_lipschitz_solution_joint_identDistrib N N
    D.B D.brownian D.filtration D.adapted D.independent hD D.cross D.joint
    E.B E.brownian E.filtration E.adapted E.independent hE E.cross E.joint
    b particleDiagonalCoeff L 1 (L + ‖b 0‖₊) 1 (cutoffDrift_coordinate_lipschitz hb)
    particleDiagonal_lipschitz (cutoffDrift_linearGrowth hb) particleDiagonal_linearGrowth
    x X.X Y.X X.adapted Y.adapted X.continuous Y.continuous
    X.equation_from_start Y.equation_from_start

theorem eventually_eq_cutoffParticleSolution {D : SourceBrownianBasis N Ω P}
    {η : ℝ} {x : strictPositiveFiniteChamber N} (T : ℝ≥0)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hXa : StronglyAdapted D.filtration X)
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hX0 : X 0 =ᵐ[P] fun _ => x.val)
    (hXs : ∀ᵐ w ∂P, ∀ t ≤ T, X t w ∈ strictPositiveFiniteChamber N)
    (hXeq : ∀ᵐ w ∂P, ∀ t ≤ T, ∀ i, X t w i = x.val i +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (X r.toNNReal w) i) +
        unscaledParticleLocalIto D X hXa hXc i t w)
    (b : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (hb : ∀ n, EqOn (unscaledInteractingDrift η) (b n) (strictCompact N n))
    (Y : ∀ n, CutoffParticleSolution D (b n) x.val) :
    ∀ᵐ w ∂P, ∀ᶠ n in atTop, ∀ s ≤ T, X s w = (Y n).X s w := by
  have hX : ∀ᵐ w ∂P, ∀ t ≤ T, ∀ i,
      X t w i - X 0 w i - (∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (X r.toNNReal w) i) =
        unscaledParticleLocalIto D X hXa hXc i t w := by
    filter_upwards [hX0, hXeq] with w h0 he t ht i
    change X 0 w = x.val at h0
    rw [h0]
    linarith only [he t ht i]
  have hY (n : ℕ) : ∀ᵐ w ∂P, ∀ T : ℝ≥0, (∀ s ≤ T, (Y n).X s w ∈ strictCompact N n) → ∀ i,
      (Y n).X T w i - (Y n).X 0 w i -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), unscaledInteractingDrift η ((Y n).X r.toNNReal w) i) =
          unscaledParticleLocalIto D (Y n).X (Y n).adapted (Y n).continuous i T w := by
    filter_upwards [(Y n).diagonal_equation] with w he T hT i
    have hInt : (∫ r in Ioc (0 : ℝ) (T : ℝ), unscaledInteractingDrift η ((Y n).X r.toNNReal w) i) =
        ∫ r in Ioc (0 : ℝ) (T : ℝ), b n ((Y n).X r.toNNReal w) i := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact congrFun (hb n (hT _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))) i
    rw [hInt]
    exact he T i
  have h0 (n : ℕ) : X 0 =ᵐ[P] (Y n).X 0 := hX0.trans (Y n).initial.symm
  have hu (n : ℕ) := unscaledParticle_pathwise_unique_on_compact_prefix_through D η (T : WithTop ℝ≥0)
    (isCompact_strictCompact N n) (strictCompact_subset N n) X (Y n).X
    hXa (Y n).adapted hXc (Y n).continuous (h0 n)
    (hX.mono fun _ he t ht _ => he t (WithTop.coe_le_coe.mp ht))
    ((hY n).mono fun _ he t _ => he t)
  filter_upwards [hXc, hXs, ae_all_iff.mpr (fun n => (Y n).continuous),
    ae_all_iff.mpr h0, ae_all_iff.mpr hu] with w hc hs hy h0 hu
  let A := (fun t => X t w) '' Icc (0 : ℝ≥0) T
  have hA : IsCompact A := isCompact_Icc.image hc
  have hAU : A ⊆ strictPositiveFiniteChamber N := by
    rintro _ ⟨t, ht, rfl⟩
    exact hs t ht.2
  filter_upwards [eventually_subset_strictInterior hA hAU] with n hn
  exact compare_on_prefix (isOpen_strictInterior N n) (isCompact_strictCompact N n).isClosed
    (strictInterior_subset N n) (fun t => X t w) (fun t => (Y n).X t w) (hy n) (h0 n) T
    (fun t ht => hu n t (WithTop.coe_le_coe.mpr ht))
    (fun s hst => hn (mem_image_of_mem _ ⟨bot_le, hst⟩))

private theorem identDistrib_of_ae_eventually_eq {S : Type*} [MeasurableSpace S]
    {f : Ω → S} {g : Ω' → S} {F : ℕ → Ω → S} {G : ℕ → Ω' → S}
    (hf : Measurable f) (hg : Measurable g)
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (hLaw : ∀ n, IdentDistrib (F n) (G n) P Q)
    (hAf : ∀ᵐ w ∂P, ∀ᶠ n in atTop, F n w = f w)
    (hAg : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, G n w = g w) : IdentDistrib f g P Q := by
  refine ⟨hf.aemeasurable, hg.aemeasurable, ?_⟩
  ext s hs
  let φ : S → ℝ := s.indicator (fun _ => 1)
  have hφ : Measurable φ := measurable_const.indicator hs
  have hb (y : S) : ‖φ y‖ ≤ 1 := by
    by_cases hy : y ∈ s <;> simp [φ, hy]
  have hp : Tendsto (fun n => ∫ w, φ (F n w) ∂P) atTop (𝓝 (∫ w, φ (f w) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hφ.comp (hF n)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun w => hb (F n w))
      (hAf.mono fun w hw => tendsto_const_nhds.congr' (hw.mono fun _ he => (congrArg φ he).symm))
  have hq : Tendsto (fun n => ∫ w, φ (G n w) ∂Q) atTop (𝓝 (∫ w, φ (g w) ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hφ.comp (hG n)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun w => hb (G n w))
      (hAg.mono fun w hw => tendsto_const_nhds.congr' (hw.mono fun _ he => (congrArg φ he).symm))
  have hEach (n : ℕ) : (∫ w, φ (F n w) ∂P) = ∫ w, φ (G n w) ∂Q :=
    ((hLaw n).comp hφ).integral_eq
  have hlim := tendsto_nhds_unique hp (hq.congr fun n => (hEach n).symm)
  rw [← integral_map hf.aemeasurable hφ.aestronglyMeasurable,
    ← integral_map hg.aemeasurable hφ.aestronglyMeasurable] at hlim
  have hpFin : (P.map f) s ≠ ⊤ := by rw [Measure.map_apply hf hs]; exact measure_ne_top _ _
  have hqFin : (Q.map g) s ≠ ⊤ := by rw [Measure.map_apply hg hs]; exact measure_ne_top _ _
  apply (measureReal_eq_measureReal_iff hpFin hqFin).mp
  simpa only [φ, integral_indicator_const _ hs, smul_eq_mul, mul_one] using hlim

omit [IsProbabilityMeasure P] in
private theorem measurable_capped_joint_particle_path (D : SourceBrownianBasis N Ω P)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hXa : StronglyAdapted D.filtration X) (T : ℝ≥0) :
    Measurable fun w => ((fun t => X (min t T) w), (fun p : Fin N × ℝ≥0 => D.B p.1 p.2 w)) :=
  (measurable_pi_iff.mpr fun t => ((hXa (min t T)).mono (D.filtration.le _)).measurable).prodMk
    (measurable_pi_iff.mpr fun p => ((D.adapted p.1 p.2).mono (D.filtration.le _)).measurable)

/-- Bounded-prefix comparison for the particle equation. Its solution paths
need satisfy the equation and stay strictly positive and ordered only through T. -/
theorem strictParticle_joint_identDistrib_on_prefix_of
    {D : SourceBrownianBasis N Ω P} {E : SourceBrownianBasis N Ω' Q}
    {η : ℝ} {x : strictPositiveFiniteChamber N} (T : ℝ≥0)
    (hD : iIndepFun (fun i w t => D.B i t w) P)
    (hE : iIndepFun (fun i w t => E.B i t w) Q)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (Y : ℝ≥0 → Ω' → Fin N → ℝ)
    (hXa : StronglyAdapted D.filtration X) (hYa : StronglyAdapted E.filtration Y)
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hYc : ∀ᵐ w ∂Q, Continuous (fun t => Y t w))
    (hX0 : X 0 =ᵐ[P] fun _ => x.val) (hY0 : Y 0 =ᵐ[Q] fun _ => x.val)
    (hXs : ∀ᵐ w ∂P, ∀ t ≤ T, X t w ∈ strictPositiveFiniteChamber N)
    (hYs : ∀ᵐ w ∂Q, ∀ t ≤ T, Y t w ∈ strictPositiveFiniteChamber N)
    (hXeq : ∀ᵐ w ∂P, ∀ t ≤ T, ∀ i, X t w i = x.val i +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (X r.toNNReal w) i) +
        unscaledParticleLocalIto D X hXa hXc i t w)
    (hYeq : ∀ᵐ w ∂Q, ∀ t ≤ T, ∀ i, Y t w i = x.val i +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (Y r.toNNReal w) i) +
        unscaledParticleLocalIto E Y hYa hYc i t w) :
    IdentDistrib
      (fun w => ((fun t => X (min t T) w), (fun p : Fin N × ℝ≥0 => D.B p.1 p.2 w)))
      (fun w => ((fun t => Y (min t T) w), (fun p : Fin N × ℝ≥0 => E.B p.1 p.2 w))) P Q := by
  have hB (n : ℕ) := exists_unscaledInteractingDrift_cutoff η
    (isCompact_strictCompact N n) (strictCompact_subset N n)
  choose b L hLip hEq using hB
  let Xn (n : ℕ) := Classical.choice (exists_cutoffParticleSolution D (b n) (hLip n) x.val)
  let Yn (n : ℕ) := Classical.choice (exists_cutoffParticleSolution E (b n) (hLip n) x.val)
  let cap (p : (ℝ≥0 → Fin N → ℝ) × ((Fin N × ℝ≥0) → ℝ)) := (fun t => p.1 (min t T), p.2)
  have hcap : Measurable cap :=
    (measurable_pi_iff.mpr fun t => (measurable_pi_apply (min t T)).comp measurable_fst).prodMk
      measurable_snd
  refine identDistrib_of_ae_eventually_eq
    (measurable_capped_joint_particle_path D X hXa T)
    (measurable_capped_joint_particle_path E Y hYa T)
    (fun n => measurable_capped_joint_particle_path D (Xn n).X (Xn n).adapted T)
    (fun n => measurable_capped_joint_particle_path E (Yn n).X (Yn n).adapted T)
    (fun n => (cutoffParticleSolution_joint_identDistrib hD hE (hLip n) (Xn n) (Yn n)).comp hcap) ?_ ?_
  · filter_upwards [eventually_eq_cutoffParticleSolution T X hXa hXc hX0 hXs hXeq b hEq Xn] with w hw
    filter_upwards [hw] with n hn
    exact Prod.ext (funext fun t => (hn _ (min_le_right _ _)).symm) rfl
  · filter_upwards [eventually_eq_cutoffParticleSolution T Y hYa hYc hY0 hYs hYeq b hEq Yn] with w hw
    filter_upwards [hw] with n hn
    exact Prod.ext (funext fun t => (hn _ (min_le_right _ _)).symm) rfl

/-- The capped solution path through a deterministic horizon has the same joint law with
the complete Brownian family on any Brownian space, for a strict deterministic start. -/
theorem StrictParticleSolution.joint_identDistrib_on_prefix
    {D : SourceBrownianBasis N Ω P} {E : SourceBrownianBasis N Ω' Q}
    {η : ℝ} {x : strictPositiveFiniteChamber N}
    (X : StrictParticleSolution D η x) (Y : StrictParticleSolution E η x)
    (hD : iIndepFun (fun i w t => D.B i t w) P)
    (hE : iIndepFun (fun i w t => E.B i t w) Q) (T : ℝ≥0) :
    IdentDistrib
      (fun w => ((fun t => X.X (min t T) w), (fun p : Fin N × ℝ≥0 => D.B p.1 p.2 w)))
      (fun w => ((fun t => Y.X (min t T) w), (fun p : Fin N × ℝ≥0 => E.B p.1 p.2 w))) P Q :=
  strictParticle_joint_identDistrib_on_prefix_of T hD hE X.X Y.X X.adapted Y.adapted
    X.continuous Y.continuous X.initial Y.initial
    (X.strict.mono fun _ h t _ => h t) (Y.strict.mono fun _ h t _ => h t)
    (X.equation.mono fun _ h t _ => h t) (Y.equation.mono fun _ h t _ => h t)

/-- Terminal law uniqueness for (4) at deterministic strict positive starts. -/
theorem StrictParticleSolution.terminal_identDistrib
    {D : SourceBrownianBasis N Ω P} {E : SourceBrownianBasis N Ω' Q}
    {η : ℝ} {x : strictPositiveFiniteChamber N}
    (X : StrictParticleSolution D η x) (Y : StrictParticleSolution E η x)
    (hD : iIndepFun (fun i w t => D.B i t w) P)
    (hE : iIndepFun (fun i w t => E.B i t w) Q) (T : ℝ≥0) :
    IdentDistrib (X.X T) (Y.X T) P Q := by
  let get (p : (ℝ≥0 → Fin N → ℝ) × ((Fin N × ℝ≥0) → ℝ)) := p.1 T
  have hg : Measurable get := (measurable_pi_apply T).comp measurable_fst
  simpa only [get, Function.comp_def, min_self] using (X.joint_identDistrib_on_prefix Y hD hE T).comp hg

/-- The finite matrix spectral semigroup gives the terminal law of every
strict solution of (4) from the same deterministic positive simple row. -/
theorem StrictParticleSolution.terminal_law_eq_finiteMatrixEigenvalueSemigroup
    {D : SourceBrownianBasis N Ω P} {η : ℝ} {x : strictPositiveFiniteChamber N}
    (X : StrictParticleSolution D η x) (hD : iIndepFun (fun i w t => D.B i t w) P) (T : ℝ≥0) :
    P.map (X.X T) = ((finiteMatrixEigenvalueSemigroup η N).kernel T
      ⟨x.val, x.property.1.antitone, fun i => (x.property.2 i).le⟩).map
        (Subtype.val : WFin N → Fin N → ℝ) := by
  obtain ⟨E, hE, Y, hY⟩ := exists_strictParticleSolution_realizing_finiteMatrixEigenvalueSemigroup η x
  exact (X.terminal_identDistrib Y hD hE T).map_eq.trans (hY T).symm

/-- The complete strict solution and its Brownian family have a unique joint law
on the product measurable path spaces. -/
theorem StrictParticleSolution.joint_identDistrib
    {D : SourceBrownianBasis N Ω P} {E : SourceBrownianBasis N Ω' Q}
    {η : ℝ} {x : strictPositiveFiniteChamber N}
    (X : StrictParticleSolution D η x) (Y : StrictParticleSolution E η x)
    (hD : iIndepFun (fun i w t => D.B i t w) P)
    (hE : iIndepFun (fun i w t => E.B i t w) Q) :
    IdentDistrib
      (fun w => ((fun t => X.X t w), (fun p : Fin N × ℝ≥0 => D.B p.1 p.2 w)))
      (fun w => ((fun t => Y.X t w), (fun p : Fin N × ℝ≥0 => E.B p.1 p.2 w))) P Q := by
  classical
  let Z (t : ℝ≥0) (w : Ω) := (X.X t w, fun i : Fin N => D.B i t w)
  let W (t : ℝ≥0) (w : Ω') := (Y.X t w, fun i : Fin N => E.B i t w)
  have hZ : Measurable fun w t => Z t w := measurable_pi_iff.mpr fun t =>
    ((X.adapted t).mono (D.filtration.le _)).measurable.prodMk
      (measurable_pi_iff.mpr fun i => ((D.adapted i t).mono (D.filtration.le _)).measurable)
  have hW : Measurable fun w t => W t w := measurable_pi_iff.mpr fun t =>
    ((Y.adapted t).mono (E.filtration.le _)).measurable.prodMk
      (measurable_pi_iff.mpr fun i => ((E.adapted i t).mono (E.filtration.le _)).measurable)
  have hLaw : IdentDistrib (fun w t => Z t w) (fun w t => W t w) P Q := by
    apply MatrixBougerol.JointInMeasureConvergence.identDistrib_of_finite_restrictions
      Z W hZ.aemeasurable hW.aemeasurable
    intro I
    let T := I.sup id
    let project (p : (ℝ≥0 → Fin N → ℝ) × ((Fin N × ℝ≥0) → ℝ)) (t : I) :=
      (p.1 t.val, fun i : Fin N => p.2 (i, t.val))
    have hm : Measurable project := measurable_pi_iff.mpr fun t =>
      ((measurable_pi_apply t.val).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun i => (measurable_pi_apply (i, t.val)).comp measurable_snd)
    have hIT (t : I) : t.val ≤ T := Finset.le_sup (f := id) t.property
    have h₁ : (project ∘ fun w => ((fun t => X.X (min t T) w), fun p => D.B p.1 p.2 w)) =
        fun w => I.restrict (Z · w) := by
      funext w t
      exact Prod.ext (congrArg (fun s => X.X s w) (min_eq_left (hIT t))) rfl
    have h₂ : (project ∘ fun w => ((fun t => Y.X (min t T) w), fun p => E.B p.1 p.2 w)) =
        fun w => I.restrict (W · w) := by
      funext w t
      exact Prod.ext (congrArg (fun s => Y.X s w) (min_eq_left (hIT t))) rfl
    rw [← h₁, ← h₂]
    exact (X.joint_identDistrib_on_prefix Y hD hE T).comp hm
  let join (p : ℝ≥0 → (Fin N → ℝ) × (Fin N → ℝ)) :=
    ((fun t => (p t).1), (fun it : Fin N × ℝ≥0 => (p it.2).2 it.1))
  have hj : Measurable join :=
    (measurable_pi_iff.mpr fun t => measurable_fst.comp (measurable_pi_apply t)).prodMk
      (measurable_pi_iff.mpr fun it =>
        ((measurable_pi_apply it.1).comp measurable_snd).comp (measurable_pi_apply it.2))
  exact hLaw.comp hj

end ISDE.Finite
