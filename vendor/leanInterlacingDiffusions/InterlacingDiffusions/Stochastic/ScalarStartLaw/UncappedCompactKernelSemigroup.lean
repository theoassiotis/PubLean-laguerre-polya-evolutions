module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactSourceKilledPositivity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReversibleKernelTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryTimeIntegral

/-! The actual uncapped compact kernel has the semigroup and discounted
Poisson identities on the same compact domain. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ}
  (F : UncappedCompactScalarKernelFamily a b l u hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)

/-- All three time columns fit below a single stage cap. Its actual restart
identity therefore yields Chapman–Kolmogorov for the physical uncapped exit. -/
theorem chapman_kolmogorov
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Ioo l u) (s t : ℝ≥0) :
    F.kernel R hI (x,s+t) = (F.kernel R hI (x,s)).bind
      (fun y => extendStartKernel measurableSet_Ioo (F.kernel R hI) (y,t)) := by
  obtain ⟨n,hn⟩ := scalarInteriorHorizon_covers (s+t)
  have hs : s < scalarInteriorHorizon n := le_self_add.trans_lt hn
  have ht : t < scalarInteriorHorizon n := le_add_self.trans_lt hn
  have he (y : ℝ) : extendStartKernel measurableSet_Ioo (F.kernel R hI) (y,t) =
      extendStartKernel measurableSet_Ioo (F n).kernel (y,t) := by
    by_cases hy : y ∈ Ioo l u
    · rw [extendStartKernel_apply_of_mem measurableSet_Ioo _ _ hy,
        extendStartKernel_apply_of_mem measurableSet_Ioo _ _ hy,
        F.kernel_eq_stage_of_lt R hI ⟨y,hy⟩ t n ht]
    · rw [extendStartKernel_apply_of_notMem measurableSet_Ioo _ _ hy,
        extendStartKernel_apply_of_notMem measurableSet_Ioo _ _ hy]
  rw [F.kernel_eq_stage_of_lt R hI x (s+t) n hn, F.kernel_eq_stage_of_lt R hI x s n hs]
  simp_rw [he]
  simpa only [CompactScalarKernelFamily.kernel_apply, ScalarStoppedPrefixSDE.killedLaw, univ_inter] using
    (F n).restart_of_regular R hI hnull x s t hn (D := univ) MeasurableSet.univ

/-- The true uncapped compact killed law has positive mass on each open set
that meets its interior. -/
theorem kernel_pos_of_isOpen
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Ioo l u) {t : ℝ≥0} (ht : 0 < t) {O : Set ℝ} (hO : IsOpen O)
    (hON : (O ∩ Ioo l u).Nonempty) : 0 < F.kernel R hI (x,t) O := by
  obtain ⟨n,hn⟩ := scalarInteriorHorizon_covers t
  rw [F.kernel_eq_stage_of_lt R hI x t n hn]
  exact (F n).kernel_pos_of_isOpen R hI hnull x ht hn hO hON

/-- The time integral of the actual uncapped compact kernel on a bounded
continuous test is the checked Dirichlet Poisson solution. -/
theorem kernel_timeIntegral_eq_compactDirichletResolvent
    (x : Ioo l u) {A C rate : ℝ} (hAl : A < l) (huC : u < C) (hSeg : Icc A C ⊆ I)
    (hRate : 0 < rate) (f : ℝ →ᵇ ℝ) :
    (∫ t, (∫ z, f z ∂F.kernel R hI (x,t.toNNReal)) ∂scalarResolventTimeMeasure rate) =
      R.compactDirichletResolvent hAl (x.property.1.trans x.property.2) huC hSeg hRate
        f f.continuous.continuousOn x.val := by
  calc
    _ = ∫ ω, (F.horizonFamily x).discountOccupation rate f ω ∂P := by
      simpa only [F.kernel_apply] using ((F.horizonFamily x).discountOccupation_eq_timeIntegral
        R x.property.1 x.property.2 hI hRate f).symm
    _ = _ := ((F.horizonFamily x).discountOccupation_eq_compactDirichletResolvent
      R hAl x.property.1 x.property.2 huC hSeg rate hRate f f.continuous.continuousOn).2

/-- Acting with the actual compact kernel advances each time argument
in an integral against a finite time measure. -/
theorem kernel_integral_shift
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Ioo l u) (s : ℝ≥0) (ν : Measure ℝ) [IsFiniteMeasure ν] (f : ℝ →ᵇ ℝ) :
    (∫ y, (∫ r, (∫ z, f z ∂extendStartKernel measurableSet_Ioo (F.kernel R hI)
      (y,r.toNNReal)) ∂ν) ∂F.kernel R hI (x,s)) =
      ∫ r, (∫ z, f z ∂F.kernel R hI (x,s+r.toNNReal)) ∂ν := by
  let K := extendStartKernel measurableSet_Ioo (F.kernel R hI)
  let μ := F.kernel R hI (x,s)
  let : IsFiniteKernel (F.kernel R hI) := F.kernel_finite R hI
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (F.kernel R hI (x,s)))
  have hK (q : ℝ × ℝ≥0) : K q univ ≤ 1 :=
    extendStartKernel_mass_le_one measurableSet_Ioo _ (F.kernel_mass_le_one R hI) q
  let g (q : ℝ × ℝ) := ∫ z, f z ∂K (q.1,q.2.toNNReal)
  have hg : StronglyMeasurable g :=
    (f.continuous.measurable.stronglyMeasurable.integral_kernel (κ := K)).comp_measurable
      (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))
  have hi : Integrable g (μ.prod ν) :=
    (integrable_const ‖f‖).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun q => norm_integral_boundedContinuous_le_of_mass_le_one _ (hK _) f)
  change (∫ y, (∫ r, g (y,r) ∂ν) ∂μ) = _
  rw [integral_integral_swap (f := fun y r => g (y,r)) hi]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  let κ := K.comap (fun y : ℝ => (y,r.toNNReal)) (measurable_id.prodMk measurable_const)
  let : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun y => hK (y,r.toNNReal)⟩⟩
  have he : F.kernel R hI (x,s+r.toNNReal) = μ.bind κ :=
    F.chapman_kolmogorov R hI hnull x s r.toNNReal
  change (∫ y, (∫ z, f z ∂κ y) ∂μ) = ∫ z, f z ∂F.kernel R hI (x,s+r.toNNReal)
  rw [he]
  exact (integral_bind_finiteKernel_bounded μ κ f f.continuous.measurable ‖f‖
    f.norm_coe_le_norm).symm

/-- The finite-time-measure shift for the positive discount measure. -/
theorem kernel_timeIntegral_shift
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Ioo l u) (s : ℝ≥0) {rate : ℝ} (hRate : 0 < rate) (f : ℝ →ᵇ ℝ) :
    (∫ y, (∫ r, (∫ z, f z ∂extendStartKernel measurableSet_Ioo (F.kernel R hI)
      (y,r.toNNReal)) ∂scalarResolventTimeMeasure rate) ∂F.kernel R hI (x,s)) =
      ∫ r, (∫ z, f z ∂F.kernel R hI (x,s+r.toNNReal)) ∂scalarResolventTimeMeasure rate := by
  let : IsFiniteMeasure (scalarResolventTimeMeasure rate) := scalarResolventTimeMeasure_isFinite hRate
  exact F.kernel_integral_shift R hI hnull x s _ f

/-- The semigroup applied to its discounted occupation test is the
exponentially rescaled time tail of the actual killed marginals. -/
theorem kernel_timeIntegral_shift_eq_exponential_tail
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Ioo l u) (s : ℝ≥0) {rate : ℝ} (hRate : 0 < rate) (f : ℝ →ᵇ ℝ) :
    (∫ y, (∫ r, (∫ z, f z ∂extendStartKernel measurableSet_Ioo (F.kernel R hI)
      (y,r.toNNReal)) ∂scalarResolventTimeMeasure rate) ∂F.kernel R hI (x,s)) =
      Real.exp (rate * (s : ℝ)) *
        ∫ r in Ioi (s : ℝ), Real.exp (-rate * r) * (∫ z, f z ∂F.kernel R hI (x,r.toNNReal)) := by
  rw [F.kernel_timeIntegral_shift R hI hnull x s hRate f, integral_scalarResolventTimeMeasure]
  let v (t : ℝ) := ∫ z, f z ∂F.kernel R hI (x,t.toNNReal)
  have hPre : (fun r : ℝ => r + (s : ℝ)) ⁻¹' Ioi (s : ℝ) = Ioi 0 := by
    ext r
    simp only [mem_preimage, mem_Ioi]
    exact lt_add_iff_pos_left _
  have hTrans := (measurePreserving_add_right volume (s : ℝ)).setIntegral_preimage_emb
    (Homeomorph.addRight (s : ℝ)).measurableEmbedding
    (fun r => Real.exp (-rate * r) * v r) (Ioi (s : ℝ))
  rw [hPre] at hTrans
  calc
    _ = ∫ r in Ioi (0 : ℝ), Real.exp (rate * (s : ℝ)) *
        (Real.exp (-rate * (r + (s : ℝ))) * v (r + (s : ℝ))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hr' : 0 ≤ r := le_of_lt hr
      have hAdd : s + r.toNNReal = (r + (s : ℝ)).toNNReal := by
        apply NNReal.eq
        rw [NNReal.coe_add, Real.coe_toNNReal _ hr', Real.coe_toNNReal _ (add_nonneg hr' s.coe_nonneg)]
        exact add_comm _ _
      change Real.exp (-rate * r) * (∫ z, f z ∂F.kernel R hI (x,s+r.toNNReal)) =
        Real.exp (rate * (s : ℝ)) * (Real.exp (-rate * (r + (s : ℝ))) * v (r + (s : ℝ)))
      rw [hAdd, ← mul_assoc, ← Real.exp_add]
      change Real.exp (-rate * r) * v (r + (s : ℝ)) = _
      congr 2
      ring
    _ = _ := by rw [integral_const_mul, hTrans]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactScalarKernelFamily
