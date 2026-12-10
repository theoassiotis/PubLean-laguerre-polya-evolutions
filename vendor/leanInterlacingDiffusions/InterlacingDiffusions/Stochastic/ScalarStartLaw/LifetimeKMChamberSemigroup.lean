module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKMConvolution
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimePositiveDensity

/-! Ordered Andréief gives the actual collision-killed chamber composition. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal BigOperators ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {I : Set ℝ} {n : ℕ} (p : (I × ScalarPositiveTime) → ℝ → ℝ)

private theorem measurable_uncurry_determinantKernel {d : ℝ → ℝ → ℝ}
    (hd : Measurable (uncurry d)) :
    Measurable (uncurry (determinantKernel (n := n) d)) := by
  change Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
    (Matrix.of (fun i j => d (q.1 i) (q.2 j))).det)
  simp_rw [Matrix.det_apply', Matrix.of_apply]
  apply Finset.measurable_fun_sum
  intro σ _
  apply measurable_const.mul
  apply Finset.measurable_fun_prod
  intro i _
  have hm : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) => (q.1 (σ i),q.2 i)) :=
    ((measurable_pi_apply (σ i)).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact hd.comp hm

private theorem determinantKernel_realStartDensity_eq_zero (t : ScalarPositiveTime)
    {y : Fin n → ℝ} (hy : y ∉ scalarInteriorProduct I n) (z : Fin n → ℝ) :
    determinantKernel (realStartDensity p t) y z = 0 := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, y i ∈ I from hy)
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  simp [realStartDensity,hi]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

/-- Positive-time convolution of the actual determinant rows in ambient space.
Measurable density versions are sufficient because the scalar composition and
the signed determinant inequalities hold in the relevant completed measures. -/
theorem lifetimeKMPositiveKernel_bind_of_regular
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hp : Measurable (uncurry p)) (hp0 : ∀ q z, 0 ≤ p q z)
    (hRows : ∀ q, F.kernel R (q.1,q.2.val) = volume.withDensity (fun z => ENNReal.ofReal (p q z)))
    (s t : ScalarPositiveTime) (x : interiorStrictChamber I n) :
    let u : ScalarPositiveTime := ⟨s.val+t.val,add_pos_of_pos_of_nonneg s.property bot_le⟩
    lifetimeKMPositiveKernel p (x,u) =
      (lifetimeKMPositiveKernel p (x,s)).bind
        (densityKernel ((Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n))
          (fun y z => ENNReal.ofReal (determinantKernel (realStartDensity p t) y z))) := by
  let u : ScalarPositiveTime := ⟨s.val+t.val,add_pos_of_pos_of_nonneg s.property bot_le⟩
  let M := (Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)
  let d (r : ScalarPositiveTime) := determinantKernel (n := n) (realStartDensity p r)
  let k (r : ScalarPositiveTime) := densityKernel M (fun y z => ENNReal.ofReal (d r y z))
  have hM (r : ScalarPositiveTime) : Measurable (uncurry (d r)) :=
    measurable_uncurry_determinantKernel (measurable_realStartDensity_slice R.isOpen.measurableSet p hp r)
  have hME (r : ScalarPositiveTime) :
      Measurable (uncurry (fun y z => ENNReal.ofReal (d r y z))) :=
    (hM r).ennreal_ofReal
  have hK (r : ScalarPositiveTime) (y : interiorStrictChamber I n) :
      lifetimeKMPositiveKernel p (y,r) = k r y.val := by
    rw [lifetimeKMPositiveKernel_apply p R.isOpen.measurableSet hp, densityKernel_apply M (hME r)]
    rfl
  have hn (r : ScalarPositiveTime) (y : interiorStrictChamber I n) : 0 ≤ᵐ[M] d r y.val :=
    (lifetimeKMPositiveKernel_properties_of_regular p F R hc hnull hp hp0 hRows (y,r)).1
  have hh (y : Fin n → ℝ) (hy : y ∈ strictChamber n) : 0 ≤ᵐ[M] d t y := by
    by_cases h : y ∈ scalarInteriorProduct I n
    · exact hn t ⟨y,hy,h⟩
    · apply Eventually.of_forall
      intro z
      change 0 ≤ determinantKernel (realStartDensity p t) y z
      rw [determinantKernel_realStartDensity_eq_zero p t h z]
  have hSign : ∀ᵐ z ∂M, ∀ᵐ y ∂M, 0 ≤ d t y z := by
    apply (Measure.ae_ae_comm (μ := M) (ν := M)
      (p := fun y z => 0 ≤ d t y z) (measurableSet_le measurable_const (hM t))).mp
    exact (ae_restrict_mem (measurableSet_strictChamber n)).mono hh
  let xi (i : Fin n) : I := ⟨x.val i,x.property.2 i⟩
  have hScalar (i j : Fin n) :
      ∀ᵐ z : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => volume),
        Integrable (fun y => realStartDensity p s (x.val i) y * realStartDensity p t y (z j)) volume ∧
        (∫ y, realStartDensity p s (x.val i) y * realStartDensity p t y (z j)) =
          realStartDensity p u (x.val i) (z j) := by
    have hE : Tendsto (fun z : Fin n → ℝ => z j) (ae (Measure.pi (fun _ : Fin n => volume)))
        (ae (volume : Measure ℝ)) := Measure.tendsto_eval_ae_ae
    exact hE.eventually (ae_realStartDensity_comp F R hnull p hp hp0 hRows s t (xi i))
  have hPair := ae_restrict_of_ae (s := strictChamber n)
    (ae_all_iff.mpr (fun i => ae_all_iff.mpr (hScalar i)))
  change lifetimeKMPositiveKernel p (x,u) = (lifetimeKMPositiveKernel p (x,s)).bind (k t)
  rw [hK u x,hK s x,← Kernel.comp_apply]
  dsimp only [k]
  rw [densityKernel_comp M M (hME s) (hME t),
    densityKernel_apply M (hME u),
    densityKernel_apply M (measurable_density_convolution M (hME s) (hME t))]
  apply withDensity_congr_ae
  filter_upwards [hSign,hPair] with z hz hnPair
  have hint := integrableOn_determinantKernel_comp (n := n) volume
    (realStartDensity p s) (realStartDensity p t) x.val z (fun i j => (hnPair i j).1)
  have he : (∫ y, d s x.val y * d t y z ∂M) = d u x.val z :=
    integral_determinantKernel_comp (n := n) volume
      (realStartDensity p s) (realStartDensity p t) (realStartDensity p u) x.val z
        (fun i j => (hnPair i j).1) (fun i j => (hnPair i j).2)
  change ENNReal.ofReal (d u x.val z) =
    ∫⁻ y, ENNReal.ofReal (d s x.val y) * ENNReal.ofReal (d t y z) ∂M
  rw [← he, ofReal_integral_eq_lintegral_ofReal hint]
  · apply lintegral_congr_ae
    exact (hn s x).mono (fun y hy => ENNReal.ofReal_mul hy)
  · exact ((hn s x).and hz).mono (fun _ h => mul_nonneg h.1 h.2)

/-- The jointly measurable, actual chamber transitions form a semigroup
on the strict interior chamber, including the time-zero identity. -/
theorem lifetimeKMInteriorTransition_add_of_regular
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hp : Measurable (uncurry p)) (hp0 : ∀ q z, 0 ≤ p q z)
    (hRows : ∀ q, F.kernel R (q.1,q.2.val) = volume.withDensity (fun z => ENNReal.ofReal (p q z)))
    (s t : ℝ≥0) :
    lifetimeKMInteriorTransition (n := n) p R.isOpen (s+t) =
      lifetimeKMInteriorTransition p R.isOpen t ∘ₖ lifetimeKMInteriorTransition p R.isOpen s := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht]
  let S : ScalarPositiveTime := ⟨s,pos_iff_ne_zero.mpr hs⟩
  let T : ScalarPositiveTime := ⟨t,pos_iff_ne_zero.mpr ht⟩
  let U : ScalarPositiveTime := ⟨s+t,add_pos_of_pos_of_nonneg S.property bot_le⟩
  let X := interiorStrictChamber I n
  let e : X → Fin n → ℝ := Subtype.val
  let K := lifetimeKMInteriorTransition (n := n) p R.isOpen
  have he : MeasurableEmbedding e :=
    MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen n).measurableSet
  have hMap (r : ScalarPositiveTime) (y : X) :
      (K r.val y).map e = lifetimeKMPositiveKernel p (y,r) :=
    (congrArg (fun m => Measure.map e m)
      (lifetimeKMInteriorTransition_apply_pos p R.isOpen r y)).trans
      (lifetimeKMInteriorPositiveKernel_map p R.isOpen (y,r)
        (lifetimeKMPositiveKernel_properties_of_regular p F R hc hnull hp hp0 hRows (y,r)).2.2)
  let M := (Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)
  let f (y z : Fin n → ℝ) := ENNReal.ofReal (determinantKernel (realStartDensity p T) y z)
  let ℓ := densityKernel M f
  have hℓ : Measurable (uncurry f) :=
    (measurable_uncurry_determinantKernel
      (measurable_realStartDensity_slice R.isOpen.measurableSet p hp T)).ennreal_ofReal
  have hRow (y : X) : lifetimeKMPositiveKernel p (y,T) = ℓ (e y) := by
    rw [lifetimeKMPositiveKernel_apply p R.isOpen.measurableSet hp, densityKernel_apply M hℓ]
    rfl
  ext1 x
  apply he.map_injective
  change (K U.val x).map e = ((K T.val ∘ₖ K S.val) x).map e
  rw [hMap U x, Kernel.comp_apply, Measure.map_bind (K T.val).measurable.aemeasurable
    he.measurable.aemeasurable, lifetimeKMPositiveKernel_bind_of_regular p F R hc hnull hp hp0 hRows S T x]
  change (lifetimeKMPositiveKernel p (x,S)).bind ℓ =
    (K S.val x).bind (fun y => (K T.val y).map e)
  rw [← hMap S x,Measure.bind_map he.measurable.aemeasurable ℓ.measurable.aemeasurable]
  exact Measure.bind_congr_right (Eventually.of_forall (fun y => (hRow y).symm.trans (hMap T y).symm))

/-- The actual transition family is subprobability at every time. -/
theorem lifetimeKMInteriorTransition_mass_le_one_of_regular
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hp : Measurable (uncurry p)) (hp0 : ∀ q z, 0 ≤ p q z)
    (hRows : ∀ q, F.kernel R (q.1,q.2.val) = volume.withDensity (fun z => ENNReal.ofReal (p q z)))
    (t : ℝ≥0) (x : interiorStrictChamber I n) :
    lifetimeKMInteriorTransition p R.isOpen t x univ ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht,Kernel.id_apply]
  let T : ScalarPositiveTime := ⟨t,pos_iff_ne_zero.mpr ht⟩
  obtain ⟨_,hMass,hLive⟩ := lifetimeKMPositiveKernel_properties_of_regular p F R hc hnull hp hp0 hRows (x,T)
  have hm := congrArg (fun m : Measure (Fin n → ℝ) => m univ)
    (lifetimeKMInteriorPositiveKernel_map p R.isOpen (x,T) hLive)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at hm
  exact (congrArg (fun m : Measure (interiorStrictChamber I n) => m univ)
    (lifetimeKMInteriorTransition_apply_pos p R.isOpen T x)).trans_le (hm.trans_le hMass)

/-- Under (R), an actual interior collision-killed chamber semigroup is
available simultaneously for every start and time. Its scalar density
represents every actual row and can be chosen strictly positive inside. -/
theorem exists_actual_lifetimeKM_semigroup_of_regular
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) :
    ∃ p : (I × ScalarPositiveTime) → ℝ → ℝ,
      Measurable (uncurry p) ∧
      (∀ q z, 0 ≤ p q z) ∧ (∀ q z, z ∈ I → 0 < p q z) ∧
      (∀ q, F.kernel R (q.1,q.2.val) = volume.withDensity (fun z => ENNReal.ofReal (p q z))) ∧
      (∀ t (x : interiorStrictChamber I n), lifetimeKMInteriorTransition p R.isOpen t x univ ≤ 1) ∧
      (∀ s t, lifetimeKMInteriorTransition (n := n) p R.isOpen (s+t) =
        lifetimeKMInteriorTransition p R.isOpen t ∘ₖ lifetimeKMInteriorTransition p R.isOpen s) := by
  obtain ⟨d,hd,hd0,hdpos,hrow,_⟩ :=
    F.exists_positive_speed_symmetric_density_of_regular R hNull hc (k := 1) one_pos
  have hRows (q : I × ScalarPositiveTime) := (hrow q).2
  have hnull (N : Set Ω) (_ : MeasurableSet N) (hn : P N = 0) := hNull N hn
  exact ⟨d,hd,hd0,hdpos,hRows,
    lifetimeKMInteriorTransition_mass_le_one_of_regular d F R hc hnull hd hd0 hRows,
    lifetimeKMInteriorTransition_add_of_regular d F R hc hnull hd hd0 hRows⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
