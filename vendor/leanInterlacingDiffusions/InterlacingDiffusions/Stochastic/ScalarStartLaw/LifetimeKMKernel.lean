module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilledKMVersion
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeSemigroup
public import InterlacingDiffusions.Kernel.DensityComposition
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity

/-! A jointly measurable collision-killed Karlin–McGregor kernel on the
strict interior chamber, with the actual interior-lifetime law in each row. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal BigOperators ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

abbrev ScalarPositiveTime := {t : ℝ≥0 // 0 < t}

/-- Extend a scalar density by zero in the starting argument outside the
open source interval. This leaves every interior row unchanged. -/
def realStartDensity {I : Set ℝ} (p : (I × ScalarPositiveTime) → ℝ → ℝ)
    (t : ScalarPositiveTime) (x y : ℝ) : ℝ :=
  open Classical in
  if hx : x ∈ I then p (⟨x,hx⟩,t) y else 0

theorem realStartDensity_of_mem {I : Set ℝ} (p : (I × ScalarPositiveTime) → ℝ → ℝ)
    (t : ScalarPositiveTime) (x : I) (y : ℝ) :
    realStartDensity p t x.val y = p (x,t) y := dite_eq_left x.property

theorem measurable_realStartDensity {I : Set ℝ} (hI : MeasurableSet I)
    (p : (I × ScalarPositiveTime) → ℝ → ℝ) (hp : Measurable (uncurry p)) :
    Measurable (fun q : (ℝ × ScalarPositiveTime) × ℝ => realStartDensity p q.1.2 q.1.1 q.2) := by
  classical
  let S : Set ((ℝ × ScalarPositiveTime) × ℝ) := {q | q.1.1 ∈ I}
  have hS : MeasurableSet S := (measurable_fst.comp measurable_fst) hI
  let a : S → (I × ScalarPositiveTime) × ℝ :=
    fun q => ((⟨q.val.1.1,q.property⟩,q.val.1.2),q.val.2)
  have ha : Measurable a :=
    ((((measurable_fst.comp measurable_fst).comp measurable_subtype_coe).subtype_mk).prodMk
      ((measurable_snd.comp measurable_fst).comp measurable_subtype_coe)).prodMk
        (measurable_snd.comp measurable_subtype_coe)
  exact (hp.comp ha).dite measurable_const hS

variable {I : Set ℝ} {n : ℕ}
  (p : (I × ScalarPositiveTime) → ℝ → ℝ)

def lifetimeKMPositiveDensity (q : interiorStrictChamber I n × ScalarPositiveTime)
    (z : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (determinantKernel (realStartDensity p q.2) q.1.val z)

theorem measurable_lifetimeKMPositiveDensity (hI : MeasurableSet I)
    (hp : Measurable (uncurry p)) : Measurable (uncurry (lifetimeKMPositiveDensity (n := n) p)) := by
  let D := (interiorStrictChamber I n × ScalarPositiveTime) × (Fin n → ℝ)
  have he (i j : Fin n) : Measurable (fun q : D =>
      realStartDensity p q.1.2 (q.1.1.val i) (q.2 j)) := by
    have hm : Measurable (fun q : D => ((q.1.1.val i,q.1.2),q.2 j)) :=
      ((((measurable_pi_apply i).comp measurable_subtype_coe).comp measurable_fst.fst).prodMk
        measurable_fst.snd).prodMk ((measurable_pi_apply j).comp measurable_snd)
    exact (measurable_realStartDensity hI p hp).comp hm
  apply Measurable.ennreal_ofReal
  change Measurable (fun q : D =>
    (Matrix.of (fun i j : Fin n => realStartDensity p q.1.2 (q.1.1.val i) (q.2 j))).det)
  simp_rw [Matrix.det_apply', Matrix.of_apply]
  apply Finset.measurable_fun_sum
  intro σ _
  exact measurable_const.mul (Finset.measurable_fun_prod _ (fun i _ => he (σ i) i))

/-- The actual determinant candidate, as one kernel in start and time. -/
def lifetimeKMPositiveKernel :
    Kernel (interiorStrictChamber I n × ScalarPositiveTime) (Fin n → ℝ) :=
  densityKernel ((Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n))
    (lifetimeKMPositiveDensity p)

theorem lifetimeKMPositiveKernel_apply (hI : MeasurableSet I)
    (hp : Measurable (uncurry p)) (q : interiorStrictChamber I n × ScalarPositiveTime) :
    lifetimeKMPositiveKernel p q =
      ((Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)).withDensity
        (lifetimeKMPositiveDensity p q) :=
  densityKernel_apply _ (measurable_lifetimeKMPositiveDensity p hI hp) q

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

/-- Every genuine independent source family has the prescribed determinant
row, with its actual collision and coordinate lifetime killing. -/
theorem lifetimeKMPositiveKernel_eq_of_regular
    {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {D : Fin n → ℝ≥0 → Ξ → ℝ} {𝒢 : Filtration ℝ≥0 mΞ}
    {hD : ∀ i, IsBrownianReal (D i) Q} {hDa : ∀ i, StronglyAdapted 𝒢 (D i)}
    {hindD : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => D i t ω-D i s ω) inferInstance) (𝒢 s) Q}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hNull : ∀ N : Set Ξ, Q N=0 → MeasurableSet[𝒢 0] N)
    (hPaths : iIndepFun (fun i ω r => D i r ω) Q)
    (hVector : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω i => D i t ω-D i s ω) inferInstance) (𝒢 s) Q)
    (hp : Measurable (uncurry p)) (hp0 : ∀ q z, 0 ≤ p q z)
    (hRows : ∀ q, F.kernel R (q.1,q.2.val) = volume.withDensity (fun z => ENNReal.ofReal (p q z)))
    (q : interiorStrictChamber I n × ScalarPositiveTime)
    (L : ∀ i, ScalarInteriorExhaustion I (q.1.val i))
    (G : ∀ i, ScalarInteriorFamily Q (D i) (hD i) 𝒢 (hDa i) (hindD i) a b (L i)) :
    (0 ≤ᵐ[(Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)]
      determinantKernel (realStartDensity p q.2) q.1.val) ∧
    lifetimeKMPositiveKernel p q =
      lifetimeCollisionKilledLaw Q (fun t ω i => (G i).path t ω) (fun i => (G i).lifetime) q.2.val := by
  let x (i : Fin n) : I := ⟨q.1.val i,q.1.property.2 i⟩
  let d := realStartDensity p q.2
  have hd (i : Fin n) (z : ℝ) : d (x i).val z = p (x i,q.2) z :=
    realStartDensity_of_mem p q.2 (x i) z
  have hm (i : Fin n) : Measurable (d (x i).val) :=
    (measurable_realStartDensity R.isOpen.measurableSet p hp).comp
      (measurable_const.prodMk measurable_id : Measurable (fun z : ℝ => (((x i).val,q.2),z)))
  have hM (i : Fin n) (z) : 0 ≤ d (x i).val z :=
    (hd i z).symm ▸ hp0 (x i,q.2) z
  have hEq (i : Fin n) : F.kernel R (x i,q.2.val) =
      volume.withDensity (fun z => ENNReal.ofReal (d (x i).val z)) := by
    simpa only [hd] using hRows (x i,q.2)
  have hLaw := lifetime_source_karlinMcGregor_of_monotone (D := D) (𝒢 := 𝒢)
    (hD := hD) (hDa := hDa) (hindD := hindD) F R hc hnull hNull
    hPaths hVector x q.1.property.1.monotone q.2.val q.2.property L G d hm hM hEq
  refine ⟨hLaw.1,?_⟩
  rw [lifetimeKMPositiveKernel_apply p R.isOpen.measurableSet hp q]
  exact hLaw.2.symm

set_option maxHeartbeats 600000 in
/-- The Borel determinant kernel has subprobability mass because its
rows are the actual collision- and interior-lifetime-killed laws on the
constructed independent source drivers. -/
theorem lifetimeKMPositiveKernel_properties_of_regular
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hp : Measurable (uncurry p)) (hp0 : ∀ q z, 0 ≤ p q z)
    (hRows : ∀ q, F.kernel R (q.1,q.2.val) = volume.withDensity (fun z => ENNReal.ofReal (p q z)))
    (q : interiorStrictChamber I n × ScalarPositiveTime) :
    let M := (Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)
    (0 ≤ᵐ[M] determinantKernel (realStartDensity p q.2) q.1.val) ∧
    lifetimeKMPositiveKernel p q univ ≤ 1 ∧
    (∀ᵐ z ∂lifetimeKMPositiveKernel p q, z ∈ interiorStrictChamber I n) := by
  let Q := constructedBrownianDriverMeasure (Fin n)
  let D := constructedBrownianDriver (Fin n)
  let 𝒢 := constructedBrownianDriverFiltration (Fin n)
  let : IsProbabilityMeasure Q := constructedBrownianDriverMeasure_probability _
  obtain ⟨hD,hDa,hindD,_,_,hNull⟩ := constructedBrownianDrivers_contract (Fin n)
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin n)
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin n)
  let x (i : Fin n) : I := ⟨q.1.val i,q.1.property.2 i⟩
  let L (i : Fin n) := exhaustionAtStart E (startingStage E (x i)) (mem_startingStage E (x i))
  let G (i : Fin n) := (exists_regular_family_for_exhaustion (hD i) 𝒢 (hDa i) (hindD i)
    (fun _ _ hN => hNull _ hN) R (L i)).some
  obtain ⟨hn,he⟩ := lifetimeKMPositiveKernel_eq_of_regular (D := D) (𝒢 := 𝒢)
    (hD := hD) (hDa := hDa) (hindD := hindD) p F R hc hnull hNull hPaths hVector
      hp hp0 hRows q L G
  have hPath : Measurable (fun ω i => (G i).path q.2.val ω) :=
    Measurable.of_eval (fun i => (((G i).path_adapted q.2.val).mono (𝒢.le q.2.val)).measurable)
  refine ⟨hn,?_,?_⟩
  · rw [he, lifetimeCollisionKilledLaw, Measure.map_apply hPath MeasurableSet.univ, preimage_univ]
    exact (Measure.restrict_le_self (μ := Q) _) |>.trans_eq measure_univ
  · have hnStrict : ∀ᵐ z ∂lifetimeKMPositiveKernel p q, z ∈ strictChamber n := by
      rw [lifetimeKMPositiveKernel_apply p R.isOpen.measurableSet hp q]
      exact (ae_restrict_mem (measurableSet_strictChamber n)).filter_mono
        (withDensity_absolutelyContinuous _ _).ae_le
    refine hnStrict.and ?_
    rw [he, lifetimeCollisionKilledLaw]
    apply (ae_map_iff hPath.aemeasurable
      (measurableSet_scalarInteriorProduct R.isOpen.measurableSet n)).mpr
    let A : Set (ConstructedBrownianDriverSpace (Fin n)) :=
      {ω | ∀ i, (q.2.val : WithTop ℝ≥0) < (G i).lifetime ω}
    have hA : MeasurableSet A := by
      have hEq : A = ⋂ i, {ω | (q.2.val : WithTop ℝ≥0) < (G i).lifetime ω} := by
        ext ω
        simp [A]
      rw [hEq]
      exact MeasurableSet.iInter (fun i =>
        measurableSet_lt measurable_const (G i).lifetime_isStoppingTime.measurable')
    have hMem : ∀ᵐ ω ∂Q.restrict A, ∀ i, (G i).path q.2.val ω ∈ I := by
      have ha : ∀ᵐ ω ∂Q, ∀ i, ∀ t : ℝ≥0,
          (t : WithTop ℝ≥0) < (G i).lifetime ω → (G i).path t ω ∈ I :=
        ae_all_iff.mpr (fun i => (G i).path_mem_before_lifetime)
      filter_upwards [ae_restrict_mem hA,ae_restrict_of_ae ha] with ω hω hq i
      exact hq i _ (hω i)
    exact hMem.filter_mono (Measure.restrict_mono Set.inter_subset_right le_rfl).absolutelyContinuous.ae_le

/-- The jointly measurable transition viewed on the actual live state space. -/
def lifetimeKMInteriorPositiveKernel (hI : IsOpen I) :
    Kernel (interiorStrictChamber I n × ScalarPositiveTime) (interiorStrictChamber I n) :=
  (lifetimeKMPositiveKernel p).comapRight
    (MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber hI n).measurableSet)

/-- The live-state kernel has exactly the full ambient physical row. -/
theorem lifetimeKMInteriorPositiveKernel_map (hI : IsOpen I)
    (q : interiorStrictChamber I n × ScalarPositiveTime)
    (hLive : ∀ᵐ z ∂lifetimeKMPositiveKernel p q, z ∈ interiorStrictChamber I n) :
    (lifetimeKMInteriorPositiveKernel p hI q).map
      (Subtype.val : interiorStrictChamber I n → Fin n → ℝ) = lifetimeKMPositiveKernel p q := by
  rw [lifetimeKMInteriorPositiveKernel, Kernel.comapRight_apply,
    map_comap_subtype_coe (isOpen_interiorStrictChamber hI n).measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem hLive

/-- The lifetime chamber transitions with the time-zero identity. -/
def lifetimeKMInteriorTransition (hI : IsOpen I) (t : ℝ≥0) :
    Kernel (interiorStrictChamber I n) (interiorStrictChamber I n) :=
  if ht : 0 < t then
    (lifetimeKMInteriorPositiveKernel p hI).comap (fun x => (x,⟨t,ht⟩))
      (measurable_id.prodMk measurable_const)
  else Kernel.id

@[simp] theorem lifetimeKMInteriorTransition_zero (hI : IsOpen I) :
    lifetimeKMInteriorTransition (n := n) p hI 0 = Kernel.id := by
  simp [lifetimeKMInteriorTransition]

theorem lifetimeKMInteriorTransition_apply_pos (hI : IsOpen I) (t : ScalarPositiveTime)
    (x : interiorStrictChamber I n) :
    lifetimeKMInteriorTransition p hI t.val x = lifetimeKMInteriorPositiveKernel p hI (x,t) := by
  rw [lifetimeKMInteriorTransition, dite_eq_left t.property, Kernel.comap_apply]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
