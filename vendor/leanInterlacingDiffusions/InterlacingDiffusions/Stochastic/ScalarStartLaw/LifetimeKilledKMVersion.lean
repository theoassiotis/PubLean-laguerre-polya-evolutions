module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilledKMSource

/-! Choice of scalar path representatives and density versions in the
actual Karlin–McGregor law. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Each marginal density can be replaced by any Borel version without
changing the determinant almost everywhere in the terminal coordinates. -/
theorem determinantKernel_ae_eq_of_scalar_density_versions
    {n : ℕ} (x : Fin n → ℝ) (p q : ℝ → ℝ → ℝ)
    (hp : ∀ i, Measurable (p (x i))) (hq : ∀ i, Measurable (q (x i)))
    (hp0 : ∀ i z, 0 ≤ p (x i) z) (hq0 : ∀ i z, 0 ≤ q (x i) z)
    (hRow : ∀ i, volume.withDensity (fun z => ENNReal.ofReal (p (x i) z)) =
      volume.withDensity (fun z => ENNReal.ofReal (q (x i) z))) :
    determinantKernel p x =ᵐ[Measure.pi (fun _ : Fin n => volume)] determinantKernel q x := by
  have he (i : Fin n) : p (x i) =ᵐ[volume] q (x i) := by
    have h := (withDensity_eq_iff_of_sigmaFinite (hp i).ennreal_ofReal.aemeasurable
      (hq i).ennreal_ofReal.aemeasurable).mp (hRow i)
    filter_upwards [h] with z hz
    exact (ENNReal.ofReal_eq_ofReal_iff (hp0 i z) (hq0 i z)).mp hz
  have hT (i j : Fin n) :
      ∀ᵐ y : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => volume), p (x i) (y j) = q (x i) (y j) := by
    have hE : Tendsto (fun y : Fin n → ℝ => y j) (ae (Measure.pi (fun _ : Fin n => volume)))
        (ae (volume : Measure ℝ)) := Measure.tendsto_eval_ae_ae
    exact hE.eventually (show ∀ᵐ z ∂(volume : Measure ℝ), p (x i) z = q (x i) z from he i)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hT i))] with y hy
  unfold determinantKernel
  congr 1
  exact Matrix.ext (fun i j => hy i j)

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {n : ℕ} {D : Fin n → ℝ≥0 → Ω' → ℝ}
  {hD : ∀ i, IsBrownianReal (D i) Q} {𝒢 : Filtration ℝ≥0 mΩ'}
  {hDa : ∀ i, StronglyAdapted 𝒢 (D i)}
  {hindD : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => D i t ω-D i s ω) inferInstance) (𝒢 s) Q}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

/-- Joint killed terminal laws agree for any choices of actual exhaustions
on the same respective Brownian drivers. -/
theorem lifetimeCollisionKilledLaw_eq_of_same_basis
    (R : ScalarDiffusionRegularOn a b I) (x : Fin n → ℝ)
    (G₁ G₂ : ∀ i, ScalarInteriorExhaustion I (x i))
    (F₁ : ∀ i, ScalarInteriorFamily Q (D i) (hD i) 𝒢 (hDa i) (hindD i) a b (G₁ i))
    (F₂ : ∀ i, ScalarInteriorFamily Q (D i) (hD i) 𝒢 (hDa i) (hindD i) a b (G₂ i))
    (T : ℝ≥0) :
    lifetimeCollisionKilledLaw Q (fun t ω i => (F₁ i).path t ω) (fun i => (F₁ i).lifetime) T =
      lifetimeCollisionKilledLaw Q (fun t ω i => (F₂ i).path t ω) (fun i => (F₂ i).lifetime) T := by
  let X₁ := fun t ω i => (F₁ i).path t ω
  let X₂ := fun t ω i => (F₂ i).path t ω
  have hm₁ : Measurable (X₁ T) := Measurable.of_eval
    (fun i => (((F₁ i).path_adapted T).mono (𝒢.le T)).measurable)
  have hm₂ : Measurable (X₂ T) := Measurable.of_eval
    (fun i => (((F₂ i).path_adapted T).mono (𝒢.le T)).measurable)
  apply Measure.ext
  intro A hA
  unfold lifetimeCollisionKilledLaw
  rw [Measure.map_apply hm₁ hA, Measure.map_apply hm₂ hA, Measure.restrict_apply (hm₁ hA),
    Measure.restrict_apply (hm₂ hA)]
  apply measure_congr
  filter_upwards [ae_all_iff.mpr (fun i => ScalarInteriorFamily.lifetime_path_unique_of_regular R (F₁ i) (F₂ i))]
    with ω hω
  have hAlive : (∀ i, (T : WithTop ℝ≥0) < (F₁ i).lifetime ω) ↔
      ∀ i, (T : WithTop ℝ≥0) < (F₂ i).lifetime ω :=
    forall_congr' (fun i => by rw [(hω i).1])
  simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_ofPred_eq, ← hAlive]
  by_cases he : ∀ i, (T : WithTop ℝ≥0) < (F₁ i).lifetime ω
  · have hPath (t : ℝ≥0) (ht : t ≤ T) : X₁ t ω = X₂ t ω := funext (fun i =>
      (hω i).2 t ((WithTop.coe_le_coe.mpr ht).trans_lt (he i)))
    have hColl : ω ∈ collisionEvent X₁ T ↔ ω ∈ collisionEvent X₂ T := by
      constructor
      · rintro ⟨t,ht,hn⟩
        exact ⟨t,ht,hPath t ht ▸ hn⟩
      · rintro ⟨t,ht,hn⟩
        exact ⟨t,ht,(hPath t ht).symm ▸ hn⟩
    rw [hPath T le_rfl,hColl]
  · exact propext ⟨fun h => (he h.2.2).elim,fun h => (he h.2.2).elim⟩

/-- The actual interior-lifetime Karlin–McGregor law holds for any
positive-time row version, on the weakly ordered source chamber.
Repeated starting positions give literal collision killing at time zero. -/
theorem lifetime_source_karlinMcGregor_of_monotone
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hNullP : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hNullQ : ∀ N : Set Ω', Q N=0 → MeasurableSet[𝒢 0] N)
    (hPaths : iIndepFun (fun i ω r => D i r ω) Q)
    (hVector : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω i => D i t ω-D i s ω) inferInstance) (𝒢 s) Q)
    (x : Fin n → I) (hx : Monotone (fun i => (x i).val)) (T : ℝ≥0) (hT : 0 < T)
    (L : ∀ i, ScalarInteriorExhaustion I (x i).val)
    (G : ∀ i, ScalarInteriorFamily Q (D i) (hD i) 𝒢 (hDa i) (hindD i) a b (L i))
    (p : ℝ → ℝ → ℝ) (hp : ∀ i, Measurable (p (x i).val)) (hp0 : ∀ i z, 0 ≤ p (x i).val z)
    (hrow : ∀ i, F.kernel R (x i,T) = volume.withDensity (fun y => ENNReal.ofReal (p (x i).val y))) :
    (0 ≤ᵐ[(Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)]
      determinantKernel p (fun i => (x i).val)) ∧
    lifetimeCollisionKilledLaw Q (fun r ω i => (G i).path r ω) (fun i => (G i).lifetime) T =
      ((Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)).withDensity
        (fun z => ENNReal.ofReal (determinantKernel p (fun i => (x i).val) z)) := by
  classical
  let X := fun i => (x i).val
  let Y := fun r ω i => (G i).path r ω
  let M := (Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)
  by_cases hi : Function.Injective X
  · obtain ⟨G₀,q,hq,hPos,hEq⟩ := exists_lifetime_source_karlinMcGregor (hD := hD)
      (hDa := hDa) (hindD := hindD) F R hc hNullP hNullQ hPaths hVector x
      (hx.strictMono_of_injective hi) T hT
    have hPQ : determinantKernel p X =ᵐ[M] determinantKernel q X := ae_restrict_of_ae
      (determinantKernel_ae_eq_of_scalar_density_versions X p q hp (fun i => (hq i).1)
        hp0 (fun i => (hq i).2.1) (fun i => (hrow i).symm.trans (hq i).2.2.2.1))
    have hsame := lifetimeCollisionKilledLaw_eq_of_same_basis R X L
      (fun i => exhaustionAtStart E _ (mem_startingStage E (x i))) G G₀ T
    refine ⟨?_, hsame.trans (hEq.trans ?_)⟩
    · filter_upwards [hPos,hPQ] with y hY hE
      change 0 ≤ determinantKernel p X y
      rw [hE]
      exact hY
    · exact withDensity_congr_ae (hPQ.symm.mono (fun _ e => congrArg ENNReal.ofReal e))
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hi
    have hColl : collisionEvent Y T = univ := by
      apply eq_univ_of_forall
      intro ω
      refine ⟨0,bot_le,fun h => hne (h ?_)⟩
      change (G i).path 0 ω = (G j).path 0 ω
      rw [(G i).path_initial, (G j).path_initial]
      exact hij
    have hDet (y : Fin n → ℝ) : determinantKernel p X y = 0 := by
      unfold determinantKernel
      apply Matrix.det_zero_of_row_eq hne
      funext k
      exact congrArg (fun z => p z (y k)) hij
    refine ⟨ae_of_all _ (fun y => by change 0 ≤ determinantKernel p X y; simp [hDet]),?_⟩
    change lifetimeCollisionKilledLaw Q Y (fun i => (G i).lifetime) T =
      M.withDensity (fun y => ENNReal.ofReal (determinantKernel p X y))
    simp [lifetimeCollisionKilledLaw, hColl, hDet]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
