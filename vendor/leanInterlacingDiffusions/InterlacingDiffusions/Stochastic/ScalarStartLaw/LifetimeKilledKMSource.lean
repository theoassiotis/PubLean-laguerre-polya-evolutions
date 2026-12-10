module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilledKMSource
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.KMExhaustionDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeCollision
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling

/-! The Karlin–McGregor determinant for the actual interior-lifetime killed
source paths under exact (R). -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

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

/-- On independent source Brownian drivers, the law at any positive time
killed at collision or at a coordinate's actual interior lifetime is the
Karlin–McGregor determinant of the actual scalar killed rows. No artificial
compact exits remain in this statement. -/
theorem exists_lifetime_source_karlinMcGregor
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hNullP : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hNullQ : ∀ N : Set Ω', Q N=0 → MeasurableSet[𝒢 0] N)
    (hPaths : iIndepFun (fun i ω r => D i r ω) Q)
    (hVector : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω i => D i t ω-D i s ω) inferInstance) (𝒢 s) Q)
    (x : Fin n → I) (hx : StrictMono (fun i => (x i).val)) (T : ℝ≥0) (hT : 0 < T) :
    ∃ (G : ∀ i, ScalarInteriorFamily Q (D i) (hD i) 𝒢 (hDa i) (hindD i) a b
          (exhaustionAtStart E (startingStage E (x i)) (mem_startingStage E (x i))))
      (p : ℝ → ℝ → ℝ),
      (∀ i, Measurable (p (x i).val) ∧ (∀ z, 0 ≤ p (x i).val z) ∧ Integrable (p (x i).val) volume ∧
        F.kernel R (x i,T) = volume.withDensity (fun z => ENNReal.ofReal (p (x i).val z)) ∧
        (G i).killedLaw T = F.kernel R (x i,T)) ∧
      (0 ≤ᵐ[(Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)]
        determinantKernel p (fun i => (x i).val)) ∧
      lifetimeCollisionKilledLaw Q (fun r ω i => (G i).path r ω) (fun i => (G i).lifetime) T =
        ((Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)).withDensity
          (fun z => ENNReal.ofReal (determinantKernel p (fun i => (x i).val) z)) := by
  classical
  let G (i : Fin n) := (exists_regular_family_for_exhaustion (hD i) 𝒢 (hDa i) (hindD i)
    (fun _ _ hN => hNullQ _ hN) R (exhaustionAtStart E _ (mem_startingStage E (x i)))).some
  let N := max (Finset.univ.sup (fun i : Fin n => startingStage E (x i))) (Nat.ceil T)
  have hN (i) : startingStage E (x i) ≤ N :=
    (Finset.le_sup (f := fun i : Fin n => startingStage E (x i)) (Finset.mem_univ i)).trans (le_max_left _ _)
  have hTn (j : ℕ) : T < scalarInteriorHorizon (N+j) := by
    have hn : T ≤ ((N+j : ℕ) : ℝ≥0) := (Nat.le_ceil T).trans
      (by exact_mod_cast (le_max_right _ _).trans (Nat.le_add_right N j))
    exact hn.trans_lt (lt_add_one _)
  let hj (j : ℕ) (i : Fin n) : (x i).val ∈ Ioo (E.lower (N+j)) (E.upper (N+j)) :=
    stage_inside ((hN i).trans (Nat.le_add_right N j)) (mem_startingStage E (x i))
  have hMargin (j : ℕ) := E.outer_margin R.isOpen R.ordConnected (N+j)
  choose A U hA hU hI using hMargin
  have hCompact (j : ℕ) :=
    exists_compact_source_karlinMcGregor (hD := hD) (hDa := hDa) (hindD := hindD)
      (F.stages (N+j)) R (A j) (U j) c hc (hA j)
      ((E.lower_initial _).trans (E.upper_initial _)) (hU j) (hI j) hNullP hNullQ hPaths hVector
      (fun i => (x i).val) hx (hj j) T hT (hTn j)
  choose S pj hCap hIndependent hRows hTest hPositive hDet using hCompact
  choose C hC using hCap
  let qj (j : ℕ) (i : Fin n) := (S j i).killedLaw T
  let q (i : Fin n) := (G i).killedLaw T
  let νj (j : ℕ) := compactCollisionKilledLaw Q (fun r ω i => (S j i).path r ω)
    (E.lower (N+j)) (E.upper (N+j)) (scalarInteriorHorizon (N+j)) T id
  let ν := lifetimeCollisionKilledLaw Q (fun r ω i => (G i).path r ω) (fun i => (G i).lifetime) T
  let (j : ℕ) (i : Fin n) : IsFiniteMeasure (qj j i) :=
    ⟨((S j i).killedLaw_mass_le_one T).trans_lt ENNReal.one_lt_top⟩
  let (i : Fin n) : IsFiniteMeasure (q i) :=
    ⟨((G i).killedLaw_mass_le_one T).trans_lt ENNReal.one_lt_top⟩
  have hqeq (j : ℕ) (i : Fin n) : qj j i = ((G i).prefix_data (N+j)).killedLaw T := by
    let k := N+j
    let L := exhaustionAtStart E (startingStage E (x i)) (mem_startingStage E (x i))
    have hk : startingStage E (x i) ≤ k := (hN i).trans (Nat.le_add_right N j)
    have hl : L.lower k = E.lower k := by simp [L, exhaustionAtStart, max_eq_left hk]
    have hu : L.upper k = E.upper k := by simp [L, exhaustionAtStart, max_eq_left hk]
    apply le_antisymm
    · exact killedLaw_mono_of_nested R hl.le (hj j i).2 (hj j i).1 hu.ge (L.inside k)
        (scalarInteriorHorizon_pos k) (scalarInteriorHorizon_pos k) le_rfl
        (S j i) ((G i).prefix_data k) (C j i) ((G i).noise_cap k) (hC j i) ((G i).noise_bound k) T
    · exact killedLaw_mono_of_nested R hl.ge (L.upper_initial k) (L.lower_initial k) hu.le (E.inside k)
        (scalarInteriorHorizon_pos k) (scalarInteriorHorizon_pos k) le_rfl
        ((G i).prefix_data k) (S j i) ((G i).noise_cap k) (C j i) ((G i).noise_bound k) (hC j i) T
  have hqle (j : ℕ) (i : Fin n) : qj j i ≤ q i := by
    apply Measure.le_iff.mpr
    intro A hA
    rw [hqeq, show q i A = (G i).killedLaw T A from rfl, (G i).killedLaw_apply_eq_iSup T hA]
    exact le_iSup (fun k => ((G i).prefix_data k).killedLaw T A) (N+j)
  have hq (i : Fin n) : Tendsto (fun j => qj j i univ) atTop (𝓝 (q i univ)) := by
    simp_rw [hqeq]
    have hcofinal : Tendsto (fun j : ℕ => N+j) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun k => ⟨k,fun j hj => hj.trans (Nat.le_add_left j N)⟩)
    exact ((G i).prefix_killedLaw_apply_tendsto T MeasurableSet.univ).comp hcofinal
  obtain ⟨hmono,hSup⟩ := lifetimeCollisionKilledLaw_eq_iSup_of_regular R x N hN G S C hC T
  have hνle (j : ℕ) : νj j ≤ ν := by
    apply Measure.le_iff.mpr
    intro A hA
    rw [show ν A = ⨆ k, νj k A from hSup A hA]
    exact le_iSup (fun k => νj k A) j
  have hν : Tendsto (fun j => νj j univ) atTop (𝓝 (ν univ)) := by
    rw [show ν univ = ⨆ k, νj k univ from hSup univ MeasurableSet.univ]
    exact tendsto_atTop_iSup (fun j k hjk => (hmono hjk) univ)
  have hSame (i : Fin n) : q i = F.kernel R (x i,T) :=
    regular_lifetime_killedLaw_eq (hD i) hB 𝒢 ℱ (hDa i) hBa (hindD i) hind
      (fun _ _ hN => hNullQ _ hN) hNullP R (G i) (F.interior (x i)) T
  obtain ⟨d,hdm,hd0,hd⟩ := F.exists_positive_time_density R
  let p (z y : ℝ) := if h : z ∈ I then d (⟨z,h⟩,⟨T,hT⟩) y else 0
  have hp (i) : Measurable (p (x i).val) := by
    have hm := hdm.comp (measurable_const.prodMk measurable_id :
      Measurable (fun y : ℝ => ((x i,⟨T,hT⟩),y)))
    change Measurable (fun y => d (x i,⟨T,hT⟩) y) at hm
    simpa only [p,dite_eq_left (x i).property] using hm
  have hp0 (i y) : 0 ≤ p (x i).val y := by
    simpa only [p,dite_eq_left (x i).property] using hd0 (x i,⟨T,hT⟩) y
  have hpi (i) : Integrable (p (x i).val) volume := by
    simpa only [p,dite_eq_left (x i).property] using (hd (x i,⟨T,hT⟩)).1
  have hrow (i) : F.kernel R (x i,T) = volume.withDensity (fun y => ENNReal.ofReal (p (x i).val y)) := by
    simpa only [p,dite_eq_left (x i).property] using (hd (x i,⟨T,hT⟩)).2
  have he := killedKarlinMcGregor_eq_of_ordered_exhaustion νj ν qj q hνle hν hqle hq hTest
    volume (fun i => (x i).val) p hp hp0 hpi (fun i => (hSame i).trans (hrow i))
  exact ⟨G,p,fun i => ⟨hp i,hp0 i,hpi i,hrow i,hSame i⟩,he⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
