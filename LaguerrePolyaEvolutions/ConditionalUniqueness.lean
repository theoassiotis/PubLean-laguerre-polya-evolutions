module

public import LaguerrePolyaEvolutions.FiltrationProbeTests
public import LaguerrePolyaEvolutions.RepeatedArguments
public import LaguerrePolyaEvolutions.TransitionKernel

/-! From equation (50), including repeated arguments, through Proposition 3.5 to
Theorem 1.2. Weak existence and the reciprocal duality identities are explicit
premises. The Markov property and path-law uniqueness are derived. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

/-- The set-integral form of (50) for the supplied martingale problem.
The identity uses any event in the original filtration, with no Markov premise. -/
def IndexedProbeTestDuality {S V : Type} {J : ℕ → Type} [TopologicalSpace S]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (value : S → Entire) (L : Drift) (Q : Entire → ℂ → ℂ → ℂ)
    (H : (n : ℕ) → J n → S → V)
    (D : Time → (n : ℕ) → J n → S → V) : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path S), WeakSolution value L Q P F X →
    ∀ r t : Time, r ≤ t → ∀ {A : Set Ω}, MeasurableSet[F r] A → ∀ n q,
      (∫ ω in A, H n q (X ω t) ∂(P : Measure Ω)) =
        ∫ ω in A, D (t - r) n q (X ω r) ∂(P : Measure Ω)

abbrev ProbeTestDuality {S J V : Type} [TopologicalSpace S]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (value : S → Entire) (L : Drift) (Q : Entire → ℂ → ℂ → ℂ)
    (H : (n : ℕ) → (Fin n → J) → S → V)
    (D : Time → (n : ℕ) → (Fin n → J) → S → V) : Prop :=
  IndexedProbeTestDuality value L Q H D

/-- The tested conditional identity on injective finite tuples. -/
abbrev DistinctProbeTestDuality {S J V : Type} [TopologicalSpace S]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (value : S → Entire) (L : Drift) (Q : Entire → ℂ → ℂ → ℂ)
    (H : (n : ℕ) → (Fin n → J) → S → V)
    (D : Time → (n : ℕ) → {q : Fin n → J // Function.Injective q} → S → V) : Prop :=
  IndexedProbeTestDuality value L Q (fun n q => H n q.1) D

private theorem exists_probeMomentLaw_of_weakExistence {S V : Type} {J : ℕ → Type}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {value : S → Entire} {L : Drift} {Q : Entire → ℂ → ℂ → ℂ}
    {H : (n : ℕ) → J n → S → V} {D : Time → (n : ℕ) → J n → S → V}
    (hH : ∀ n q, Measurable (H n q)) (hD : IndexedProbeTestDuality value L Q H D)
    (hE : ∀ g : S, ∃ μ : PathLaw S, AdmitsLaw value L Q g μ) (T : Time) (g : S) :
    ∃ ρ : ProbabilityMeasure S, ∀ n q, (∫ y, H n q y ∂ρ) = D T n q g := by
  obtain ⟨μ, Ω, m, P, F, X, hX, hstart, _⟩ := hE g
  let _ : MeasurableSpace Ω := m
  have hXm : Measurable (fun ω => X ω T) := (ContinuousMap.measurable_eval T).comp hX.2.1
  let ρ := ProbabilityMeasure.map P (fun ω => X ω T)
  refine ⟨ρ, fun n q => ?_⟩
  have h := hD P F X hX 0 T bot_le (MeasurableSet.univ : MeasurableSet[F 0] univ) n q
  simp only [Measure.restrict_univ, tsub_zero] at h
  calc
    (∫ y, H n q y ∂ρ) = ∫ ω, H n q (X ω T) ∂(P : Measure Ω) :=
      integral_map hXm.aemeasurable (hH n q).aestronglyMeasurable
    _ = ∫ ω, D T n q (X ω 0) ∂(P : Measure Ω) := h
    _ = ∫ _ : Ω, D T n q g ∂(P : Measure Ω) :=
      integral_congr_ae (hstart.mono fun _ he => congrArg (D T n q) he)
    _ = D T n q g := by rw [integral_const, probReal_univ, one_smul]

/-- The extension after (50). Existence from each deterministic state identifies the
limits of distinct-tuple expectations. The tested identities pass to the same limits
on events of every supplied solution's original filtration. -/
theorem exists_probeDuality_of_distinct_tests {S J V : Type}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {value : S → Entire} {L : Drift} {Q : Entire → ℂ → ℂ → ℂ}
    {H : (n : ℕ) → (Fin n → J) → S → V}
    {D : Time → (n : ℕ) → {q : Fin n → J // Function.Injective q} → S → V}
    (hH : ∀ n q, Measurable (H n q)) (hbound : ∀ n q x, ‖H n q x‖ ≤ 1)
    (hDm : ∀ T n q, Measurable (D T n q)) (hD : DistinctProbeTestDuality value L Q H D)
    (hE : ∀ g : S, ∃ μ : PathLaw S, AdmitsLaw value L Q g μ)
    (happrox : ∀ n q, ∃ a : ℕ → Fin n → J, (∀ k, Function.Injective (a k)) ∧
      ∀ x, Tendsto (fun k => H n (a k) x) atTop (𝓝 (H n q x))) :
    ∃ U : Time → (n : ℕ) → (Fin n → J) → S → V,
      (∀ T n q, Measurable (U T n q)) ∧ ProbeTestDuality value L Q H U := by
  have hstart (T : Time) (g : S) : ∃ ρ : ProbabilityMeasure S,
      ∀ n (q : {q : Fin n → J // Function.Injective q}), D T n q g = ∫ y, H n q.1 y ∂ρ := by
    obtain ⟨ρ, hρ⟩ := exists_probeMomentLaw_of_weakExistence
      (fun n (q : {q : Fin n → J // Function.Injective q}) => hH n q.1) hD hE T g
    exact ⟨ρ, fun n q => (hρ n q).symm⟩
  have hHas (T : Time) := exists_tuple_probe_action_of_approximations
    H (D T) hH hbound (hDm T) happrox (hstart T)
  choose U hUm _ _ _ _ hTransfer using hHas
  refine ⟨U, hUm, ?_⟩
  intro Ω m P F X hX r t hrt A hA n q
  have hm (s : Time) : Measurable (fun ω => X ω s) :=
    (ContinuousMap.measurable_eval s).comp hX.2.1
  exact hTransfer (t - r) (P : Measure Ω) A (hm r) (hm t)
    (fun n q => hD P F X hX r t hrt hA n q) n q

/-- The positive tests in (51). -/
noncomputable def positiveRationalProduct (n : ℕ) (q : Fin n → PositiveRational) (g : EPlus) : ℝ :=
  positiveProductProbe g (fun i => ((q i).1 : ℝ))

/-- The signed tests in (51). -/
noncomputable def signedRationalProduct (n : ℕ) (q : Fin n → NonzeroRational) (g : E) : ℂ :=
  signedProductProbe g (fun i => ((q i).1 : ℝ))

/-- Equation (51) for the positive rational product class. -/
theorem positiveRationalProducts_generate_borel :
    (⨆ (n : ℕ) (q : Fin n → PositiveRational),
      MeasurableSpace.comap (positiveRationalProduct n q) inferInstance) = borel EPlus := by
  apply le_antisymm
  · rw [← BorelSpace.measurable_eq (α := EPlus)]
    exact iSup_le fun n => iSup_le fun q => (continuous_positiveProductProbe _
      (fun i => Rat.cast_nonneg.mpr (q i).2.le)).measurable.comap_le
  · conv_lhs => rw [← BorelSpace.measurable_eq (α := EPlus),
      ← measurableEmbedding_positiveRationalProbes.comap_eq, MeasurableSpace.pi,
      MeasurableSpace.comap_iSup]
    apply iSup_le
    intro q
    have he : (fun g => positiveRationalProbes g q) = positiveRationalProduct 1 (fun _ => q) := by
      funext g
      simp [positiveRationalProduct, positiveProductProbe, positiveRationalProbes]
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap (fun g => positiveRationalProbes g q) _ ≤ _
    rw [he]
    exact le_iSup_of_le (1 : ℕ) (le_iSup_of_le (fun _ => q) le_rfl)

/-- Equation (51) for the signed rational product class. -/
theorem signedRationalProducts_generate_borel :
    (⨆ (n : ℕ) (q : Fin n → NonzeroRational),
      MeasurableSpace.comap (signedRationalProduct n q) inferInstance) = borel E := by
  apply le_antisymm
  · rw [← BorelSpace.measurable_eq (α := E)]
    exact iSup_le fun n => iSup_le fun q => (continuous_signedProductProbe
      (fun i => ((q i).1 : ℝ))).measurable.comap_le
  · conv_lhs => rw [← BorelSpace.measurable_eq (α := E),
      ← measurableEmbedding_signedRationalProbes.comap_eq, MeasurableSpace.pi,
      MeasurableSpace.comap_iSup]
    apply iSup_le
    intro q
    have he : (fun g => signedRationalProbes g q) = signedRationalProduct 1 (fun _ => q) := by
      funext g
      simp [signedRationalProduct, signedProductProbe, signedRationalProbes]
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap (fun g => signedRationalProbes g q) _ ≤ _
    rw [he]
    exact le_iSup_of_le (1 : ℕ) (le_iSup_of_le (fun _ => q) le_rfl)

private theorem weakSolution_adapted {Ω S : Type} [m : MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {value : S → Entire} {L : Drift} {Q : Entire → ℂ → ℂ → ℂ} {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {X : Ω → Path S} (hX : WeakSolution value L Q P F X) :
    Adapted F (fun t ω => X ω t) := by
  intro t
  rw [BorelSpace.measurable_eq (α := S)]
  exact hX.2.2.1 t

/-- The positive branch of Proposition 3.5, conditional on (50) and weak existence.
Every solution has the same Borel transition family on its original filtration. -/
theorem exists_positive_markovFamily_of_probeDuality (θ : ℝ) (κ : PositiveBranch)
    (D : Time → (n : ℕ) → (Fin n → PositiveRational) → EPlus → ℝ)
    (hDm : ∀ T n q, Measurable (D T n q))
    (hD : ProbeTestDuality Subtype.val (positiveDrift θ κ) Q positiveRationalProduct D)
    (hE : ∀ g : EPlus, ∃ μ : PathLaw EPlus, AdmitsLaw Subtype.val (positiveDrift θ κ) Q g μ) :
    ∃ K : Time → Kernel EPlus EPlus, (∀ T, IsMarkovKernel (K T)) ∧
      ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
        (X : Ω → Path EPlus), WeakSolution Subtype.val (positiveDrift θ κ) Q P F X →
        OriginalFiltrationMarkovTerminals (fun r t => K (t - r)) (P : Measure Ω) F X := by
  have hH (n : ℕ) (q : Fin n → PositiveRational) : Measurable (positiveRationalProduct n q) :=
    (continuous_positiveProductProbe _ fun i => Rat.cast_nonneg.mpr (q i).2.le).measurable
  have hK (T : Time) := exists_positive_transitionKernel (D T) (hDm T)
    (exists_probeMomentLaw_of_weakExistence hH hD hE T)
  choose K hKm hKmatch using hK
  refine ⟨K, hKm, ?_⟩
  intro Ω m P F X hX r t hrt A hA
  let _ : IsMarkovKernel (K (t - r)) := hKm (t - r)
  have hm (s : Time) : Measurable (fun ω => X ω s) := (weakSolution_adapted hX s).mono (F.le s) le_rfl
  apply positive_terminal_measure_of_probe_tests _ _ (hm r) (hm t) _
  intro n q
  simpa only [hKmatch, positiveRationalProduct] using hD P F X hX r t hrt.le hA n q

/-- The signed branch of Proposition 3.5, conditional on (50) and weak existence. -/
theorem exists_signed_markovFamily_of_probeDuality (a b : ℝ)
    (D : Time → (n : ℕ) → (Fin n → NonzeroRational) → E → ℂ)
    (hDm : ∀ T n q, Measurable (D T n q))
    (hD : ProbeTestDuality Subtype.val (signedDrift a b) QHP signedRationalProduct D)
    (hE : ∀ g : E, ∃ μ : PathLaw E, AdmitsLaw Subtype.val (signedDrift a b) QHP g μ) :
    ∃ K : Time → Kernel E E, (∀ T, IsMarkovKernel (K T)) ∧
      ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
        (X : Ω → Path E), WeakSolution Subtype.val (signedDrift a b) QHP P F X →
        OriginalFiltrationMarkovTerminals (fun r t => K (t - r)) (P : Measure Ω) F X := by
  have hH (n : ℕ) (q : Fin n → NonzeroRational) : Measurable (signedRationalProduct n q) :=
    (continuous_signedProductProbe _).measurable
  have hK (T : Time) := exists_signed_transitionKernel (D T) (hDm T)
    (exists_probeMomentLaw_of_weakExistence hH hD hE T)
  choose K hKm hKmatch using hK
  refine ⟨K, hKm, ?_⟩
  intro Ω m P F X hX r t hrt A hA
  let _ : IsMarkovKernel (K (t - r)) := hKm (t - r)
  have hm (s : Time) : Measurable (fun ω => X ω s) := (weakSolution_adapted hX s).mono (F.le s) le_rfl
  apply signed_terminal_measure_of_probe_tests _ _ (hm r) (hm t) _
  intro n q
  simpa only [hKmatch, signedRationalProduct] using hD P F X hX r t hrt.le hA n q

/-- Theorem 1.2 once weak existence and the extended reciprocal dualities have been supplied. -/
theorem theorem1_2_of_weakExistence_and_probeDuality
    (hEpos : ∀ (θ : ℝ) (κ : PositiveBranch) (g : EPlus),
      ∃ μ : PathLaw EPlus, AdmitsLaw Subtype.val (positiveDrift θ κ) Q g μ)
    (hEsigned : ∀ (a b : ℝ) (g : E),
      ∃ μ : PathLaw E, AdmitsLaw Subtype.val (signedDrift a b) QHP g μ)
    (hDpos : ∀ (θ : ℝ) (κ : PositiveBranch),
      ∃ D : Time → (n : ℕ) → (Fin n → PositiveRational) → EPlus → ℝ,
        (∀ T n q, Measurable (D T n q)) ∧
          ProbeTestDuality Subtype.val (positiveDrift θ κ) Q positiveRationalProduct D)
    (hDsigned : ∀ a b : ℝ, ∃ D : Time → (n : ℕ) → (Fin n → NonzeroRational) → E → ℂ,
      (∀ T n q, Measurable (D T n q)) ∧
        ProbeTestDuality Subtype.val (signedDrift a b) QHP signedRationalProduct D) : theorem1_2 := by
  constructor
  · intro θ κ g
    obtain ⟨D, hDm, hD⟩ := hDpos θ κ
    obtain ⟨K, _, hK⟩ := exists_positive_markovFamily_of_probeDuality θ κ D hDm hD (hEpos θ κ)
    obtain ⟨μ, hμ⟩ := hEpos θ κ g
    exact ⟨μ, hμ, fun ν hν => admitsLaw_unique_of_originalFiltrationMarkovTerminals
      (K := fun r t => K (t - r)) (fun P F X hX _ => hK P F X hX) hν hμ⟩
  · intro a b g
    obtain ⟨D, hDm, hD⟩ := hDsigned a b
    obtain ⟨K, _, hK⟩ := exists_signed_markovFamily_of_probeDuality a b D hDm hD (hEsigned a b)
    obtain ⟨μ, hμ⟩ := hEsigned a b g
    exact ⟨μ, hμ, fun ν hν => admitsLaw_unique_of_originalFiltrationMarkovTerminals
      (K := fun r t => K (t - r)) (fun P F X hX _ => hK P F X hX) hν hμ⟩

/-- Theorem 1.2 conditional on weak existence and the distinct-argument identities
of Proposition 3.3. Repeated arguments, Markovness and uniqueness follow in Lean. -/
theorem theorem1_2_of_weakExistence_and_distinct_duality
    (hEpos : ∀ (θ : ℝ) (κ : PositiveBranch) (g : EPlus),
      ∃ μ : PathLaw EPlus, AdmitsLaw Subtype.val (positiveDrift θ κ) Q g μ)
    (hEsigned : ∀ (a b : ℝ) (g : E),
      ∃ μ : PathLaw E, AdmitsLaw Subtype.val (signedDrift a b) QHP g μ)
    (hDpos : ∀ (θ : ℝ) (κ : PositiveBranch),
      ∃ D : Time → (n : ℕ) → {q : Fin n → PositiveRational // Function.Injective q} → EPlus → ℝ,
        (∀ T n q, Measurable (D T n q)) ∧
          DistinctProbeTestDuality Subtype.val (positiveDrift θ κ) Q positiveRationalProduct D)
    (hDsigned : ∀ a b : ℝ,
      ∃ D : Time → (n : ℕ) → {q : Fin n → NonzeroRational // Function.Injective q} → E → ℂ,
        (∀ T n q, Measurable (D T n q)) ∧
          DistinctProbeTestDuality Subtype.val (signedDrift a b) QHP signedRationalProduct D) :
    theorem1_2 := by
  apply theorem1_2_of_weakExistence_and_probeDuality hEpos hEsigned
  · intro θ κ
    obtain ⟨D, hDm, hD⟩ := hDpos θ κ
    refine exists_probeDuality_of_distinct_tests (H := positiveRationalProduct) ?_ ?_ hDm hD
      (hEpos θ κ) (fun _ q => exists_positiveProductProbe_approximation q)
    · intro n q
      exact (continuous_positiveProductProbe _ fun i => Rat.cast_nonneg.mpr (q i).2.le).measurable
    · intro n q g
      have hq (i : Fin n) : 0 ≤ ((q i).1 : ℝ) := Rat.cast_nonneg.mpr (q i).2.le
      rw [positiveRationalProduct, Real.norm_of_nonneg (positiveProductProbe_nonneg g _ hq)]
      exact positiveProductProbe_le_one g _ hq
  · intro a b
    obtain ⟨D, hDm, hD⟩ := hDsigned a b
    exact exists_probeDuality_of_distinct_tests
      (fun n q => (continuous_signedProductProbe (n := n) (fun i => ((q i).1 : ℝ))).measurable)
      (fun _ _ g => norm_signedProductProbe_le_one g _) hDm hD (hEsigned a b)
      (fun _ q => exists_signedProductProbe_approximation q)

end LaguerrePolyaEvolutions
