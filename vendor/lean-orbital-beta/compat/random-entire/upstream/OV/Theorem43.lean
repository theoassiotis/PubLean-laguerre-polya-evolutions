module

public import OV.AlmostSureBridge
public import OV.Proposition56
public import OV.BoundaryInputs










@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace OV

/-- Pushforward by a random canonical product is exactly the parameter-law
pushforward of Proposition 5.6. -/
theorem map_parameterFunctionLaw {S : Type*} [MeasurableSpace S]
    (P : ProbabilityMeasure S) {ω : S → Parameters} (hω : Measurable ω) :
    P.map (fun s => parameterHomeomorphLP (ω s)) = parameterLawPushforward (P.map ω) := by
  apply Subtype.ext
  change Measure.map (fun s => parameterHomeomorphLP (ω s)) (P : Measure S) =
    Measure.map parameterHomeomorphLP (Measure.map ω (P : Measure S))
  exact (Measure.map_map parameterHomeomorphLP.measurable hω).symm

/-- First assertion of Theorem 4.3, displaying the scaled product and placing
all compact sets inside one common probability-one event. -/
theorem theorem_4_3_convergence (β : ℝ) (hβ : 0 < β)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num)))
    (M : ProbabilityMeasure InterlacingArray)
    (hM : Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M) :
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
      M.map ω = B.boundaryLaw M hM ∧
      ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn
          (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
          (E (ω a)) atTop K := by
  obtain ⟨ω, hω, hlaw, hov⟩ := B.exists_boundary M hM
  refine ⟨ω, hω, hlaw, ?_⟩
  filter_upwards [ae_scaled_characteristic_converges_on_compacts (M : Measure InterlacingArray)
    id ω hov] with a ha
  intro K hK
  convert ha K hK using 1
  funext N z
  exact (a.scaledCharacteristic_eq N z).symm

/-- The LP-valued limit in the first assertion has law T_*(nu_M). -/
theorem theorem_4_3_limitLaw (β : ℝ) (hβ : 0 < β)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num)))
    (M : ProbabilityMeasure InterlacingArray)
    (hM : Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M) :
    ∃ F : InterlacingArray → LaguerrePolya, Measurable F ∧
      M.map F = parameterLawPushforward (B.boundaryLaw M hM) ∧
      ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn
          (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
          ((F a).val : ℂ → ℂ) atTop K := by
  obtain ⟨ω, hω, hlaw, hconv⟩ := theorem_4_3_convergence β hβ B M hM
  refine ⟨fun a => parameterHomeomorphLP (ω a), parameterHomeomorphLP.measurable.comp hω, ?_, ?_⟩
  · rw [map_parameterFunctionLaw M hω, hlaw]
  · exact hconv

/-- The convergence assertion for a measurable random array on any probability
space, with its actual distribution required to be coherent. -/
theorem theorem_4_3_randomArray {S : Type*} [MeasurableSpace S]
    (β : ℝ) (hβ : 0 < β)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num)))
    (P : ProbabilityMeasure S) (A : S → InterlacingArray) (hA : Measurable A)
    (hM : Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) (P.map A)) :
    ∃ ω : S → Parameters, Measurable ω ∧
      P.map ω = B.boundaryLaw (P.map A) hM ∧
      ∀ᵐ s ∂(P : Measure S), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn
          (fun N z => ∏ i : Fin N, (1 - z * (((A s).row N).x i : ℂ) / (N : ℂ)))
          (E (ω s)) atTop K := by
  obtain ⟨ω, hω, hlaw, hconv⟩ := theorem_4_3_convergence β hβ B (P.map A) hM
  refine ⟨ω ∘ A, hω.comp hA, ?_, ?_⟩
  · have he : P.map (ω ∘ A) = (P.map A).map ω := by
      apply Subtype.ext
      exact (Measure.map_map hω hA).symm
    exact he.trans hlaw
  · exact (Measure.tendsto_ae_map hA.aemeasurable).eventually hconv

/-- Second assertion of Theorem 4.3: every Borel probability law on the actual
compact-open LP space is realised at this fixed beta, on the coherent array's
canonical probability space. -/
theorem theorem_4_3_realisation (β : ℝ) (hβ : 0 < β)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num)))
    (ρ : ProbabilityMeasure LaguerrePolya) :
    ∃ M : ProbabilityMeasure InterlacingArray,
      Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧
      ∃ F : InterlacingArray → LaguerrePolya, Measurable F ∧ M.map F = ρ ∧
        ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            ((F a).val : ℂ → ℂ) atTop K := by
  let ν := functionLawPullback ρ
  let M := B.mixtureLaw ν
  have hM := B.mixtureLaw_coherent ν
  obtain ⟨F, hF, hlaw, hconv⟩ := theorem_4_3_limitLaw β hβ B M hM
  refine ⟨M, hM, F, hF, ?_, hconv⟩
  rw [B.boundaryLaw_mixtureLaw ν] at hlaw
  exact hlaw.trans (parameterLawPushforward_functionLawPullback ρ)

/-- **Theorem 4.3**, both assertions. AN's mixture bijection and boundary-limit
theorem remain the explicit argument B until their independent formalisation
is connected. No moment, root-separation or extremality assumption is imposed
on M. Realisation holds for every LP probability law at the same fixed beta. -/
theorem theorem_4_3 (β : ℝ) (hβ : 0 < β)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num))) :
    (∀ (M : ProbabilityMeasure InterlacingArray)
      (hM : Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M),
      ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
        M.map ω = B.boundaryLaw M hM ∧
        ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            (E (ω a)) atTop K) ∧
    (∀ ρ : ProbabilityMeasure LaguerrePolya,
      ∃ M : ProbabilityMeasure InterlacingArray,
        Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧
        ∃ F : InterlacingArray → LaguerrePolya, Measurable F ∧ M.map F = ρ ∧
          ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
            TendstoUniformlyOn
              (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
              ((F a).val : ℂ → ℂ) atTop K) :=
  ⟨theorem_4_3_convergence β hβ B, theorem_4_3_realisation β hβ B⟩

end OV
