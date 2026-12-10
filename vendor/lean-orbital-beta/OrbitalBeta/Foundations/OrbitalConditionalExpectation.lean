module

public import OrbitalBeta.Foundations.CoherentCorrespondence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace OrbitalBeta.Foundations
open Draft

/-- The full finite prefix, including the fixed top row, has the actual
finite orbital law conditional on every full upper-tail event. -/
theorem coherent_finiteOrbital_restrict (K : Links) [∀ n, IsMarkovKernel (K n)]
    (M : Draft.Law) (hM : Coherent K M) (N : ℕ) (E : Set Draft.Array)
    (hE : @MeasurableSet Draft.Array (tailSigma N) E) :
    Measure.map (arrayPrefix N) ((M : Measure Draft.Array).restrict E) =
      finiteOrbital K N ∘ₘ Measure.map (fun a : Draft.Array => a N)
        ((M : Measure Draft.Array).restrict E) := by
  have hfun : arrayRowsPrefix (N+1) = arrayPrefix N := funext (arrayRowsPrefix_succ_eq N)
  rw [← hfun]
  apply Measure.ext_prod
  intro S T hS hT
  let F : Set Draft.Array := E ∩ {a | a N ∈ T}
  have hF : @MeasurableSet Draft.Array (tailSigma N) F :=
    hE.inter ((measurable_row_tail N N le_rfl) hT)
  have hleft :
      Measure.map (arrayRowsPrefix (N+1)) ((M : Measure Draft.Array).restrict E) (S ×ˢ T) =
        Measure.map (arrayRowsPrefix N) ((M : Measure Draft.Array).restrict F) S := by
    rw [Measure.map_apply (measurable_arrayRowsPrefix (N+1)) (hS.prod hT),
      Measure.restrict_apply ((measurable_arrayRowsPrefix (N+1)) (hS.prod hT)),
      Measure.map_apply (measurable_arrayRowsPrefix N) hS,
      Measure.restrict_apply ((measurable_arrayRowsPrefix N) hS)]
    congr 1
    ext a
    change (arrayRowsPrefix N a ∈ S ∧ a N ∈ T) ∧ a ∈ E ↔
      arrayRowsPrefix N a ∈ S ∧ (a ∈ E ∧ a N ∈ T)
    tauto
  rw [hleft, coherent_lowerPrefix_restrict K M hM N F hF,
    Measure.bind_apply hS (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hS) (measurable_pi_apply N),
    Measure.bind_apply (hS.prod hT) (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ (hS.prod hT)) (measurable_pi_apply N),
    finiteOrbital_eq_lowerPrefixKernel_prod]
  simp_rw [Kernel.prod_apply_prod, Kernel.id_apply]
  have hf : (fun a : Draft.Array => lowerPrefixKernel K N (a N) S * Measure.dirac (a N) T) =
      (T.indicator (fun x => lowerPrefixKernel K N x S)) ∘ (fun a : Draft.Array => a N) := by
    funext a
    by_cases ha : a N ∈ T <;> simp [hT, ha]
  rw [hf]
  simp_rw [Function.comp_def, ← Set.indicator_comp_right (fun a : Draft.Array => a N)]
  rw [setLIntegral_indicator ((measurable_pi_apply N) hT), Set.inter_comm]
  rfl

/-- Measurable truncation to a fixed lower finite prefix. -/
def prefixProjection (k N : ℕ) (hkN : k ≤ N) : OrbitalPrefix (N+1) → OrbitalPrefix (k+1) :=
  fun p => rowsPrefix (k+1) (fun i =>
    prefixRows (N+1) p (Fin.castLE (Nat.succ_le_succ hkN) i))

theorem measurable_prefixProjection (k N : ℕ) (hkN : k ≤ N) :
    Measurable (prefixProjection k N hkN) :=
  (measurable_rowsPrefix (k+1)).comp
    (Measurable.of_eval fun i => measurable_prefixRow (N+1) (Fin.castLE (Nat.succ_le_succ hkN) i))

theorem prefixProjection_arrayPrefix (k N : ℕ) (hkN : k ≤ N) (a : Draft.Array) :
    prefixProjection k N hkN (arrayPrefix N a) = arrayPrefix k a := by
  apply (orbitalPrefixEquivRows (k+1)).injective
  change prefixRows (k+1) (rowsPrefix (k+1) _) = prefixRows (k+1) (arrayPrefix k a)
  rw [prefixRows_rowsPrefix]
  funext i
  rw [arrayPrefix_row, arrayPrefix_row]
  rfl

/-- A uniform bound supplies Bochner integrability under every finite measure. -/
theorem integrable_bounded_prefix {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (f : X → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ x, ‖f x‖ ≤ C) : Integrable f ν :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hbound)

theorem integral_comp_measure_real {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsSFiniteKernel κ] (ν : Measure X) [SFinite ν]
    (f : Y → ℝ) (hf : Integrable f (κ ∘ₘ ν)) :
    ∫ y, f y ∂κ ∘ₘ ν = ∫ x, ∫ y, f y ∂κ x ∂ν := by
  rw [Measure.comp_eq_comp_const_apply]
  exact Kernel.integral_comp hf

theorem coherent_finiteOrbital_setIntegral (K : Links) [∀ n, IsMarkovKernel (K n)]
    (M : Draft.Law) (hM : Coherent K M) (N : ℕ) (E : Set Draft.Array)
    (hE : @MeasurableSet Draft.Array (tailSigma N) E)
    (f : OrbitalPrefix (N+1) → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ p, ‖f p‖ ≤ C) :
    ∫ a in E, f (arrayPrefix N a) ∂(M : Measure Draft.Array) =
      ∫ a in E, ∫ p, f p ∂finiteOrbital K N (a N) ∂(M : Measure Draft.Array) := by
  have hfi : Integrable f
      (finiteOrbital K N ∘ₘ Measure.map (fun a : Draft.Array => a N)
        ((M : Measure Draft.Array).restrict E)) :=
    integrable_bounded_prefix _ f hf C hbound
  calc
    _ = ∫ p, f p ∂Measure.map (arrayPrefix N) ((M : Measure Draft.Array).restrict E) :=
      (integral_map (measurable_arrayPrefix N).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂finiteOrbital K N ∘ₘ Measure.map (fun a : Draft.Array => a N)
        ((M : Measure Draft.Array).restrict E) := by rw [coherent_finiteOrbital_restrict K M hM N E hE]
    _ = ∫ b, ∫ p, f p ∂finiteOrbital K N b
        ∂Measure.map (fun a : Draft.Array => a N) ((M : Measure Draft.Array).restrict E) :=
      integral_comp_measure_real _ _ f hfi
    _ = _ := integral_map (measurable_pi_apply N).aemeasurable
      hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable

def orbitalPrefixExpectation (K : Links) (k N : ℕ) (hkN : k ≤ N)
    (f : OrbitalPrefix (k+1) → ℝ) (b : Row (N+1)) : ℝ :=
  ∫ p, f (prefixProjection k N hkN p) ∂finiteOrbital K N b

/-- The actual finite orbital law projected to the fixed lower prefix. -/
def finiteOrbitalProjection (K : Links) (k N : ℕ) (hkN : k ≤ N) :
    Kernel (Row (N+1)) (OrbitalPrefix (k+1)) :=
  (finiteOrbital K N).map (prefixProjection k N hkN)

instance finiteOrbitalProjection_isMarkov (K : Links) [∀ n, IsMarkovKernel (K n)]
    (k N : ℕ) (hkN : k ≤ N) : IsMarkovKernel (finiteOrbitalProjection K k N hkN) :=
  Kernel.IsMarkovKernel.map _ (measurable_prefixProjection k N hkN)

theorem orbitalPrefixExpectation_eq_integral_projection (K : Links)
    (k N : ℕ) (hkN : k ≤ N) (f : OrbitalPrefix (k+1) → ℝ) (hf : Measurable f)
    (b : Row (N+1)) :
    orbitalPrefixExpectation K k N hkN f b =
      ∫ p, f p ∂finiteOrbitalProjection K k N hkN b := by
  rw [finiteOrbitalProjection, Kernel.map_apply _ (measurable_prefixProjection k N hkN),
    integral_map (measurable_prefixProjection k N hkN).aemeasurable hf.aestronglyMeasurable]
  rfl

theorem integrable_finiteOrbitalProjection (K : Links) [∀ n, IsMarkovKernel (K n)]
    (k N : ℕ) (hkN : k ≤ N) (f : OrbitalPrefix (k+1) → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ p, ‖f p‖ ≤ C) (b : Row (N+1)) :
    Integrable f (finiteOrbitalProjection K k N hkN b) :=
  integrable_bounded_prefix _ f hf C hbound

theorem stronglyMeasurable_orbitalPrefixExpectation (K : Links)
    (k N : ℕ) (hkN : k ≤ N) (f : OrbitalPrefix (k+1) → ℝ) (hf : Measurable f) :
    StronglyMeasurable (orbitalPrefixExpectation K k N hkN f) :=
  (hf.comp (measurable_prefixProjection k N hkN)).stronglyMeasurable.integral_kernel

theorem stronglyMeasurable_orbitalPrefixExpectation_tail (K : Links)
    (k N : ℕ) (hkN : k ≤ N) (f : OrbitalPrefix (k+1) → ℝ) (hf : Measurable f) :
    StronglyMeasurable[tailSigma N]
      (fun a : Draft.Array => orbitalPrefixExpectation K k N hkN f (a N)) :=
  (stronglyMeasurable_orbitalPrefixExpectation K k N hkN f hf).comp_measurable
    (measurable_row_tail N N le_rfl)

theorem norm_orbitalPrefixExpectation_le (K : Links) [∀ n, IsMarkovKernel (K n)]
    (k N : ℕ) (hkN : k ≤ N) (f : OrbitalPrefix (k+1) → ℝ)
    (C : ℝ) (hbound : ∀ p, ‖f p‖ ≤ C) (b : Row (N+1)) :
    ‖orbitalPrefixExpectation K k N hkN f b‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const
    (μ := finiteOrbital K N b) (ae_of_all _ fun p => hbound (prefixProjection k N hkN p))
  change ‖∫ p, f (prefixProjection k N hkN p) ∂finiteOrbital K N b‖ ≤ C
  simpa using h

theorem coherent_prefix_setIntegral (K : Links) [∀ n, IsMarkovKernel (K n)]
    (M : Draft.Law) (hM : Coherent K M) (k N : ℕ) (hkN : k ≤ N)
    (E : Set Draft.Array) (hE : @MeasurableSet Draft.Array (tailSigma N) E)
    (f : OrbitalPrefix (k+1) → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ p, ‖f p‖ ≤ C) :
    ∫ a in E, f (arrayPrefix k a) ∂(M : Measure Draft.Array) =
      ∫ a in E, orbitalPrefixExpectation K k N hkN f (a N) ∂(M : Measure Draft.Array) := by
  have h := coherent_finiteOrbital_setIntegral K M hM N E hE
    (fun p => f (prefixProjection k N hkN p))
    (hf.comp (measurable_prefixProjection k N hkN)) C
    (fun p => hbound (prefixProjection k N hkN p))
  simpa only [prefixProjection_arrayPrefix, orbitalPrefixExpectation] using h




theorem coherent_condExp_prefix (K : Links) [∀ n, IsMarkovKernel (K n)]
    (M : Draft.Law) (hM : Coherent K M) (k N : ℕ) (hkN : k ≤ N)
    (f : OrbitalPrefix (k+1) → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ p, ‖f p‖ ≤ C) :
    (M : Measure Draft.Array)[(fun a => f (arrayPrefix k a)) | tailSigma N] =ᵐ[(M : Measure Draft.Array)]
      (fun a => orbitalPrefixExpectation K k N hkN f (a N)) := by
  have hm := correspondence_tailSigma_le N
  have hfi : Integrable (fun a => f (arrayPrefix k a)) (M : Measure Draft.Array) :=
    integrable_bounded_prefix _ _ (hf.comp (measurable_arrayPrefix k)) C (fun a => hbound _)
  have hgm := stronglyMeasurable_orbitalPrefixExpectation_tail K k N hkN f hf
  have hgi : Integrable (fun a => orbitalPrefixExpectation K k N hkN f (a N))
      (M : Measure Draft.Array) :=
    integrable_bounded_prefix _ _ (hgm.mono hm).measurable C
      (fun a => norm_orbitalPrefixExpectation_le K k N hkN f C hbound (a N))
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm hfi
    (fun _ _ _ => hgi.integrableOn)
    (fun E hE _ => (coherent_prefix_setIntegral K M hM k N hkN E hE f hf C hbound).symm)
    hgm.aestronglyMeasurable).symm

theorem dixonAnderson_condExp_prefix (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) (k N : ℕ) (hkN : k ≤ N)
    (f : OrbitalPrefix (k+1) → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ p, ‖f p‖ ≤ C) :
    (M : Measure Draft.Array)[(fun a => f (arrayPrefix k a)) | tailSigma N] =ᵐ[(M : Measure Draft.Array)]
      (fun a => orbitalPrefixExpectation (dixonAnderson θ) k N hkN f (a N)) :=
  coherent_condExp_prefix _ M hM k N hkN f hf C hbound

theorem dixonAnderson_condExp_prefix_projected (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) (k N : ℕ) (hkN : k ≤ N)
    (f : OrbitalPrefix (k+1) → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ p, ‖f p‖ ≤ C) :
    (M : Measure Draft.Array)[(fun a => f (arrayPrefix k a)) | tailSigma N] =ᵐ[(M : Measure Draft.Array)]
      (fun a => ∫ p, f p ∂finiteOrbitalProjection (dixonAnderson θ) k N hkN (a N)) :=
  (dixonAnderson_condExp_prefix θ M hM k N hkN f hf C hbound).trans
    (ae_of_all _ fun a => orbitalPrefixExpectation_eq_integral_projection _ k N hkN f hf (a N))

/-- The conditional identity can be used simultaneously at every upper
level, on one probability-one set for this fixed bounded prefix observable. -/
theorem dixonAnderson_condExp_prefix_ae_all (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) (k : ℕ)
    (f : OrbitalPrefix (k+1) → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ p, ‖f p‖ ≤ C) :
    ∀ᵐ a ∂(M : Measure Draft.Array), ∀ N (hkN : k ≤ N),
      (M : Measure Draft.Array)[(fun a => f (arrayPrefix k a)) | tailSigma N] a =
        orbitalPrefixExpectation (dixonAnderson θ) k N hkN f (a N) := by
  apply ae_all_iff.mpr
  intro N
  by_cases hkN : k ≤ N
  · filter_upwards [dixonAnderson_condExp_prefix θ M hM k N hkN f hf C hbound] with a ha
    intro _
    exact ha
  · exact ae_of_all _ fun _ h => (hkN h).elim

/-- Bounded measurable finite-prefix observables satisfy the exact L² input
required by the reverse-tail conditional-expectation limit theorem. -/
theorem memLp_two_prefix_observable (M : Draft.Law) (k : ℕ)
    (f : OrbitalPrefix (k+1) → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ p, ‖f p‖ ≤ C) :
    MemLp (fun a => f (arrayPrefix k a)) 2 (M : Measure Draft.Array) :=
  MemLp.of_bound ((hf.comp (measurable_arrayPrefix k)).aestronglyMeasurable) C
    (ae_of_all _ fun a => hbound (arrayPrefix k a))

end OrbitalBeta.Foundations
