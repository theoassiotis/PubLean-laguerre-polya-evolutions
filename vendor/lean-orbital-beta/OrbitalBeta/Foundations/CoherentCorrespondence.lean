module

public import OrbitalBeta.Foundations.FiniteTail



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace OrbitalBeta.Foundations
open Draft

def lawRowMarginals (M : Draft.Law) (n : ℕ) : ProbabilityMeasure (Row (n+1)) :=
  (Measure.map (fun a : Draft.Array => a n) (M : Measure Draft.Array)).toProbabilityMeasure

theorem correspondence_tailSigma_le (n : ℕ) :
    tailSigma n ≤ (inferInstance : MeasurableSpace Draft.Array) := by
  apply iSup_le
  intro k
  exact (measurable_pi_apply k.val).comap_le

theorem correspondence_tailSigma_mono {n m : ℕ} (hnm : n ≤ m) :
    tailSigma m ≤ tailSigma n := by
  apply iSup_le
  intro k
  exact le_iSup_of_le ⟨k.val, hnm.trans k.property⟩ le_rfl

theorem measurable_row_tail (cut k : ℕ) (h : cut ≤ k) :
    @Measurable Draft.Array (Row (k+1)) (tailSigma cut) inferInstance (fun a => a k) :=
  Measurable.of_comap_le (le_iSup_of_le ⟨k,h⟩ le_rfl)

 
theorem coherent_row_restrict (K : Links) (M : Draft.Law) (hM : Coherent K M)
    (n : ℕ) (E : Set Draft.Array) (hE : @MeasurableSet Draft.Array (tailSigma (n+1)) E) :
    Measure.map (fun a : Draft.Array => a n) ((M : Measure Draft.Array).restrict E) =
      K n ∘ₘ Measure.map (fun a : Draft.Array => a (n+1))
        ((M : Measure Draft.Array).restrict E) := by
  ext B hB
  rw [Measure.map_apply (measurable_pi_apply n) hB,
    Measure.restrict_apply ((measurable_pi_apply n) hB),
    Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hB) (measurable_pi_apply (n+1))]
  rw [Set.inter_comm]
  exact hM.2 n E hE B hB

theorem coherent_backwardMarginals (K : Links) (M : Draft.Law) (hM : Coherent K M) :
    BackwardMarginals K (lawRowMarginals M) := by
  intro n
  change Measure.map (fun a : Draft.Array => a n) (M : Measure Draft.Array) =
    K n ∘ₘ Measure.map (fun a : Draft.Array => a (n+1)) (M : Measure Draft.Array)
  simpa only [Measure.restrict_univ] using coherent_row_restrict K M hM n Set.univ MeasurableSet.univ

/-- The row conditional identity holds for every nonnegative measurable observable. -/
theorem coherent_row_lintegral (K : Links) (M : Draft.Law) (hM : Coherent K M)
    (n : ℕ) (E : Set Draft.Array) (hE : @MeasurableSet Draft.Array (tailSigma (n+1)) E)
    (f : Row (n+1) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ a in E, f (a n) ∂(M : Measure Draft.Array) =
      ∫⁻ a in E, ∫⁻ x, f x ∂K n (a (n+1)) ∂(M : Measure Draft.Array) := by
  calc
    _ = ∫⁻ x, f x ∂Measure.map (fun a : Draft.Array => a n)
        ((M : Measure Draft.Array).restrict E) :=
      (lintegral_map hf (measurable_pi_apply n)).symm
    _ = ∫⁻ x, f x ∂K n ∘ₘ Measure.map (fun a : Draft.Array => a (n+1))
        ((M : Measure Draft.Array).restrict E) := by rw [coherent_row_restrict K M hM n E hE]
    _ = _ := by
      rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
        lintegral_map hf.lintegral_kernel (measurable_pi_apply (n+1))]

def arrayRowsPrefix : (N : ℕ) → Draft.Array → OrbitalPrefix N
  | 0, _ => ()
  | N+1, a => (arrayRowsPrefix N a, a N)

theorem measurable_arrayRowsPrefix : ∀ N, Measurable (arrayRowsPrefix N)
  | 0 => measurable_const
  | N+1 => (measurable_arrayRowsPrefix N).prodMk (measurable_pi_apply N)

theorem arrayRowsPrefix_succ_eq : ∀ (N : ℕ) (a : Draft.Array),
    arrayRowsPrefix (N+1) a = arrayPrefix N a := by
  intro N
  induction N with
  | zero =>
      intro a
      apply Prod.ext
      · exact Unit.ext _ _
      · exact (arrayPrefix_top 0 a).symm
  | succ N ih =>
      intro a
      apply Prod.ext
      · rw [arrayPrefix_lower]
        exact ih a
      · exact (arrayPrefix_top (N+1) a).symm

/-- Distribution of the first `N` rows conditional on the next row. -/
def lowerPrefixKernel (K : Links) : (N : ℕ) → Kernel (Row (N+1)) (OrbitalPrefix N)
  | 0 => Kernel.deterministic (fun _ => ()) measurable_const
  | N+1 => finiteOrbital K N ∘ₖ K N

instance lowerPrefixKernel_isMarkov (K : Links) [∀ n, IsMarkovKernel (K n)] :
    (N : ℕ) → IsMarkovKernel (lowerPrefixKernel K N)
  | 0 => by unfold lowerPrefixKernel; infer_instance
  | N+1 => by unfold lowerPrefixKernel; infer_instance

theorem finiteOrbital_eq_lowerPrefixKernel_prod (K : Links) (N : ℕ) :
    finiteOrbital K N = lowerPrefixKernel K N ×ₖ Kernel.id := by
  cases N with
  | zero =>
      rw [lowerPrefixKernel, Kernel.id, Kernel.deterministic_prod_deterministic]
      rfl
  | succ N => rfl

theorem lowerPrefixKernel_succ_apply_prod (K : Links) [∀ n, IsMarkovKernel (K n)]
    (N : ℕ) (b : Row (N+2)) (S : Set (OrbitalPrefix N)) (T : Set (Row (N+1)))
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    lowerPrefixKernel K (N+1) b (S ×ˢ T) =
      ∫⁻ x in T, lowerPrefixKernel K N x S ∂K N b := by
  classical
  rw [lowerPrefixKernel, finiteOrbital_eq_lowerPrefixKernel_prod,
    Kernel.comp_apply' _ _ _ (hS.prod hT), ← lintegral_indicator hT]
  apply lintegral_congr
  intro x
  rw [Kernel.prod_apply_prod, Kernel.id_apply]
  by_cases hx : x ∈ T <;> simp [hx, hT]



theorem coherent_lowerPrefix_restrict (K : Links) [∀ n, IsMarkovKernel (K n)]
    (M : Draft.Law) (hM : Coherent K M) :
    ∀ (N : ℕ) (E : Set Draft.Array), @MeasurableSet Draft.Array (tailSigma N) E →
      Measure.map (arrayRowsPrefix N) ((M : Measure Draft.Array).restrict E) =
        lowerPrefixKernel K N ∘ₘ Measure.map (fun a : Draft.Array => a N)
          ((M : Measure Draft.Array).restrict E) := by
  intro N
  induction N with
  | zero =>
      intro E hE
      rw [lowerPrefixKernel, Measure.deterministic_comp_eq_map measurable_const,
        Measure.map_map (measurable_const : Measurable (fun _ : Row 1 => ()))
          (measurable_pi_apply 0)]
      rfl
  | succ N ih =>
      intro E hE
      have hEa : MeasurableSet E := correspondence_tailSigma_le (N+1) E hE
      apply Measure.ext_prod
      intro S T hS hT
      let F : Set Draft.Array := E ∩ {a | a N ∈ T}
      have hFtail : @MeasurableSet Draft.Array (tailSigma N) F :=
        (correspondence_tailSigma_mono (Nat.le_succ N) E hE).inter
          ((measurable_row_tail N N le_rfl) hT)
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
      have hright :
          (lowerPrefixKernel K (N+1) ∘ₘ Measure.map (fun a : Draft.Array => a (N+1))
            ((M : Measure Draft.Array).restrict E)) (S ×ˢ T) =
          ∫⁻ a in E, ∫⁻ x in T, lowerPrefixKernel K N x S ∂K N (a (N+1))
            ∂(M : Measure Draft.Array) := by
        rw [Measure.bind_apply (hS.prod hT) (Kernel.aemeasurable _),
          lintegral_map (Kernel.measurable_coe _ (hS.prod hT)) (measurable_pi_apply (N+1))]
        simp_rw [lowerPrefixKernel_succ_apply_prod K N _ S T hS hT]
      rw [hleft, ih F hFtail,
        Measure.bind_apply hS (Kernel.aemeasurable _),
        lintegral_map (Kernel.measurable_coe _ hS) (measurable_pi_apply N), hright]
      have hcond := coherent_row_lintegral K M hM N E hE
        (T.indicator (fun x => lowerPrefixKernel K N x S))
        ((Kernel.measurable_coe _ hS).indicator hT)
      simp_rw [← Set.indicator_comp_right (fun a : Draft.Array => a N)] at hcond
      rw [setLIntegral_indicator ((measurable_pi_apply N) hT), Set.inter_comm] at hcond
      simp_rw [lintegral_indicator hT] at hcond
      exact hcond



theorem coherent_prefix_marginal (K : Links) [∀ n, IsMarkovKernel (K n)]
    (M : Draft.Law) (hM : Coherent K M) (N : ℕ) :
    Measure.map (arrayPrefix N) (M : Measure Draft.Array) =
      prefixMarginal K (lawRowMarginals M) N := by
  have h := coherent_lowerPrefix_restrict K M hM (N+1) Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  rw [lowerPrefixKernel, ← Measure.comp_assoc] at h
  have hrow := coherent_backwardMarginals K M hM N
  change Measure.map (fun a : Draft.Array => a N) (M : Measure Draft.Array) =
    K N ∘ₘ Measure.map (fun a : Draft.Array => a (N+1)) (M : Measure Draft.Array) at hrow
  rw [← hrow] at h
  have hfun : arrayRowsPrefix (N+1) = arrayPrefix N := funext (arrayRowsPrefix_succ_eq N)
  rw [hfun] at h
  exact h



theorem coherent_eq_orbitalBetaExtension (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) :
    M = orbitalBetaExtension θ (lawRowMarginals M) :=
  orbitalBetaExtension_unique_prefix θ (lawRowMarginals M)
    (coherent_backwardMarginals _ M hM) M (coherent_prefix_marginal _ M hM)

/-- Coherent array laws are uniquely determined by their individual row laws. -/
theorem coherent_law_ext (θ : Theta) (M P : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) (hP : Coherent (dixonAnderson θ) P)
    (hrows : ∀ n, Measure.map (fun a : Draft.Array => a n) (M : Measure Draft.Array) =
      Measure.map (fun a : Draft.Array => a n) (P : Measure Draft.Array)) : M = P := by
  have hμ : lawRowMarginals M = lawRowMarginals P := by
    funext n
    apply Subtype.ext
    exact hrows n
  rw [coherent_eq_orbitalBetaExtension θ M hM, hμ,
    ← coherent_eq_orbitalBetaExtension θ P hP]

theorem lawRowMarginals_orbitalBetaExtension (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) :
    lawRowMarginals (orbitalBetaExtension θ μ) = μ := by
  funext n
  apply Subtype.ext
  exact orbitalBetaExtension_row θ μ hμ n



def coherentLawEquivMarginals (θ : Theta) :
    {M : Draft.Law // Coherent (dixonAnderson θ) M} ≃
      {μ : RowMarginals // BackwardMarginals (dixonAnderson θ) μ} where
  toFun M := ⟨lawRowMarginals M.val, coherent_backwardMarginals _ M.val M.property⟩
  invFun μ := ⟨orbitalBetaExtension θ μ.val, orbitalBetaExtension_coherent θ μ.val μ.property⟩
  left_inv M := Subtype.ext (coherent_eq_orbitalBetaExtension θ M.val M.property).symm
  right_inv μ := Subtype.ext (lawRowMarginals_orbitalBetaExtension θ μ.val μ.property)



theorem existsUnique_coherent_row_extension (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) :
    ∃! M : Draft.Law, Coherent (dixonAnderson θ) M ∧
      ∀ n, Measure.map (fun a : Draft.Array => a n) (M : Measure Draft.Array) =
        (μ n : Measure (Row (n+1))) := by
  refine ⟨orbitalBetaExtension θ μ,
    ⟨orbitalBetaExtension_coherent θ μ hμ, orbitalBetaExtension_row θ μ hμ⟩, ?_⟩
  intro P hP
  apply coherent_law_ext θ P (orbitalBetaExtension θ μ) hP.1
    (orbitalBetaExtension_coherent θ μ hμ)
  intro n
  rw [hP.2 n, orbitalBetaExtension_row θ μ hμ n]

end OrbitalBeta.Foundations
