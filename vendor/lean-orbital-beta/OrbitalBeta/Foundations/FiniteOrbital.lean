module

public import OrbitalBeta.Boundary.DixonAnderson
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
Finite orbital laws, with every upper row included in its prefix.
The representation is the iterated product W₁ × ... × Wₙ; the zero prefix
is the one-point measurable space. No infinite extension is asserted here.
Source: arXiv:1905.08684v2, Definition 1.6 and equation (6).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace OrbitalBeta.Foundations
open Draft

/-- Iterated measurable product of the first `N` nonempty weak rows. -/
@[reducible] def OrbitalPrefix : ℕ → Type
  | 0 => Unit
  | N+1 => OrbitalPrefix N × Row (N+1)

@[reducible] instance orbitalPrefixMeasurableSpace : (N : ℕ) → MeasurableSpace (OrbitalPrefix N)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | N+1 => @Prod.instMeasurableSpace (OrbitalPrefix N) (Row (N+1))
      (orbitalPrefixMeasurableSpace N) inferInstance

/-- Read all rows with their paper-level indices from the iterated product. -/
def prefixRows : (N : ℕ) → OrbitalPrefix N → (i : Fin N) → Row (i.val+1)
  | 0, _, i => Fin.elim0 i
  | N+1, p, i => Fin.lastCases p.2 (fun j => prefixRows N p.1 j) i

/-- Pack the indexed finite family into the iterated product. -/
def rowsPrefix : (N : ℕ) → ((i : Fin N) → Row (i.val+1)) → OrbitalPrefix N
  | 0, _ => ()
  | N+1, r => (rowsPrefix N (fun i => r i.castSucc), r (Fin.last N))

theorem rowsPrefix_prefixRows : ∀ (N : ℕ) (p : OrbitalPrefix N),
    rowsPrefix N (prefixRows N p) = p := by
  intro N
  induction N with
  | zero => intro p; exact Unit.ext _ _
  | succ N ih =>
      intro p
      simp only [rowsPrefix, prefixRows, Fin.lastCases_castSucc, Fin.lastCases_last, ih]

theorem prefixRows_rowsPrefix : ∀ (N : ℕ) (r : (i : Fin N) → Row (i.val+1)),
    prefixRows N (rowsPrefix N r) = r := by
  intro N
  induction N with
  | zero => intro r; funext i; exact Fin.elim0 i
  | succ N ih =>
      intro r
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [prefixRows, rowsPrefix, Fin.lastCases_last]
      · simp only [prefixRows, rowsPrefix, Fin.lastCases_castSucc, ih]

theorem measurable_prefixRows : ∀ N, Measurable (prefixRows N) := by
  intro N
  induction N with
  | zero => exact Measurable.of_eval fun i => Fin.elim0 i
  | succ N ih =>
      apply Measurable.of_eval
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [prefixRows, Fin.lastCases_last] using
          (measurable_snd : Measurable (Prod.snd : OrbitalPrefix (N+1) → Row (N+1)))
      · simpa only [prefixRows, Fin.lastCases_castSucc, Function.comp_def] using
          ((measurable_pi_apply j).comp ih).comp
            (measurable_fst : Measurable (Prod.fst : OrbitalPrefix (N+1) → OrbitalPrefix N))

theorem measurable_rowsPrefix : ∀ N, Measurable (rowsPrefix N) := by
  intro N
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
      exact (ih.comp (Measurable.of_eval fun i => measurable_pi_apply i.castSucc)).prodMk
        (measurable_pi_apply (Fin.last N))

/-- Exact measurable identification with all rows of levels one through `N`. -/
def orbitalPrefixEquivRows (N : ℕ) :
    OrbitalPrefix N ≃ᵐ ((i : Fin N) → Row (i.val+1)) where
  toFun := prefixRows N
  invFun := rowsPrefix N
  left_inv := rowsPrefix_prefixRows N
  right_inv := prefixRows_rowsPrefix N
  measurable_toFun := measurable_prefixRows N
  measurable_invFun := measurable_rowsPrefix N

/-- The actual finite backward product of an arbitrary system of links.
Input and output both include the fixed upper row of level `n+1`. -/
def finiteOrbital (K : Links) : (n : ℕ) → Kernel (Row (n+1)) (OrbitalPrefix (n+1))
  | 0 => Kernel.deterministic (fun b => ((), b)) (measurable_const.prodMk measurable_id)
  | n+1 => (finiteOrbital K n ∘ₖ K n) ×ₖ Kernel.id

@[simp] theorem finiteOrbital_zero (K : Links) (b : Row 1) :
    finiteOrbital K 0 b = Measure.dirac ((), b) := rfl

theorem finiteOrbital_succ (K : Links) (n : ℕ) :
    finiteOrbital K (n+1) = (finiteOrbital K n ∘ₖ K n) ×ₖ Kernel.id := rfl

instance finiteOrbital_isMarkov (K : Links) [∀ n, IsMarkovKernel (K n)] :
    (n : ℕ) → IsMarkovKernel (finiteOrbital K n)
  | 0 => by unfold finiteOrbital; infer_instance
  | n+1 => by
      have := finiteOrbital_isMarkov K n
      rw [finiteOrbital_succ]
      infer_instance

/-- Explicit recursive disintegration: sample the preceding row with `K n`,
then its lower prefix, and append the fixed upper row. -/
theorem finiteOrbital_succ_apply (K : Links) [∀ n, IsMarkovKernel (K n)]
    (n : ℕ) (b : Row (n+2)) :
    finiteOrbital K (n+1) b =
      Measure.map (fun p => (p,b)) ((finiteOrbital K n ∘ₖ K n) b) := by
  rw [finiteOrbital_succ, Kernel.prod_apply, Kernel.id_apply, Measure.prod_dirac]

/-- Exact recursive backward law for nonnegative measurable observables. -/
theorem lintegral_finiteOrbital_succ (K : Links) [∀ n, IsMarkovKernel (K n)]
    (n : ℕ) (b : Row (n+2))
    (f : OrbitalPrefix (n+2) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂finiteOrbital K (n+1) b =
      ∫⁻ a, ∫⁻ p, f (p,b) ∂finiteOrbital K n a ∂K n b := by
  rw [finiteOrbital_succ, Kernel.lintegral_prod_id hf]
  exact Kernel.lintegral_comp _ _ _ (hf.comp (measurable_id.prodMk measurable_const))

/-- Removing the upper row leaves exactly the preceding-link mixture. -/
theorem finiteOrbital_lower (K : Links) [∀ n, IsMarkovKernel (K n)] (n : ℕ) :
    (finiteOrbital K (n+1)).map Prod.fst = finiteOrbital K n ∘ₖ K n := by
  rw [finiteOrbital_succ]
  simpa only [Kernel.fst_eq] using Kernel.fst_prod (finiteOrbital K n ∘ₖ K n)
    (Kernel.id : Kernel (Row (n+2)) (Row (n+2)))

/-- The top marginal is the given upper row, exactly and at every row. -/
theorem finiteOrbital_top (K : Links) [∀ n, IsMarkovKernel (K n)] (n : ℕ) :
    (finiteOrbital K n).map Prod.snd = Kernel.id := by
  cases n with
  | zero =>
      rw [finiteOrbital, Kernel.deterministic_map]
      rfl
      exact measurable_snd
  | succ n =>
      rw [finiteOrbital_succ]
      simpa only [Kernel.snd_eq] using Kernel.snd_prod (finiteOrbital K n ∘ₖ K n)
        (Kernel.id : Kernel (Row (n+2)) (Row (n+2)))

/-- In particular the penultimate row has exactly the prescribed link law. -/
theorem finiteOrbital_predecessor (K : Links) [∀ n, IsMarkovKernel (K n)] (n : ℕ) :
    (finiteOrbital K (n+1)).map (fun p => p.1.2) = K n := by
  change (finiteOrbital K (n+1)).map (Prod.snd ∘ Prod.fst) = K n
  rw [Kernel.map_comp_right _ measurable_fst measurable_snd, finiteOrbital_lower,
    Kernel.map_comp, finiteOrbital_top, Kernel.id_comp]

/-- The probability normalisation is pointwise, including repeated upper roots. -/
theorem finiteOrbital_mass (K : Links) [∀ n, IsMarkovKernel (K n)]
    (n : ℕ) (b : Row (n+1)) : finiteOrbital K n b Set.univ = 1 := measure_univ

/-- The joint law of the top two rows is precisely the prescribed link. -/
theorem finiteOrbital_top_predecessor (K : Links) [∀ n, IsMarkovKernel (K n)] (n : ℕ) :
    (finiteOrbital K (n+1)).map (fun p => (p.2, p.1.2)) = Kernel.id ×ₖ K n := by
  change (finiteOrbital K (n+1)).map (Prod.swap ∘ Prod.map Prod.snd id) = _
  rw [finiteOrbital_succ,
    Kernel.map_comp_right _ (measurable_snd.prodMap measurable_id) measurable_swap,
    ← Kernel.map_prod_map _ _ measurable_snd measurable_id,
    Kernel.map_comp, finiteOrbital_top, Kernel.id_comp, Kernel.map_id,
    Kernel.map_prod_swap]

/-- A finite upper-row measure produces an actual prefix measure by the
constructed finite product. This is also meaningful for arbitrary measures. -/
def finiteOrbitalMeasure (K : Links) (n : ℕ) (μ : Measure (Row (n+1))) :
    Measure (OrbitalPrefix (n+1)) := finiteOrbital K n ∘ₘ μ

instance finiteOrbitalMeasure_isProbability (K : Links) [∀ n, IsMarkovKernel (K n)]
    (n : ℕ) (μ : Measure (Row (n+1))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (finiteOrbitalMeasure K n μ) := by
  unfold finiteOrbitalMeasure
  infer_instance

/-- Exact disintegration of the whole lower prefix conditional on the upper row.
No regular-conditional-distribution selection or infinite extension is assumed. -/
theorem finiteOrbitalMeasure_top_lower (K : Links) [∀ n, IsMarkovKernel (K n)]
    (n : ℕ) (μ : Measure (Row (n+2))) [SFinite μ] :
    Measure.map Prod.swap (finiteOrbitalMeasure K (n+1) μ) =
      μ ⊗ₘ (finiteOrbital K n ∘ₖ K n) := by
  rw [finiteOrbitalMeasure, Measure.map_comp _ _ measurable_swap,
    finiteOrbital_succ, Kernel.map_prod_swap, Measure.compProd_eq_comp_prod]

/-- Integrating out the rest of the lower prefix gives the exact two-row
backward conditional identity under any finite upper-row distribution. -/
theorem finiteOrbitalMeasure_top_predecessor (K : Links) [∀ n, IsMarkovKernel (K n)]
    (n : ℕ) (μ : Measure (Row (n+2))) [SFinite μ] :
    Measure.map (fun p => (p.2, p.1.2)) (finiteOrbitalMeasure K (n+1) μ) = μ ⊗ₘ K n := by
  have hm : Measurable (fun p : OrbitalPrefix (n+2) => (p.2, p.1.2)) := by fun_prop
  rw [finiteOrbitalMeasure, Measure.map_comp _ _ hm,
    finiteOrbital_top_predecessor, Measure.compProd_eq_comp_prod]

/-- The upper row is fixed almost surely, with no exceptional input row. -/
theorem finiteOrbital_top_ae (K : Links) [∀ n, IsMarkovKernel (K n)]
    (n : ℕ) (b : Row (n+1)) :
    ∀ᵐ p ∂finiteOrbital K n b, p.2 = b := by
  have hmap : Measure.map Prod.snd (finiteOrbital K n b) = Measure.dirac b := by
    rw [← Kernel.map_apply _ measurable_snd, finiteOrbital_top, Kernel.id_apply]
  apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_singleton b)).mp
  rw [hmap]
  change ∀ᵐ y ∂Measure.dirac b, y = b
  simp

/-- All adjacent rows in the finite prefix interlace, including ties. -/
def PrefixInterlaces : (N : ℕ) → OrbitalPrefix N → Prop
  | 0, _ => True
  | 1, _ => True
  | n+2, p => PrefixInterlaces (n+1) p.1 ∧ Interlaces p.1.2 p.2

theorem measurableSet_prefixInterlaces : (N : ℕ) →
    MeasurableSet {p : OrbitalPrefix N | PrefixInterlaces N p}
  | 0 => MeasurableSet.univ
  | 1 => MeasurableSet.univ
  | n+2 =>
      ((measurableSet_prefixInterlaces (n+1)).preimage measurable_fst).inter
        ((isClosed_interlaces (n+1)).measurableSet.preimage
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

/-- The iterated-product support is exactly adjacent interlacing in the
indexed row representation, with the same multiplicities and weak order. -/
theorem prefixInterlaces_iff_rows (n : ℕ) (p : OrbitalPrefix (n+1)) :
    PrefixInterlaces (n+1) p ↔
      ∀ i : Fin n, Interlaces (prefixRows (n+1) p i.castSucc)
        (prefixRows (n+1) p i.succ) := by
  induction n with
  | zero => exact iff_of_true True.intro (fun i => Fin.elim0 i)
  | succ n ih =>
      rw [PrefixInterlaces, ih, Fin.forall_iff_castSucc]
      simp only [prefixRows, Fin.lastCases_castSucc, Fin.succ_castSucc,
        Fin.lastCases_last, Fin.succ_last, and_comm]

/-- Interlacing support follows from the link support at every preceding row. -/
theorem finiteOrbital_ae_interlaces (K : Links) [∀ n, IsMarkovKernel (K n)]
    (hK : ∀ n b, ∀ᵐ a ∂K n b, Interlaces a b) :
    ∀ (n : ℕ) (b : Row (n+1)),
      ∀ᵐ p ∂finiteOrbital K n b, PrefixInterlaces (n+1) p := by
  intro n
  induction n with
  | zero => intro b; exact ae_of_all _ fun _ => True.intro
  | succ n ih =>
      intro b
      rw [finiteOrbital_succ_apply]
      apply (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
        (measurableSet_prefixInterlaces (n+2))).mpr
      change ∀ᵐ p ∂(finiteOrbital K n ∘ₖ K n) b,
        PrefixInterlaces (n+1) p ∧ Interlaces p.2 b
      apply Kernel.ae_comp_of_ae_ae
        ((measurableSet_prefixInterlaces (n+1)).inter
          ((measurableSet_interlaces (n+1) b).preimage measurable_snd))
      filter_upwards [hK n b] with a ha
      filter_upwards [ih a, finiteOrbital_top_ae K n a] with p hp htop
      exact ⟨hp, by change Interlaces p.2 b; rw [htop]; exact ha⟩

 
def orbitalBetaPrefix (θ : Theta) (n : ℕ) :
    Kernel (Row (n+1)) (OrbitalPrefix (n+1)) := finiteOrbital (dixonAnderson θ) n

instance orbitalBetaPrefix_isMarkov (θ : Theta) (n : ℕ) :
    IsMarkovKernel (orbitalBetaPrefix θ n) := finiteOrbital_isMarkov _ n

theorem orbitalBetaPrefix_ae_interlaces (θ : Theta) (n : ℕ) (b : Row (n+1)) :
    ∀ᵐ p ∂orbitalBetaPrefix θ n b, PrefixInterlaces (n+1) p :=
  finiteOrbital_ae_interlaces _ (fun n b => ((dixonAnderson_spec θ).2 n b).1) n b

theorem orbitalBetaPrefix_top (θ : Theta) (n : ℕ) :
    (orbitalBetaPrefix θ n).map Prod.snd = Kernel.id := finiteOrbital_top _ n

theorem lintegral_orbitalBetaPrefix_succ (θ : Theta) (n : ℕ) (b : Row (n+2))
    (f : OrbitalPrefix (n+2) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂orbitalBetaPrefix θ (n+1) b =
      ∫⁻ a, ∫⁻ p, f (p,b) ∂orbitalBetaPrefix θ n a ∂dixonAnderson θ n b :=
  lintegral_finiteOrbital_succ _ n b f hf

/-- The actual finite orbital law in the direct dependent-product representation. -/
def orbitalBetaRows (θ : Theta) (n : ℕ) :
    Kernel (Row (n+1)) ((i : Fin (n+1)) → Row (i.val+1)) :=
  (orbitalBetaPrefix θ n).map (prefixRows (n+1))

instance orbitalBetaRows_isMarkov (θ : Theta) (n : ℕ) :
    IsMarkovKernel (orbitalBetaRows θ n) :=
  Kernel.IsMarkovKernel.map _ (measurable_prefixRows (n+1))

theorem orbitalBetaRows_top (θ : Theta) (n : ℕ) :
    (orbitalBetaRows θ n).map (fun r => r (Fin.last n)) = Kernel.id := by
  rw [orbitalBetaRows, ← Kernel.map_comp_right _ (measurable_prefixRows (n+1))
    (measurable_pi_apply (Fin.last n))]
  simpa only [Function.comp_def, prefixRows, Fin.lastCases_last] using orbitalBetaPrefix_top θ n

theorem orbitalBetaRows_ae_interlaces (θ : Theta) (n : ℕ) (b : Row (n+1)) :
    ∀ᵐ r ∂orbitalBetaRows θ n b,
      ∀ i : Fin n, Interlaces (r i.castSucc) (r i.succ) := by
  rw [orbitalBetaRows, Kernel.map_apply _ (measurable_prefixRows (n+1))]
  have hm : MeasurableSet {r : (i : Fin (n+1)) → Row (i.val+1) |
      ∀ i : Fin n, Interlaces (r i.castSucc) (r i.succ)} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have hf : Measurable (fun r : (j : Fin (n+1)) → Row (j.val+1) =>
        (r i.castSucc, r i.succ)) :=
      (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)
    exact (isClosed_interlaces (i.val+1)).measurableSet.preimage hf
  apply (ae_map_iff (measurable_prefixRows (n+1)).aemeasurable hm).mpr
  filter_upwards [orbitalBetaPrefix_ae_interlaces θ n b] with p hp
  exact (prefixInterlaces_iff_rows n p).mp hp

/-- The actual orbital-beta prefix under an arbitrary prescribed upper-row law. -/
def orbitalBetaPrefixMeasure (θ : Theta) (n : ℕ) (μ : Measure (Row (n+1))) :
    Measure (OrbitalPrefix (n+1)) := finiteOrbitalMeasure (dixonAnderson θ) n μ

instance orbitalBetaPrefixMeasure_isProbability (θ : Theta) (n : ℕ)
    (μ : Measure (Row (n+1))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (orbitalBetaPrefixMeasure θ n μ) :=
  finiteOrbitalMeasure_isProbability _ n μ

theorem orbitalBetaPrefixMeasure_ae_interlaces (θ : Theta) (n : ℕ)
    (μ : Measure (Row (n+1))) :
    ∀ᵐ p ∂orbitalBetaPrefixMeasure θ n μ, PrefixInterlaces (n+1) p := by
  apply Measure.ae_comp_of_ae_ae (measurableSet_prefixInterlaces (n+1))
  exact ae_of_all μ (orbitalBetaPrefix_ae_interlaces θ n)

/-- Every prescribed top marginal is retained by the finite construction. -/
theorem orbitalBetaPrefixMeasure_top (θ : Theta) (n : ℕ) (μ : Measure (Row (n+1))) :
    Measure.map Prod.snd (orbitalBetaPrefixMeasure θ n μ) = μ := by
  rw [orbitalBetaPrefixMeasure, finiteOrbitalMeasure, Measure.map_comp _ _ measurable_snd,
    finiteOrbital_top, Measure.id_comp]

/-- Actual finite-prefix disintegration; all hypotheses on the DA links are supplied. -/
theorem orbitalBetaPrefixMeasure_top_lower (θ : Theta) (n : ℕ)
    (μ : Measure (Row (n+2))) [SFinite μ] :
    Measure.map Prod.swap (orbitalBetaPrefixMeasure θ (n+1) μ) =
      μ ⊗ₘ (orbitalBetaPrefix θ n ∘ₖ dixonAnderson θ n) :=
  finiteOrbitalMeasure_top_lower _ n μ

theorem orbitalBetaPrefixMeasure_top_predecessor (θ : Theta) (n : ℕ)
    (μ : Measure (Row (n+2))) [SFinite μ] :
    Measure.map (fun p => (p.2, p.1.2)) (orbitalBetaPrefixMeasure θ (n+1) μ) =
      μ ⊗ₘ dixonAnderson θ n := finiteOrbitalMeasure_top_predecessor _ n μ

/-- The finite backward identity on measurable events of the upper row. -/
theorem orbitalBetaPrefixMeasure_backward_event (θ : Theta) (n : ℕ)
    (μ : Measure (Row (n+2))) [SFinite μ]
    (E : Set (Row (n+2))) (B : Set (Row (n+1)))
    (hE : MeasurableSet E) (hB : MeasurableSet B) :
    orbitalBetaPrefixMeasure θ (n+1) μ {p | p.2 ∈ E ∧ p.1.2 ∈ B} =
      ∫⁻ b in E, dixonAnderson θ n b B ∂μ := by
  have hm : Measurable (fun p : OrbitalPrefix (n+2) => (p.2, p.1.2)) := by fun_prop
  change orbitalBetaPrefixMeasure θ (n+1) μ
    ((fun p => (p.2,p.1.2)) ⁻¹' (E ×ˢ B)) = _
  rw [← Measure.map_apply hm (hE.prod hB), orbitalBetaPrefixMeasure_top_predecessor,
    Measure.compProd_apply_prod hE hB]

/-- Equation (6) for the final backward step of each actual finite prefix.
The conditioning event belongs to the upper row. The identity for arbitrary
earlier rows conditioned on their full finite upper tail is not asserted here. -/
theorem orbitalBetaPrefixMeasure_backward (θ : Theta) (n : ℕ)
    (μ : Measure (Row (n+2))) [SFinite μ]
    (E : Set (Row (n+2))) (B : Set (Row (n+1)))
    (hE : MeasurableSet E) (hB : MeasurableSet B) :
    orbitalBetaPrefixMeasure θ (n+1) μ {p | p.2 ∈ E ∧ p.1.2 ∈ B} =
      ∫⁻ p in {p | p.2 ∈ E}, dixonAnderson θ n p.2 B
        ∂orbitalBetaPrefixMeasure θ (n+1) μ := by
  rw [orbitalBetaPrefixMeasure_backward_event θ n μ E B hE hB]
  have h := setLIntegral_map (μ := orbitalBetaPrefixMeasure θ (n+1) μ)
    hE (Kernel.measurable_coe (dixonAnderson θ n) hB) measurable_snd
  rw [orbitalBetaPrefixMeasure_top] at h
  exact h

end OrbitalBeta.Foundations
