module

public import InterlacingDiffusions.Geometry
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm

/-! Integration of symmetric functions over the ordered chamber. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace InterlacingDiffusions

/-- The chamber whose coordinates become increasing after the indicated permutation. -/
def permutedStrictChamber {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {y | StrictMono (y ∘ σ)}

theorem measurableSet_permutedStrictChamber {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (permutedStrictChamber σ) := by
  exact (measurableSet_strictChamber n).preimage (by fun_prop)

theorem injective_of_mem_permutedStrictChamber {n : ℕ}
    {σ : Equiv.Perm (Fin n)} {y : Fin n → ℝ}
    (hy : y ∈ permutedStrictChamber σ) : Function.Injective y := by
  intro i j hij
  apply σ.symm.injective
  apply hy.injective
  simpa using hij

theorem pairwise_disjoint_permutedStrictChamber (n : ℕ) :
    Pairwise (fun σ τ : Equiv.Perm (Fin n) =>
      Disjoint (permutedStrictChamber σ) (permutedStrictChamber τ)) := by
  intro σ τ hστ
  apply Set.disjoint_left.mpr
  intro y hσ hτ
  apply hστ
  have hy := injective_of_mem_permutedStrictChamber hσ
  have heq := Tuple.unique_monotone hσ.monotone hτ.monotone
  apply Equiv.ext
  intro i
  exact hy (congrFun heq i)

theorem iUnion_permutedStrictChamber (n : ℕ) :
    (⋃ σ : Equiv.Perm (Fin n), permutedStrictChamber σ) =
      {y : Fin n → ℝ | Function.Injective y} := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ⟩
    exact injective_of_mem_permutedStrictChamber hσ
  · intro hy
    exact ⟨Tuple.sort y,
      (Tuple.monotone_sort y).strictMono_of_injective (hy.comp (Tuple.sort y).injective)⟩

theorem measurableSet_injective_tuple (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | Function.Injective y} := by
  simp only [Function.injective_iff_pairwise_ne, Pairwise, Function.onFun, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

/-- Distinct coordinates hold almost everywhere for identical diffuse product measures. -/
theorem ae_injective_tuple (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ] (n : ℕ) :
    ∀ᵐ y : Fin n → ℝ ∂Measure.pi (fun _ => μ), Function.Injective y := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun y => Function.injective_of_subsingleton y
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hp : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂μ.prod (Measure.pi (fun _ => μ)),
        Function.Injective (e.symm p) := by
      apply (Measure.ae_prod_iff_ae_ae
        ((measurableSet_injective_tuple (n + 1)).preimage e.symm.measurable)).mpr
      apply Filter.Eventually.of_forall
      intro a
      filter_upwards [ih, Filter.eventually_all.mpr
        (fun i : Fin n => Measure.ae_eval_ne (fun _ => μ) i a)] with y hy hne
      have hc : Function.Injective (Fin.cons a y) := by
        apply Fin.cons_injective_iff.mpr
        refine ⟨?_, hy⟩
        rintro ⟨i, hi⟩
        exact hne i hi
      simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero] using hc
    have h := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => μ) 0).quasiMeasurePreserving.ae hp
    change ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) => μ),
      Function.Injective (e.symm (e x)) at h
    simpa only [MeasurableEquiv.symm_apply_apply] using h

/-- Reindex coordinates by a permutation. -/
def coordinatePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun y := y ∘ σ
  invFun y := y ∘ σ.symm
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp
  measurable_toFun := by
    change Measurable (fun y : Fin n → ℝ => y ∘ σ)
    exact measurable_pi_iff.mpr (fun i => measurable_pi_apply (σ i))
  measurable_invFun := by
    change Measurable (fun y : Fin n → ℝ => y ∘ σ.symm)
    exact measurable_pi_iff.mpr (fun i => measurable_pi_apply (σ.symm i))

theorem measurePreserving_coordinatePerm {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (coordinatePerm σ) (Measure.pi (fun _ => μ))
      (Measure.pi (fun _ => μ)) := by
  have heq : (coordinatePerm σ : (Fin n → ℝ) → (Fin n → ℝ)) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm := by
    funext y i
    simp [coordinatePerm, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  rw [heq]
  exact measurePreserving_piCongrLeft (fun _ => μ) σ.symm

theorem integral_permutedStrictChamber_eq {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (F : (Fin n → ℝ) → ℝ)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) y, F (y ∘ σ) = F y)
    (σ : Equiv.Perm (Fin n)) :
    (∫ y in permutedStrictChamber σ, F y ∂Measure.pi (fun _ => μ)) =
      ∫ y in strictChamber n, F y ∂Measure.pi (fun _ => μ) := by
  have h := (measurePreserving_coordinatePerm μ σ).setIntegral_preimage_emb
    (coordinatePerm σ).measurableEmbedding F (strictChamber n)
  change (∫ y in permutedStrictChamber σ, F (y ∘ σ) ∂Measure.pi (fun _ => μ)) = _ at h
  simpa only [hsymm σ] using h

/-- A symmetric integrable function has equal integrals on the n! ordered chambers.
The product measure is the actual identical-factor Pi measure. -/
theorem integral_eq_factorial_mul_integral_strictChamber {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (F : (Fin n → ℝ) → ℝ) (hF : Integrable F (Measure.pi (fun _ => μ)))
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) y, F (y ∘ σ) = F y) :
    (∫ y, F y ∂Measure.pi (fun _ => μ)) =
      (n.factorial : ℝ) * ∫ y in strictChamber n, F y ∂Measure.pi (fun _ => μ) := by
  have hcover : ∀ᵐ y ∂Measure.pi (fun _ : Fin n => μ),
      y ∈ ⋃ σ : Equiv.Perm (Fin n), permutedStrictChamber σ := by
    rw [iUnion_permutedStrictChamber]
    exact ae_injective_tuple μ n
  calc
    _ = ∫ y in ⋃ σ : Equiv.Perm (Fin n), permutedStrictChamber σ,
        F y ∂Measure.pi (fun _ => μ) := integral_eq_setIntegral hcover F
    _ = ∑ σ : Equiv.Perm (Fin n),
        ∫ y in permutedStrictChamber σ, F y ∂Measure.pi (fun _ => μ) :=
      integral_iUnion_fintype measurableSet_permutedStrictChamber
        (pairwise_disjoint_permutedStrictChamber n) (fun _ => hF.integrableOn)
    _ = ∑ _σ : Equiv.Perm (Fin n),
        ∫ y in strictChamber n, F y ∂Measure.pi (fun _ => μ) := by
      apply Finset.sum_congr rfl
      intro σ _
      exact integral_permutedStrictChamber_eq μ F hsymm σ
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

theorem integral_eq_factorial_mul_integral_strictChamber_volume {n : ℕ}
    (F : (Fin n → ℝ) → ℝ) (hF : Integrable F)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) y, F (y ∘ σ) = F y) :
    (∫ y, F y) = (n.factorial : ℝ) * ∫ y in strictChamber n, F y :=
  integral_eq_factorial_mul_integral_strictChamber volume F hF hsymm

end InterlacingDiffusions
