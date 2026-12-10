module

public import OrbitalBeta.Foundations.FiniteOrbital
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
Finite-prefix consistency and countable extension for coherent row marginals.
The finite products are the checked products of `FiniteOrbital`; forward
conditional kernels below are constructed by disintegration, not assumed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal
namespace OrbitalBeta.Foundations
open Draft

abbrev RowMarginals := ∀ n : ℕ, ProbabilityMeasure (Row (n+1))

/-- The exact adjacent backward marginal identities. -/
def BackwardMarginals (K : Links) (μ : RowMarginals) : Prop :=
  ∀ n, (μ n : Measure (Row (n+1))) = K n ∘ₘ (μ (n+1) : Measure (Row (n+2)))

/-- All finite prefix laws are constructed from the prescribed upper-row law. -/
def prefixMarginal (K : Links) (μ : RowMarginals) (n : ℕ) :
    Measure (OrbitalPrefix (n+1)) := finiteOrbitalMeasure K n (μ n : Measure (Row (n+1)))

instance prefixMarginal_isProbability (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (n : ℕ) : IsProbabilityMeasure (prefixMarginal K μ n) :=
  finiteOrbitalMeasure_isProbability K n _

/-- Adjacent consistency of the full finite products follows from row coherence. -/
theorem prefixMarginal_lower (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (hμ : BackwardMarginals K μ) (n : ℕ) :
    Measure.map Prod.fst (prefixMarginal K μ (n+1)) = prefixMarginal K μ n := by
  rw [prefixMarginal, finiteOrbitalMeasure, Measure.map_comp _ _ measurable_fst,
    finiteOrbital_lower, ← Measure.comp_assoc, ← hμ n]
  rfl

def finIicEquiv (n : ℕ) : Fin (n+1) ≃ (Iic n : Finset ℕ) where
  toFun i := ⟨i.val, mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩
  invFun i := ⟨i.val, Nat.lt_succ_of_le (mem_Iic.mp i.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The checked finite prefixes in the interval-indexed representation used by
Mathlib's Ionescu–Tulcea theorem. -/
def prefixIicEquiv (n : ℕ) :
    OrbitalPrefix (n+1) ≃ᵐ ((i : Iic n) → Row (i.val+1)) where
  toFun p i := prefixRows (n+1) p ⟨i.val, Nat.lt_succ_of_le (mem_Iic.mp i.property)⟩
  invFun r := rowsPrefix (n+1) (fun j => r ⟨j.val, mem_Iic.mpr (Nat.le_of_lt_succ j.isLt)⟩)
  left_inv p := rowsPrefix_prefixRows (n+1) p
  right_inv r := by
    funext i
    change prefixRows (n+1) (rowsPrefix (n+1) _) _ = _
    rw [prefixRows_rowsPrefix]
  measurable_toFun := by
    change Measurable (fun p : OrbitalPrefix (n+1) => fun i : Iic n =>
      prefixRows (n+1) p ⟨i.val, Nat.lt_succ_of_le (mem_Iic.mp i.property)⟩)
    exact Measurable.of_eval fun i =>
      (measurable_pi_apply (⟨i.val, Nat.lt_succ_of_le (mem_Iic.mp i.property)⟩ : Fin (n+1))).comp
        (measurable_prefixRows (n+1))
  measurable_invFun := by
    change Measurable (fun r : (i : Iic n) → Row (i.val+1) =>
      rowsPrefix (n+1) (fun j => r ⟨j.val, mem_Iic.mpr (Nat.le_of_lt_succ j.isLt)⟩))
    apply (measurable_rowsPrefix (n+1)).comp
    exact Measurable.of_eval fun j =>
      (measurable_pi_apply (⟨j.val, mem_Iic.mpr (Nat.le_of_lt_succ j.isLt)⟩ : Iic n) :
        Measurable (fun r : (i : Iic n) → Row (i.val+1) =>
          r ⟨j.val, mem_Iic.mpr (Nat.le_of_lt_succ j.isLt)⟩))

def iicPrefixMarginal (K : Links) (μ : RowMarginals) (n : ℕ) :
    Measure ((i : Iic n) → Row (i.val+1)) :=
  Measure.map (prefixIicEquiv n) (prefixMarginal K μ n)

instance iicPrefixMarginal_isProbability (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (n : ℕ) : IsProbabilityMeasure (iicPrefixMarginal K μ n) := by
  unfold iicPrefixMarginal
  infer_instance

theorem prefixIicEquiv_lower (n : ℕ) (p : OrbitalPrefix (n+2)) :
    prefixIicEquiv n p.1 = frestrictLe₂ (π := fun n => Row (n+1))
      (Nat.le_succ n) (prefixIicEquiv (n+1) p) := by
  funext i
  change prefixRows (n+1) p.1 ((finIicEquiv n).symm i) =
    prefixRows (n+2) p (((finIicEquiv n).symm i).castSucc)
  simp only [prefixRows, Fin.lastCases_castSucc]

theorem prefixIicEquiv_last (n : ℕ) (p : OrbitalPrefix (n+1)) :
    prefixIicEquiv n p ⟨n, mem_Iic.mpr le_rfl⟩ = p.2 := by
  change prefixRows (n+1) p (Fin.last n) = p.2
  simp only [prefixRows, Fin.lastCases_last]

/-- Measurable splitting into the previous prefix and the next row. -/
def iicSplitEquiv (n : ℕ) :
    ((i : Iic (n+1)) → Row (i.val+1)) ≃ᵐ
      (((i : Iic n) → Row (i.val+1)) × Row (n+2)) :=
  (prefixIicEquiv (n+1)).symm.trans
    ((prefixIicEquiv n).prodCongr (MeasurableEquiv.refl _))

theorem iicSplitEquiv_apply (n : ℕ) (x : (i : Iic (n+1)) → Row (i.val+1)) :
    iicSplitEquiv n x =
      (frestrictLe₂ (π := fun n => Row (n+1)) (Nat.le_succ n) x,
        x ⟨n+1, mem_Iic.mpr le_rfl⟩) := by
  obtain ⟨p, rfl⟩ := (prefixIicEquiv (n+1)).surjective x
  simp only [iicSplitEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.symm_apply_apply,
    MeasurableEquiv.prodCongr]
  change (prefixIicEquiv n p.1, p.2) = _
  rw [← prefixIicEquiv_lower, prefixIicEquiv_last]

/-- The prefix consistency in the interval-indexed representation. -/
theorem iicPrefixMarginal_lower (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (hμ : BackwardMarginals K μ) (n : ℕ) :
    Measure.map (frestrictLe₂ (π := fun n => Row (n+1)) (Nat.le_succ n))
      (iicPrefixMarginal K μ (n+1)) =
      iicPrefixMarginal K μ n := by
  rw [iicPrefixMarginal, Measure.map_map
    (measurable_frestrictLe₂ (X := fun n => Row (n+1)) (Nat.le_succ n))
    (prefixIicEquiv (n+1)).measurable]
  change Measure.map (fun p => frestrictLe₂ (π := fun n => Row (n+1))
    (Nat.le_succ n) (prefixIicEquiv (n+1) p)) _ = _
  have hfun : (fun p : OrbitalPrefix (n+2) => frestrictLe₂ (π := fun n => Row (n+1))
      (Nat.le_succ n) (prefixIicEquiv (n+1) p)) = (fun p => prefixIicEquiv n p.1) :=
    funext fun p => (prefixIicEquiv_lower n p).symm
  rw [hfun]
  change Measure.map ((prefixIicEquiv n) ∘ Prod.fst) (prefixMarginal K μ (n+1)) = _
  rw [← Measure.map_map (prefixIicEquiv n).measurable measurable_fst,
    prefixMarginal_lower K μ hμ n]
  rfl

instance extensionRowNonempty (N : ℕ) : Nonempty (Row N) := ⟨constantRow N 0⟩

/-- The actual consecutive joint law, transported to the forward-prefix format. -/
def forwardPrefixJoint (K : Links) (μ : RowMarginals) (n : ℕ) :
    Measure ((((i : Iic n) → Row (i.val+1))) × Row (n+2)) :=
  Measure.map (iicSplitEquiv n) (iicPrefixMarginal K μ (n+1))

instance forwardPrefixJoint_isProbability (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (n : ℕ) : IsProbabilityMeasure (forwardPrefixJoint K μ n) := by
  unfold forwardPrefixJoint
  infer_instance

/-- Forward kernels are constructed by standard-Borel disintegration of
the actual consecutive finite prefix laws. -/
def forwardPrefixKernel (K : Links) [∀ n, IsMarkovKernel (K n)] (μ : RowMarginals)
    (n : ℕ) : Kernel ((i : Iic n) → Row (i.val+1)) (Row (n+2)) :=
  (forwardPrefixJoint K μ n).condKernel

instance forwardPrefixKernel_isMarkov (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (n : ℕ) : IsMarkovKernel (forwardPrefixKernel K μ n) := by
  unfold forwardPrefixKernel
  infer_instance

theorem forwardPrefixJoint_fst (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (hμ : BackwardMarginals K μ) (n : ℕ) :
    (forwardPrefixJoint K μ n).fst = iicPrefixMarginal K μ n := by
  rw [Measure.fst, forwardPrefixJoint,
    Measure.map_map measurable_fst (iicSplitEquiv n).measurable]
  simpa only [Function.comp_def, iicSplitEquiv_apply] using iicPrefixMarginal_lower K μ hμ n

theorem forwardPrefixKernel_disintegrate (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (hμ : BackwardMarginals K μ) (n : ℕ) :
    iicPrefixMarginal K μ n ⊗ₘ forwardPrefixKernel K μ n = forwardPrefixJoint K μ n := by
  rw [← forwardPrefixJoint_fst K μ hμ n]
  unfold forwardPrefixKernel
  exact Measure.disintegrate _ _

/-- An actual probability measure on infinite arrays, constructed with
Ionescu–Tulcea from the checked finite-prefix conditional kernels. Its
prescribed-marginal theorem below requires `BackwardMarginals`. -/
def coherentExtensionMeasure (K : Links) [∀ n, IsMarkovKernel (K n)] (μ : RowMarginals) :
    Measure Draft.Array :=
  Kernel.traj (X := fun n => Row (n+1)) (forwardPrefixKernel K μ) 0 ∘ₘ iicPrefixMarginal K μ 0

instance coherentExtensionMeasure_isProbability (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) : IsProbabilityMeasure (coherentExtensionMeasure K μ) := by
  unfold coherentExtensionMeasure
  infer_instance

/-- Forward disintegration identity inherited from the actual Ionescu–Tulcea
trajectory. This holds before imposing backward consistency. -/
theorem coherentExtensionMeasure_forward (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (n : ℕ) :
    (coherentExtensionMeasure K μ).map (frestrictLe (π := fun n => Row (n+1)) n)
        ⊗ₘ forwardPrefixKernel K μ n =
      (coherentExtensionMeasure K μ).map
        (fun x => (frestrictLe n x, x (n+1))) := by
  rw [Measure.compProd_eq_comp_prod, coherentExtensionMeasure,
    Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
    Measure.comp_assoc, Measure.map_comp _ _ (by fun_prop)]
  congr with x₀ : 1
  rw [Kernel.comp_apply, ← Measure.compProd_eq_comp_prod,
    Kernel.map_apply _ (by fun_prop), Kernel.partialTraj_compProd_eq_map_traj (Nat.zero_le n)]

/-- Every finite prefix of the infinite extension is exactly the constructed
backward finite product with the prescribed upper-row law. -/
theorem coherentExtensionMeasure_iic (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (hμ : BackwardMarginals K μ) (n : ℕ) :
    (coherentExtensionMeasure K μ).map (frestrictLe (π := fun n => Row (n+1)) n) =
      iicPrefixMarginal K μ n := by
  induction n with
  | zero =>
      rw [coherentExtensionMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  | succ n ih =>
      apply (iicSplitEquiv n).measurableEmbedding.map_injective
      rw [Measure.map_map (iicSplitEquiv n).measurable (measurable_frestrictLe _)]
      have hsplit : (fun x : Draft.Array => iicSplitEquiv n (frestrictLe (n+1) x)) =
          (fun x => (frestrictLe n x, x (n+1))) := by
        funext x
        rw [iicSplitEquiv_apply]
        rfl
      change Measure.map (fun x : Draft.Array => iicSplitEquiv n (frestrictLe (n+1) x)) _ = _
      rw [hsplit, ← coherentExtensionMeasure_forward K μ n, ih,
        forwardPrefixKernel_disintegrate K μ hμ n]
      rfl

/-- The natural projection of an infinite array to its first `n+1` rows. -/
def arrayPrefix (n : ℕ) (a : Draft.Array) : OrbitalPrefix (n+1) :=
  (prefixIicEquiv n).symm (frestrictLe n a)

theorem measurable_arrayPrefix (n : ℕ) : Measurable (arrayPrefix n) :=
  (prefixIicEquiv n).symm.measurable.comp (measurable_frestrictLe n)

theorem coherentExtensionMeasure_prefix (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (hμ : BackwardMarginals K μ) (n : ℕ) :
    Measure.map (arrayPrefix n) (coherentExtensionMeasure K μ) = prefixMarginal K μ n := by
  change Measure.map ((prefixIicEquiv n).symm ∘ frestrictLe (π := fun n => Row (n+1)) n) _ = _
  rw [← Measure.map_map (prefixIicEquiv n).symm.measurable (measurable_frestrictLe _),
    coherentExtensionMeasure_iic K μ hμ n, iicPrefixMarginal, MeasurableEquiv.map_symm_map]

theorem arrayPrefix_top (n : ℕ) (a : Draft.Array) : (arrayPrefix n a).2 = a n := by
  have h := prefixIicEquiv_last n (arrayPrefix n a)
  rw [arrayPrefix, MeasurableEquiv.apply_symm_apply] at h
  exact h.symm

theorem arrayPrefix_lower (n : ℕ) (a : Draft.Array) :
    (arrayPrefix (n+1) a).1 = arrayPrefix n a := by
  apply (prefixIicEquiv n).injective
  rw [prefixIicEquiv_lower, arrayPrefix, MeasurableEquiv.apply_symm_apply,
    arrayPrefix, MeasurableEquiv.apply_symm_apply]
  rfl

theorem prefixMarginal_top (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (n : ℕ) :
    Measure.map Prod.snd (prefixMarginal K μ n) = (μ n : Measure (Row (n+1))) := by
  rw [prefixMarginal, finiteOrbitalMeasure, Measure.map_comp _ _ measurable_snd,
    finiteOrbital_top, Measure.id_comp]

/-- Exact row marginals of the actual infinite extension. -/
theorem coherentExtensionMeasure_row (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (hμ : BackwardMarginals K μ) (n : ℕ) :
    Measure.map (fun a : Draft.Array => a n) (coherentExtensionMeasure K μ) =
      (μ n : Measure (Row (n+1))) := by
  have hfun : (fun a : Draft.Array => a n) = Prod.snd ∘ arrayPrefix n := by
    funext a
    exact (arrayPrefix_top n a).symm
  rw [hfun, ← Measure.map_map measurable_snd (measurable_arrayPrefix n),
    coherentExtensionMeasure_prefix K μ hμ n, prefixMarginal_top]

theorem isProjectiveLimit_of_iic_marginals (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (ν : Measure Draft.Array)
    (hν : ∀ n, ν.map (frestrictLe (π := fun n => Row (n+1)) n) = iicPrefixMarginal K μ n) :
    IsProjectiveLimit (α := fun n => Row (n+1)) ν (inducedFamily (X := fun n => Row (n+1)) (iicPrefixMarginal K μ)) := by
  intro I
  calc
    ν.map I.restrict = (ν.map (frestrictLe (π := fun n => Row (n+1)) (I.sup id))).map
        (restrict₂ (π := fun n => Row (n+1)) I.subset_Iic_sup_id) := by
      rw [Measure.map_map
        (Finset.measurable_restrict₂ (X := fun n => Row (n+1)) I.subset_Iic_sup_id)
        (measurable_frestrictLe (X := fun n => Row (n+1)) (I.sup id))]
      rfl
    _ = inducedFamily (X := fun n => Row (n+1)) (iicPrefixMarginal K μ) I := by rw [hν]; rfl

/-- Uniqueness concerns all the finite-prefix laws, not merely the individual
row marginals. Different couplings of row marginals are not identified. -/
theorem coherentExtensionMeasure_unique (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (hμ : BackwardMarginals K μ) (ν : Measure Draft.Array)
    (hν : ∀ n, ν.map (frestrictLe (π := fun n => Row (n+1)) n) = iicPrefixMarginal K μ n) :
    ν = coherentExtensionMeasure K μ := by
  have : ∀ I, IsFiniteMeasure
      (inducedFamily (X := fun n => Row (n+1)) (iicPrefixMarginal K μ) I) := fun I => by
    unfold inducedFamily
    infer_instance
  exact (isProjectiveLimit_of_iic_marginals K μ ν hν).unique
    (isProjectiveLimit_of_iic_marginals K μ _ (coherentExtensionMeasure_iic K μ hμ))

/-- Full finite-prefix consistency, including arbitrary non-adjacent cuts. -/
theorem iicPrefixMarginal_projective (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (hμ : BackwardMarginals K μ) (a b : ℕ) (hab : a ≤ b) :
    (iicPrefixMarginal K μ b).map (frestrictLe₂ (π := fun n => Row (n+1)) hab) =
      iicPrefixMarginal K μ a := by
  rw [← coherentExtensionMeasure_iic K μ hμ b,
    Measure.map_map (measurable_frestrictLe₂ (X := fun n => Row (n+1)) hab)
      (measurable_frestrictLe b), frestrictLe₂_comp_frestrictLe,
    coherentExtensionMeasure_iic K μ hμ a]

theorem prefixMarginals_isProjectiveMeasureFamily (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (hμ : BackwardMarginals K μ) :
    IsProjectiveMeasureFamily (α := fun n => Row (n+1)) (inducedFamily (X := fun n => Row (n+1)) (iicPrefixMarginal K μ)) :=
  isProjectiveMeasureFamily_inducedFamily (X := fun n => Row (n+1)) _ (iicPrefixMarginal_projective K μ hμ)

/-- The extension retains interlacing support, supplied by the actual link supports. -/
theorem coherentExtensionMeasure_ae_interlaces (K : Links) [∀ n, IsMarkovKernel (K n)]
    (μ : RowMarginals) (hμ : BackwardMarginals K μ)
    (hK : ∀ n b, ∀ᵐ a ∂K n b, Interlaces a b) :
    ∀ᵐ a ∂coherentExtensionMeasure K μ, IsInterlacing a := by
  apply ae_all_iff.mpr
  intro n
  have hp : ∀ᵐ p ∂prefixMarginal K μ (n+1), PrefixInterlaces (n+2) p := by
    apply Measure.ae_comp_of_ae_ae (measurableSet_prefixInterlaces (n+2))
    exact ae_of_all _ (finiteOrbital_ae_interlaces K hK (n+1))
  rw [← coherentExtensionMeasure_prefix K μ hμ (n+1)] at hp
  have hpa := ae_of_ae_map (measurable_arrayPrefix (n+1)).aemeasurable hp
  filter_upwards [hpa] with a ha
  have hi : Interlaces (arrayPrefix (n+1) a).1.2 (arrayPrefix (n+1) a).2 := ha.2
  simpa only [arrayPrefix_lower, arrayPrefix_top] using hi



def orbitalBetaExtension (θ : Theta) (μ : RowMarginals) : Draft.Law :=
  (coherentExtensionMeasure (dixonAnderson θ) μ).toProbabilityMeasure

theorem orbitalBetaExtension_prefix (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) (n : ℕ) :
    Measure.map (arrayPrefix n) (orbitalBetaExtension θ μ : Measure Draft.Array) =
      prefixMarginal (dixonAnderson θ) μ n := coherentExtensionMeasure_prefix _ μ hμ n

theorem orbitalBetaExtension_row (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) (n : ℕ) :
    Measure.map (fun a : Draft.Array => a n) (orbitalBetaExtension θ μ : Measure Draft.Array) =
      (μ n : Measure (Row (n+1))) := coherentExtensionMeasure_row _ μ hμ n

theorem orbitalBetaExtension_ae_interlaces (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) :
    ∀ᵐ a ∂(orbitalBetaExtension θ μ : Measure Draft.Array), IsInterlacing a :=
  coherentExtensionMeasure_ae_interlaces _ μ hμ
    (fun n b => ((dixonAnderson_spec θ).2 n b).1)

theorem orbitalBetaExtension_unique (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) (ν : Draft.Law)
    (hν : ∀ n, (ν : Measure Draft.Array).map (frestrictLe (π := fun n => Row (n+1)) n) =
      iicPrefixMarginal (dixonAnderson θ) μ n) : ν = orbitalBetaExtension θ μ := by
  apply Subtype.ext
  exact coherentExtensionMeasure_unique _ μ hμ ν hν

theorem orbitalBetaExtension_unique_prefix (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) (ν : Draft.Law)
    (hν : ∀ n, Measure.map (arrayPrefix n) (ν : Measure Draft.Array) =
      prefixMarginal (dixonAnderson θ) μ n) : ν = orbitalBetaExtension θ μ := by
  apply orbitalBetaExtension_unique θ μ hμ ν
  intro n
  rw [iicPrefixMarginal, ← hν n,
    Measure.map_map (prefixIicEquiv n).measurable (measurable_arrayPrefix n)]
  congr 1
  funext a
  simp only [Function.comp_def, arrayPrefix, MeasurableEquiv.apply_symm_apply]

/-- Countable extension and uniqueness of the actual finite orbital-beta
prefix family. Infinite backward coherence is a further eventwise statement. -/
theorem existsUnique_orbitalBetaExtension (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) :
    ∃! M : Draft.Law, ∀ n, Measure.map (arrayPrefix n) (M : Measure Draft.Array) =
      prefixMarginal (dixonAnderson θ) μ n :=
  ⟨orbitalBetaExtension θ μ, orbitalBetaExtension_prefix θ μ hμ,
    fun ν hν => orbitalBetaExtension_unique_prefix θ μ hμ ν hν⟩

end OrbitalBeta.Foundations
