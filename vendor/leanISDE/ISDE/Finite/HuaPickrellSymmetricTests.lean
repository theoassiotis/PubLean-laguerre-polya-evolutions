import ISDE.Finite.SymmetricCoreMollifier
import ISDE.Finite.SymmetricGeneratorSmooth
import HuaPickrell.Definitions

/-! The smooth compactly supported symmetric tests and their generator
extension on the signed closed chamber in §5 of arXiv:2408.00717v2. -/

open Filter Finset Set Topology
open scoped ContDiff ZeroAtInfty

namespace ISDE.Finite

open Approximation OrbitalBeta.Draft OrbitalBeta.Foundations

variable {N : ℕ}

/-- Translate every coordinate by the same amount. -/
def signedRowTranslate (c : ℝ) (x : Fin N → ℝ) : Fin N → ℝ := x + fun _ => c

private theorem shiftRow_contDiff (c : ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (signedRowTranslate c : (Fin N → ℝ) → Fin N → ℝ) :=
  contDiff_id.add contDiff_const

private theorem shiftRow_comp_perm (c : ℝ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    signedRowTranslate c (x ∘ σ) = signedRowTranslate c x ∘ σ := rfl

private theorem shiftRow_preserves_smooth_test
    (c : ℝ) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x) (hK : HasCompactSupport f) :
    ContDiff ℝ ∞ (f ∘ signedRowTranslate c) ∧
      (∀ (σ : Equiv.Perm (Fin N)) x, (f ∘ signedRowTranslate c) (x ∘ σ) = (f ∘ signedRowTranslate c) x) ∧
      HasCompactSupport (f ∘ signedRowTranslate c) := by
  refine ⟨hf.comp (shiftRow_contDiff c), fun σ x => ?_,
    hK.comp_homeomorph (Homeomorph.addRight (fun _ => c))⟩
  exact hsym σ (signedRowTranslate c x)

/-- The closed-row extension of the signed differential operator. The
two opposite translations reuse the Hadamard extension in Proposition
3.7. The pair weights add to `2 * (1 + x i * x j)` and the regular drift
is `-2 * s.re * x i + 2 * s.im`. -/
noncomputable def huaPickrellSymmetricGeneratorExtension
    (s : ℂ) (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  symmetricGeneratorExtension (2 * s.re + 1 - 2 * s.im) (f ∘ signedRowTranslate (-1)) (signedRowTranslate 1 x) +
    symmetricGeneratorExtension (2 * s.re - 1 + 2 * s.im) (f ∘ signedRowTranslate 1) (signedRowTranslate (-1) x)

/-- The same signed extension is continuous for globally C² tests. -/
theorem continuous_huaPickrellSymmetricGeneratorExtension
    (s : ℂ) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (huaPickrellSymmetricGeneratorExtension s f) := by
  apply Continuous.add
  · exact (continuous_symmetricGeneratorExtension _ _ (hf.comp (shiftRow_contDiff (-1)))).comp
      (shiftRow_contDiff 1 (k := 2)).continuous
  · exact (continuous_symmetricGeneratorExtension _ _ (hf.comp (shiftRow_contDiff 1))).comp
      (shiftRow_contDiff (-1) (k := 2)).continuous

/-- Compact support of the same operator on C² symmetric tests. -/
theorem hasCompactSupport_huaPickrellSymmetricGeneratorExtension
    (s : ℂ) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x) (hK : HasCompactSupport f) :
    HasCompactSupport (huaPickrellSymmetricGeneratorExtension s f) := by
  have hs (c : ℝ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
      (f ∘ signedRowTranslate c) (x ∘ σ) = (f ∘ signedRowTranslate c) x := hsym σ (signedRowTranslate c x)
  have hK₁ := hasCompactSupport_symmetricGeneratorExtension (2 * s.re + 1 - 2 * s.im) _
    (hf.comp (shiftRow_contDiff (-1))) (hs (-1))
    (hK.comp_homeomorph (Homeomorph.addRight (fun _ => (-1 : ℝ))))
  have hK₂ := hasCompactSupport_symmetricGeneratorExtension (2 * s.re - 1 + 2 * s.im) _
    (hf.comp (shiftRow_contDiff 1)) (hs 1)
    (hK.comp_homeomorph (Homeomorph.addRight (fun _ => (1 : ℝ))))
  exact (hK₁.comp_homeomorph (Homeomorph.addRight fun _ => (1 : ℝ))).add
    (hK₂.comp_homeomorph (Homeomorph.addRight fun _ => (-1 : ℝ)))

/-- Permutation invariance on the full ambient space, including ties. -/
theorem huaPickrellSymmetricGeneratorExtension_comp_perm
    (s : ℂ) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    huaPickrellSymmetricGeneratorExtension s f (x ∘ σ) =
      huaPickrellSymmetricGeneratorExtension s f x := by
  have hs (c : ℝ) (τ : Equiv.Perm (Fin N)) (y : Fin N → ℝ) :
      (f ∘ signedRowTranslate c) (y ∘ τ) = (f ∘ signedRowTranslate c) y := hsym τ (signedRowTranslate c y)
  unfold huaPickrellSymmetricGeneratorExtension
  rw [shiftRow_comp_perm, shiftRow_comp_perm,
    symmetricGeneratorExtension_comp_perm _ _ (hf.comp (shiftRow_contDiff (-1))) (hs (-1)),
    symmetricGeneratorExtension_comp_perm _ _ (hf.comp (shiftRow_contDiff 1)) (hs 1)]

private theorem shifted_symmetricGenerator_preserves_smooth_test
    (η c : ℝ) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x) (hK : HasCompactSupport f) :
    let G := symmetricGeneratorExtension η (f ∘ signedRowTranslate (-c)) ∘ signedRowTranslate c
    ContDiff ℝ ∞ G ∧ (∀ (σ : Equiv.Perm (Fin N)) x, G (x ∘ σ) = G x) ∧
      HasCompactSupport G := by
  obtain ⟨hf', hs', hK'⟩ := shiftRow_preserves_smooth_test (-c) hf hsym hK
  obtain ⟨hG, hGs, hGK⟩ := symmetricGeneratorExtension_preserves_smooth_test η _ hf' hs' hK'
  exact shiftRow_preserves_smooth_test c hG hGs hGK

/-- The signed differential operator preserves smoothness, permutation
symmetry, and compact support, including at collisions. -/
theorem huaPickrellSymmetricGeneratorExtension_preserves_smooth_test
    (s : ℂ) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x) (hK : HasCompactSupport f) :
    ContDiff ℝ ∞ (huaPickrellSymmetricGeneratorExtension s f) ∧
      (∀ (σ : Equiv.Perm (Fin N)) x, huaPickrellSymmetricGeneratorExtension s f (x ∘ σ) =
        huaPickrellSymmetricGeneratorExtension s f x) ∧
      HasCompactSupport (huaPickrellSymmetricGeneratorExtension s f) := by
  obtain ⟨hf₁, hs₁, hK₁⟩ := shifted_symmetricGenerator_preserves_smooth_test
    (2 * s.re + 1 - 2 * s.im) 1 hf hsym hK
  obtain ⟨hf₂, hs₂, hK₂⟩ := shifted_symmetricGenerator_preserves_smooth_test
    (2 * s.re - 1 + 2 * s.im) (-1) hf hsym hK
  have hneg : -(-1 : ℝ) = 1 := by norm_num
  rw [hneg] at hf₂ hs₂ hK₂
  refine ⟨hf₁.add hf₂, fun σ x => ?_, hK₁.add hK₂⟩
  exact congrArg₂ (· + ·) (hs₁ σ x) (hs₂ σ x)

private theorem shiftRow_update (c : ℝ) (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    signedRowTranslate (-c) (Function.update (signedRowTranslate c x) i t) = Function.update x i (t + -c) := by
  funext k
  by_cases h : k = i <;> simp [signedRowTranslate, h]

private theorem interaction_shiftRow (c : ℝ) (x : Fin N → ℝ) {i j : Fin N} (hij : j ≠ i) :
    ISDE.interaction (signedRowTranslate c x) i j = (x i + c) * (x j + c) / (x i - x j) := by
  simp [ISDE.interaction, signedRowTranslate, hij]

private theorem sum_interaction_shiftRow (c : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    (∑ j, ISDE.interaction (signedRowTranslate c x) i j) =
      ∑ j ∈ univ.erase i, (x i + c) * (x j + c) / (x i - x j) := by
  have he := sum_erase_add univ (ISDE.interaction (signedRowTranslate c x) i) (mem_univ i)
  rw [show ISDE.interaction (signedRowTranslate c x) i i = 0 by simp [ISDE.interaction], add_zero] at he
  rw [← he]
  exact sum_congr rfl fun j hj => interaction_shiftRow c x (ne_of_mem_erase hj)

private theorem shifted_drift_sum (s : ℂ) (x : Fin N → ℝ) (hx : Function.Injective x)
    (i : Fin N) :
    unscaledInteractingDrift (2 * s.re + 1 - 2 * s.im) (signedRowTranslate 1 x) i +
      unscaledInteractingDrift (2 * s.re - 1 + 2 * s.im) (signedRowTranslate (-1) x) i =
      HuaPickrell.drift s N (x i) + ∑ j ∈ univ.erase i, 2 * HuaPickrell.a (x i) / (x i - x j) := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  have hcount : (∑ _j ∈ (univ : Finset (Fin N)).erase i, 2 * x i) =
      ((N : ℝ) - 1) * (2 * x i) := by
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      Nat.cast_sub hN, Nat.cast_one]
  have hsum :
      (∑ j ∈ univ.erase i, ((x i + 1) * (x j + 1) / (x i - x j) +
        (x i + -1) * (x j + -1) / (x i - x j))) =
      ∑ j ∈ univ.erase i, (2 * HuaPickrell.a (x i) / (x i - x j) - 2 * x i) := by
    apply sum_congr rfl
    intro j hj
    have hden : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne (ne_of_mem_erase hj).symm)
    unfold HuaPickrell.a
    field_simp
    ring
  unfold unscaledInteractingDrift
  rw [sum_interaction_shiftRow, sum_interaction_shiftRow, add_add_add_comm,
    ← sum_add_distrib, hsum, sum_sub_distrib, hcount]
  simp only [signedRowTranslate, Pi.add_apply, HuaPickrell.drift]
  ring

/-- For every simple tuple the extension is the literal generator of
equation (140), with physical time and the complex drift parameter. -/
theorem huaPickrellSymmetricGeneratorExtension_eq_on_simple
    (s : ℂ) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x)
    (x : Fin N → ℝ) (hx : Function.Injective x) :
    huaPickrellSymmetricGeneratorExtension s f x =
      ∑ i, (HuaPickrell.a (x i) * iteratedDeriv 2 (fun t => f (Function.update x i t)) (x i) +
        (HuaPickrell.drift s N (x i) + ∑ j ∈ univ.erase i, 2 * HuaPickrell.a (x i) / (x i - x j)) *
          deriv (fun t => f (Function.update x i t)) (x i)) := by
  have hshift (c : ℝ) :
      ContDiff ℝ 2 (f ∘ signedRowTranslate c) ∧
      ∀ (σ : Equiv.Perm (Fin N)) y, (f ∘ signedRowTranslate c) (y ∘ σ) = (f ∘ signedRowTranslate c) y :=
    ⟨hf.comp (shiftRow_contDiff c), fun σ y => hsym σ (signedRowTranslate c y)⟩
  have hinj (c : ℝ) : Function.Injective (signedRowTranslate c x) :=
    fun _ _ h => hx ((add_left_inj c).mp h)
  have hg (η c : ℝ) :
      symmetricGeneratorExtension η (f ∘ signedRowTranslate (-c)) (signedRowTranslate c x) =
        ∑ i, ((signedRowTranslate c x i)^2/2 * iteratedDeriv 2 (fun t => f (Function.update x i t)) (x i) +
          unscaledInteractingDrift η (signedRowTranslate c x) i *
            deriv (fun t => f (Function.update x i t)) (x i)) := by
    rw [symmetricGeneratorExtension_eq_unscaledInteractingGenerator η _ (hshift (-c)).1
      (hshift (-c)).2 _ (hinj c)]
    unfold unscaledInteractingGenerator
    apply sum_congr rfl
    intro i _
    let g (t : ℝ) := f (Function.update x i t)
    have hcoord : (fun t => (f ∘ signedRowTranslate (-c)) (Function.update (signedRowTranslate c x) i t)) =
        fun t => g (t + -c) := by
      funext t
      exact congrArg f (shiftRow_update c x i t)
    have he : signedRowTranslate c x i + -c = x i := by simp [signedRowTranslate]
    rw [hcoord, iteratedDeriv_comp_add_const 2 g (-c), deriv_comp_add_const g (-c), he]
    simp only [he]
    rfl
  have hg₂ := hg (2 * s.re - 1 + 2 * s.im) (-1)
  rw [neg_neg] at hg₂
  unfold huaPickrellSymmetricGeneratorExtension
  rw [hg, hg₂, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [add_add_add_comm, ← add_mul, ← add_mul, shifted_drift_sum s x hx i]
  congr 2
  simp only [signedRowTranslate, Pi.add_apply, HuaPickrell.a]
  ring

/-- Restriction of a compactly supported ambient test to the signed closed
ordered chamber. -/
noncomputable def signedRowTestC0 (f : (Fin N → ℝ) → ℝ)
    (hf : Continuous f) (hK : HasCompactSupport f) : C₀(Row N, ℝ) where
  toFun x := f x.val
  continuous_toFun := hf.comp continuous_subtype_val
  zero_at_infty' := hK.is_zero_at_infty.comp
    (isProperMap_iff_tendsto_cocompact.mp
      (isClosed_row N).isClosedEmbedding_subtypeVal.isProperMap).2

/-- The space `C^∞_{c,sym}(W_N)` of §5, realized as a submodule of the
signed chamber's `C₀` space. -/
noncomputable def huaPickrellSymmetricTests (N : ℕ) : Submodule ℝ C₀(Row N, ℝ) where
  carrier := {v | ∃ f : (Fin N → ℝ) → ℝ, ∃ hf : ContDiff ℝ ∞ f,
    (∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x) ∧
    ∃ hK : HasCompactSupport f, signedRowTestC0 f hf.continuous hK = v}
  zero_mem' := ⟨0, contDiff_const, fun _ _ => rfl, HasCompactSupport.zero, by ext; rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,hs,hK,rfl⟩ ⟨g,hg,ht,hL,rfl⟩
    exact ⟨f + g, hf.add hg, fun σ x => congrArg₂ (· + ·) (hs σ x) (ht σ x),
      hK.add hL, by ext; rfl⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,hs,hK,rfl⟩
    exact ⟨c • f, hf.const_smul c, fun σ x => congrArg (c • ·) (hs σ x),
      hK.smul_left, by ext; rfl⟩

/-- The signed closed-chamber differential operator on compact C² tests,
viewed in the semigroup's `C₀` space. -/
noncomputable def huaPickrellSymmetricGeneratorC0
    (s : ℂ) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x) (hK : HasCompactSupport f) :
    C₀(Row N, ℝ) :=
  signedRowTestC0 (huaPickrellSymmetricGeneratorExtension s f)
    (continuous_huaPickrellSymmetricGeneratorExtension s hf)
    (hasCompactSupport_huaPickrellSymmetricGeneratorExtension s hf hsym hK)

/-- On a strict descending row, the closed generator extension is the
coordinate generator for the signed equation in §5. -/
theorem huaPickrellSymmetricGeneratorC0_apply_of_strict
    (s : ℂ) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x) (hK : HasCompactSupport f)
    (x : Row N) (hx : StrictAnti x.val) :
    huaPickrellSymmetricGeneratorC0 s hf hsym hK x =
      ∑ i, (HuaPickrell.a (x.val i) * iteratedDeriv 2 (fun t => f (Function.update x.val i t)) (x.val i) +
        (HuaPickrell.drift s N (x.val i) + ∑ j ∈ univ.erase i,
          2 * HuaPickrell.a (x.val i) / (x.val i - x.val j)) *
          deriv (fun t => f (Function.update x.val i t)) (x.val i)) :=
  huaPickrellSymmetricGeneratorExtension_eq_on_simple s hf hsym x.val hx.injective

/-- The extension maps the symmetric compactly supported smooth tests to
the same test space on the signed chamber. -/
theorem huaPickrellSymmetricGenerator_mem_tests
    (s : ℂ) {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x) (hK : HasCompactSupport f) :
    huaPickrellSymmetricGeneratorC0 s (hf.of_le (by simp)) hsym hK ∈
      huaPickrellSymmetricTests N := by
  obtain ⟨hG, hs, hGK⟩ := huaPickrellSymmetricGeneratorExtension_preserves_smooth_test s hf hsym hK
  exact ⟨_, hG, hs, hGK, rfl⟩

/-- Signed sorting and the symmetric mollifier give norm density of the
exact test space, with no restriction on signs or ties. -/
theorem dense_huaPickrellSymmetricTests (N : ℕ) :
    Dense (huaPickrellSymmetricTests N : Set C₀(Row N, ℝ)) := by
  intro v
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let sort : CocompactMap (Fin N → ℝ) (Row N) :=
    ⟨⟨sortedRow, continuous_sortedRow⟩,
      (isProperMap_iff_tendsto_cocompact.mp (isProperMap_sortedRow N)).2⟩
  obtain ⟨f, hf, hK, hclose⟩ := exists_compactSmooth_approx_c0 (v.comp sort)
    (show 0 < ε / 3 from by positivity)
  obtain ⟨G, hG, hlim, _⟩ := exists_symmetricCoreMollification f hf hK
  obtain ⟨k, hk⟩ := ((Metric.tendstoUniformly_iff.mp hlim)
    (ε / 3) (by positivity)).exists
  let vG := signedRowTestC0 (G k) (hG k).1.continuous (hG k).2.1
  refine ⟨vG, ⟨G k, (hG k).1, (hG k).2.2, (hG k).2.1, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply lt_of_le_of_lt _ (show 2 * (ε / 3) < ε from by linarith)
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  change ‖v x - G k x.val‖ ≤ 2 * (ε / 3)
  have h₁ := hclose x.val
  change ‖v (sortedRow x.val) - f x.val‖ ≤ ε / 3 at h₁
  rw [sortedRow_of_row x] at h₁
  have h₂ := hk x.val
  rw [extensionBySorting_eq x.property, dist_eq_norm] at h₂
  rw [show v x - G k x.val = (v x - f x.val) + (f x.val - G k x.val) by ring, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂.le)

end ISDE.Finite
