module

public import OrbitalBeta.Foundations.OrbitalConditionalExpectation

/-! Exact iterated lower-row kernels and finite-prefix projection factorization. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta.Foundations
open Draft

def downRowKernel (K : Links) (k : ℕ) : (n : ℕ) → Kernel (Row (k+n+1)) (Row (k+1))
  | 0 => Kernel.id
  | n+1 => downRowKernel K k n ∘ₖ K (k+n)

instance downRowKernel_isMarkov (K : Links) [∀ n, IsMarkovKernel (K n)] (k : ℕ) :
    (n : ℕ) → IsMarkovKernel (downRowKernel K k n)
  | 0 => by unfold downRowKernel; infer_instance
  | n+1 => by
      have := downRowKernel_isMarkov K k n
      unfold downRowKernel
      infer_instance

theorem prefixProjection_refl (k : ℕ) : prefixProjection k k le_rfl = id := by
  funext p
  apply (orbitalPrefixEquivRows (k+1)).injective
  change prefixRows (k+1) (prefixProjection k k le_rfl p) = prefixRows (k+1) p
  simp only [prefixProjection, prefixRows_rowsPrefix]
  rfl

theorem prefixProjection_append (k N : ℕ) (hkN : k ≤ N) (p : OrbitalPrefix (N+1))
    (b : Row (N+2)) :
    prefixProjection k (N+1) (hkN.trans (Nat.le_succ N)) (p,b) =
      prefixProjection k N hkN p := by
  apply (orbitalPrefixEquivRows (k+1)).injective
  change prefixRows (k+1) (prefixProjection k (N+1) _ (p,b)) =
    prefixRows (k+1) (prefixProjection k N hkN p)
  simp only [prefixProjection, prefixRows_rowsPrefix]
  funext i
  exact prefixRows_castSucc (N+1) (p,b) (Fin.castLE (Nat.succ_le_succ hkN) i)

theorem finiteOrbitalProjection_succ_top (K : Links) [∀ n, IsMarkovKernel (K n)]
    (k N : ℕ) (hkN : k ≤ N) :
    finiteOrbitalProjection K k (N+1) (hkN.trans (Nat.le_succ N)) =
      finiteOrbitalProjection K k N hkN ∘ₖ K N := by
  have hp : prefixProjection k (N+1) (hkN.trans (Nat.le_succ N)) =
      prefixProjection k N hkN ∘ Prod.fst := by
    funext p
    exact prefixProjection_append k N hkN p.1 p.2
  rw [finiteOrbitalProjection, hp,
    Kernel.map_comp_right _ measurable_fst (measurable_prefixProjection k N hkN),
    finiteOrbital_lower, Kernel.map_comp]
  rfl

/-- Projecting the actual full orbital prefix factors through its target top row. -/
theorem finiteOrbitalProjection_eq_comp_downRowKernel (K : Links)
    [∀ n, IsMarkovKernel (K n)] (k n : ℕ) :
    finiteOrbitalProjection K k (k+n) (Nat.le_add_right k n) =
      finiteOrbital K k ∘ₖ downRowKernel K k n := by
  induction n with
  | zero =>
      rw [downRowKernel, Kernel.comp_id]
      simp only [Nat.add_zero, finiteOrbitalProjection, prefixProjection_refl, Kernel.map_id]
  | succ n ih =>
      change finiteOrbitalProjection K k ((k+n)+1) _ = _
      rw [finiteOrbitalProjection_succ_top K k (k+n) (Nat.le_add_right k n), ih, downRowKernel, Kernel.comp_assoc]

/-- The target top-row marginal of the projected orbital prefix is exactly the
iterated downward row kernel. -/
theorem finiteOrbitalProjection_top_eq_downRowKernel (K : Links)
    [∀ n, IsMarkovKernel (K n)] (k n : ℕ) :
    (finiteOrbitalProjection K k (k+n) (Nat.le_add_right k n)).map Prod.snd =
      downRowKernel K k n := by
  rw [finiteOrbitalProjection_eq_comp_downRowKernel, Kernel.map_comp,
    finiteOrbital_top, Kernel.id_comp]

/-- The row at the top of a fixed lower orbital prefix. -/
def finiteOrbitalRowKernel (K : Links) (k N : ℕ) (hkN : k ≤ N) :
    Kernel (Row (N+1)) (Row (k+1)) := (finiteOrbitalProjection K k N hkN).map Prod.snd

instance finiteOrbitalRowKernel_isMarkov (K : Links) [∀ n, IsMarkovKernel (K n)]
    (k N : ℕ) (hkN : k ≤ N) : IsMarkovKernel (finiteOrbitalRowKernel K k N hkN) :=
  Kernel.IsMarkovKernel.map _ measurable_snd

theorem finiteOrbitalRowKernel_refl (K : Links) [∀ n, IsMarkovKernel (K n)] (k : ℕ) :
    finiteOrbitalRowKernel K k k le_rfl = Kernel.id := by
  rw [finiteOrbitalRowKernel, finiteOrbitalProjection, prefixProjection_refl,
    Kernel.map_id, finiteOrbital_top]

theorem finiteOrbitalRowKernel_succ_top (K : Links) [∀ n, IsMarkovKernel (K n)]
    (k N : ℕ) (hkN : k ≤ N) :
    finiteOrbitalRowKernel K k (N+1) (hkN.trans (Nat.le_succ N)) =
      finiteOrbitalRowKernel K k N hkN ∘ₖ K N := by
  rw [finiteOrbitalRowKernel, finiteOrbitalProjection_succ_top, Kernel.map_comp]
  rfl

/-- Adjacent target rows of the same finite orbital law satisfy the actual link identity. -/
theorem finiteOrbitalRowKernel_adjacent (K : Links) [∀ n, IsMarkovKernel (K n)] :
    ∀ (N k : ℕ) (hk : k+1 ≤ N),
      K k ∘ₖ finiteOrbitalRowKernel K (k+1) N hk =
        finiteOrbitalRowKernel K k N ((Nat.le_succ k).trans hk) := by
  intro N
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
      intro k hk
      by_cases hkN : k = N
      · subst k
        rw [finiteOrbitalRowKernel_refl, Kernel.comp_id,
          finiteOrbitalRowKernel_succ_top K N N le_rfl,
          finiteOrbitalRowKernel_refl, Kernel.id_comp]
      · have hk' : k+1 ≤ N := by omega
        rw [finiteOrbitalRowKernel_succ_top K (k+1) N hk',
          finiteOrbitalRowKernel_succ_top K k N ((Nat.le_succ k).trans hk'),
          ← Kernel.comp_assoc, ih k hk']

end OrbitalBeta.Foundations
